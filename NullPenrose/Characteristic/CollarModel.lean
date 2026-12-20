module

public import NullPenrose.Characteristic.CollarInvariant

/-!
# An explicit tilted family of null metrics

These smooth Lorentz collars have a moving cut, nonzero angular connection
and arbitrary electric and magnetic charges. The cutoff only extends the
coefficients to negative affine times. No curvature condition is imposed
by the definition.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Collar

open Boost

structure Model where
  ν : ℝ
  a : ℝ
  G : ℝ
  B : ℝ
  v : V3
  t : ℝ
  ha : 0 < a
  hv : v ⬝ᵥ v = 1

namespace Model

variable (M : Model)

def u (x : V3) : ℝ := cut M.v M.t M.a x

def d (x : V3) : V3 := drift M.v M.t x

def C (x : V3) : ℝ := (M.G^2 + M.B^2) / fac M.v M.t x ^ 4

def price (x : V3) : ℝ := M.u x ^ 2 * (M.d x ⬝ᵥ M.d x) + M.C x

def R (z : ℝ × V3) : ℝ := M.u z.2 * Fid (1 + z.1 / M.u z.2)

def pressure (z : ℝ × V3) : ℝ :=
  let u := M.u z.2
  let r := M.R z
  (u - r + M.ν * (u ^ 3 - r ^ 3) + M.price z.2 * (1 / u - 1 / r)) / r ^ 2

lemma u_pos (x : V3) : 0 < M.u x := div_pos M.ha (fac_pos _ _ _)
lemma R_pos (z : ℝ × V3) : 0 < M.R z := mul_pos (M.u_pos _) (Fid_pos _)
lemma C_nn (x : V3) : 0 ≤ M.C x := by unfold C; positivity
lemma u_C2 : ContDiff ℝ 2 M.u := cut_C2 _ _ _
lemma d_C2 : ContDiff ℝ 2 M.d := drift_C2 _ _

lemma C_C2 : ContDiff ℝ 2 M.C :=
  contDiff_const.div ((fac_C2 M.v M.t).pow 4) fun _ => pow_ne_zero _ (fac_pos _ _ _).ne'

lemma price_C2 : ContDiff ℝ 2 M.price :=
  ((M.u_C2.pow 2).mul (contDiff_dot M.d_C2 M.d_C2)).add M.C_C2

lemma R_C2 : ContDiff ℝ 2 M.R :=
  (M.u_C2.comp contDiff_snd).mul (contDiff_Fid.comp (contDiff_const.add
    (contDiff_fst.div (M.u_C2.comp contDiff_snd) (fun _ => (M.u_pos _).ne'))))

lemma pressure_C2 : ContDiff ℝ 2 M.pressure := by
  have hu : ContDiff ℝ 2 (fun z : ℝ × V3 => M.u z.2) := M.u_C2.comp contDiff_snd
  have hr := M.R_C2
  exact (((hu.sub hr).add (contDiff_const.mul ((hu.pow 3).sub (hr.pow 3)))).add
    ((M.price_C2.comp contDiff_snd).mul ((contDiff_const.div hu (fun _ => (M.u_pos _).ne')).sub
      (contDiff_const.div hr (fun _ => (M.R_pos _).ne'))))).div
      (hr.pow 2) (fun _ => pow_ne_zero _ (M.R_pos _).ne')

def fields : Fields where
  L z := log (M.R z)
  W z := (M.u z.2 / M.R z) • M.d z.2
  p := M.pressure
  hL := M.R_C2.log (fun z => (M.R_pos z).ne')
  hW := ((M.u_C2.comp contDiff_snd).div M.R_C2
    (fun _ => (M.R_pos _).ne')).smul (M.d_C2.comp contDiff_snd)
  hp := M.pressure_C2
  tangent z hx := by rw [smul_dotProduct, d, drift_tangent _ _ _ hx, smul_zero]

lemma radius (z : ℝ × V3) : M.fields.r z = M.R z := exp_log (M.R_pos _)
lemma density (z : ℝ × V3) : M.fields.q z = M.R z ^ 2 := by rw [Fields.q, M.radius]
lemma connection (z : ℝ × V3) : M.fields.W z = (M.u z.2 / M.R z) • M.d z.2 := rfl

lemma R_eq {s : ℝ} (hs : 0 ≤ s) (x : V3) : M.R (s, x) = s + M.u x := by
  have hu := M.u_pos x
  have hp : 1 / 2 ≤ 1 + s / M.u x := by linarith [div_nonneg hs hu.le]
  dsimp only [R]
  rw [Fid_eq hp]
  field_simp
  ring

lemma R_eventually {s : ℝ} (hs : 0 ≤ s) (x : V3) :
    (fun t => M.R (t, x)) =ᶠ[𝓝 s] (fun t => t + M.u x) := by
  have hu := M.u_pos x
  have hp : 1 / 2 < 1 + s / M.u x := by linarith [div_nonneg hs hu.le]
  have hc : Continuous (fun t : ℝ => 1 + t / M.u x) := by fun_prop
  filter_upwards [(hc.tendsto s).eventually (eventually_gt_nhds hp)] with t ht
  dsimp only [R]
  rw [Fid_eq ht.le]
  field_simp
  ring

lemma R_deriv {s : ℝ} (hs : 0 ≤ s) (x : V3) :
    HasDerivAt (fun t => M.R (t, x)) 1 s :=
  ((hasDerivAt_id' s).add_const (M.u x)).congr_of_eventuallyEq (M.R_eventually hs x)

lemma rdot {s : ℝ} (hs : 0 ≤ s) (x : V3) :
    M.fields.r (s, x) * M.fields.rho (s, x) = 1 :=
  (M.fields.along_r s x).unique ((M.R_deriv hs x).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => M.radius _))

lemma rate {s : ℝ} (hs : 0 ≤ s) (x : V3) :
    M.fields.rho (s, x) = 1 / M.R (s, x) := by
  rw [eq_div_iff (M.R_pos _).ne', mul_comm, ← M.radius]
  exact M.rdot hs x

lemma initial (x : V3) : M.fields.p (0, x) = 0 := by
  change M.pressure _ = _
  simp [pressure, M.R_eq (le_refl (0:ℝ))]

lemma focus {s : ℝ} (hs : 0 ≤ s) (θ φ : ℝ) :
    M.fields.RicLL s θ φ = 0 := by
  have hd := M.fields.acceleration s θ φ
  have he := hd.unique ((hasDerivAt_const s 1).congr_of_eventuallyEq (by
    filter_upwards [(M.R_eventually hs (nVec θ φ)).eventuallyEq_nhds] with t ht
    exact (M.fields.along_r t _).unique (((hasDerivAt_id' t).add_const (M.u _)).congr_of_eventuallyEq
      (by filter_upwards [ht] with y hy; exact (M.radius _).trans hy))))
  have hr := M.fields.r_pos (s, nVec θ φ)
  exact (mul_eq_zero.mp (show M.fields.RicLL s θ φ * M.fields.r (s, nVec θ φ) = 0 by
    linarith)).resolve_right hr.ne'

lemma grad_R {s : ℝ} (hs : 0 ≤ s) {x : V3} (hx : x ⬝ᵥ x = 1) :
    tgrad (fun y => M.R (s, y)) x = (-M.u x) • M.d x := by
  rw [show (fun y => M.R (s, y)) = fun y => s + M.u y from funext (M.R_eq hs),
    tgrad_add contDiff_const (M.u_C2.of_le (by norm_num)), tgrad_const]
  simp only [Pi.zero_apply, zero_add]
  exact grad_cut M.hv M.t M.a hx

lemma grad_L {s : ℝ} (hs : 0 ≤ s) {x : V3} (hx : x ⬝ᵥ x = 1) :
    M.fields.U (s, x) + M.fields.W (s, x) = 0 := by
  have hr := M.R_pos (s, x)
  have h : M.R (s, x) • M.fields.U (s, x) = (-M.u x) • M.d x := by
    have h := M.grad_R hs hx
    rw [show (fun y => M.R (s, y)) = (fun y => exp (M.fields.L (s, y))) from
      funext fun y => (M.radius _).symm, tgrad_exp (contDiff_slice M.fields.hL1 s),
      M.fields.U_slice] at h
    rw [← M.radius]
    exact h
  apply (smul_right_injective _ hr.ne')
  dsimp only
  rw [smul_add, h, M.connection, smul_smul, mul_div_cancel₀ _ hr.ne', smul_zero,
    neg_smul, neg_add_cancel]

lemma grad_rate {s : ℝ} (hs : 0 ≤ s) {x : V3} (hx : x ⬝ᵥ x = 1) :
    M.R (s, x) ^ 2 • tgrad (fun y => M.fields.rho (s, y)) x = M.u x • M.d x := by
  have h := tgrad_mul (contDiff_slice (M.R_C2.of_le (by norm_num) : ContDiff ℝ 1 _) s)
    (contDiff_slice M.fields.rho_C1 s)
  have hz : (fun y => M.R (s, y) * M.fields.rho (s, y)) = fun _ => 1 :=
    funext fun y => by rw [← M.radius]; exact M.rdot hs y
  rw [hz, tgrad_const] at h
  have he := congrFun h x
  dsimp only [Pi.zero_apply] at he
  rw [M.grad_R hs hx, M.rate hs, neg_smul, smul_neg, ← sub_eq_add_neg] at he
  rw [sq, ← smul_smul, sub_eq_zero.mp he.symm, smul_smul,
    mul_one_div_cancel (M.R_pos _).ne', one_smul]

lemma div_cancel {s : ℝ} (hs : 0 ≤ s) (θ φ : ℝ) :
    jdiv M.fields.U s θ φ + jdiv M.fields.W s θ φ = 0 := by
  have hU := contDiff_slice M.fields.U_C1 s
  have hW := contDiff_slice M.fields.hW1 s
  rw [jdiv_slice M.fields.U_C1, jdiv_slice M.fields.hW1, ← divS_add hU hW,
    divS_congr_S2 (hU.add hW) (g := fun _ => 0) contDiff_const
      (fun θ φ => M.grad_L hs (nVec_unit θ φ))]
  simp [divS]

lemma flux (s : ℝ) (x : V3) :
    M.fields.q (s, x) • M.fields.W (s, x) = M.R (s, x) • (M.u x • M.d x) := by
  have hr := M.R_pos (s, x)
  rw [M.density, M.connection, smul_smul, smul_smul]
  congr 1
  field_simp

lemma momentum {s : ℝ} (hs : 0 ≤ s) {x : V3} (hx : x ⬝ᵥ x = 1) :
    M.fields.mixedVector (s, x) = 0 := by
  have hd := M.fields.flux_deriv s x
  rw [show (fun t => M.fields.q (t, x) • M.fields.W (t, x)) =
    fun t => M.R (t, x) • (M.u x • M.d x) from funext (fun t => M.flux t x)] at hd
  have he := hd.unique ((M.R_deriv hs x).smul_const (M.u x • M.d x))
  rw [smul_add, one_smul, M.density, M.grad_rate hs hx, add_eq_left] at he
  exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ (M.R_pos _).ne')

lemma mixed {s : ℝ} (hs : 0 ≤ s) (θ φ : ℝ) (e : V3) (he : e ⬝ᵥ nVec θ φ = 0) :
    M.fields.RicLA s θ φ e = 0 := by
  rw [← M.fields.mixedVector_eq s θ φ he, M.momentum hs (nVec_unit _ _), zero_dotProduct]

end Model

end Collar

end

end NullPenrose.Characteristic
