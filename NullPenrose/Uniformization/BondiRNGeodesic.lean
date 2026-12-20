module

public import NullPenrose.Uniformization.BondiRNDirection

/-!
# Null geodesics in the outgoing Reissner–Nordström exterior

The immersion is defined by the compact radial quadratures, including
at an extremal horizon. Its derivative satisfies the unit Killing
energy first integral and the angular momentum equation. The radial
and time accelerations obey the affine geodesic equations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

/-- Outgoing coordinates, with the round sphere embedded in ℝ³. -/
abbrev Coordinates := ℝ × ℝ × V3

/-- The exterior Lorentzian form restricted to tangent angular vectors. -/
def metric (θ : Voltage) (a r : ℝ) (u v : Coordinates) :=
  -f θ a r * u.1 * v.1 - u.1 * v.2.1 - u.2.1 * v.1 + r^2 * (u.2.2 ⬝ᵥ v.2.2)

/-- The radial two-form in outgoing coordinates. -/
def maxwell (θ : Voltage) (a r : ℝ) (u v : Coordinates) :=
  q₀ θ a r * (u.2.1 * v.1 - u.1 * v.2.1)

/-- The immersion in the areal parametrization. -/
def graph (Z : Test θ) (p : V3 → ℝ) (r : ℝ) (x : V3) : Coordinates :=
  (retarded Z p r x,r,direction Z r x)

/-- The same graph with affine parameter along every generator. -/
def sheet (Z : Test θ) (p : V3 → ℝ) (s : ℝ) (x : V3) :=
  graph Z p (Z.radius s x) x

/-- The outgoing Killing vector. -/
def timeField : Coordinates := (1,0,0)

def timeSpeed (θ : Voltage) (a y r : ℝ) := y / (r^2 * (1 + D θ a y r))

def generator (Z : Test θ) (ω : Angle) (r : ℝ) : Coordinates :=
  (timeSpeed θ Z.a (Z.d ω^2) r, D θ Z.a (Z.d ω^2) r,
    (Z.d ω / r^2) • parallel Z ω r)

variable {p : V3 → ℝ}

lemma graph_smooth (hp : Generates Z p) {x : V3} (hx : x ⬝ᵥ x = 1) (hr : Z.a ≤ r) :
    ContDiffAt ℝ 2 (Function.uncurry (graph Z p)) (r,x) :=
  (retarded_smooth hx hr hp).prodMk (contDiffAt_fst.prodMk (direction_smooth hx hr))

lemma radial_smooth (Z : Test θ) {x : V3} (hx : x ⬝ᵥ x = 1) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (Function.uncurry Z.radius) (s,x) := by
  have hc : ContDiffAt ℝ 2 (fun z : ℝ × V3 => (Z.a,Z.y z.2,z.1)) (s,x) :=
    contDiffAt_const.prodMk (((y_smooth Z).contDiffAt.comp _ contDiffAt_snd).prodMk contDiffAt_fst)
  exact ((sub_sky Z hx).smooth_R hs).comp (s,x) hc

lemma sheet_smooth (hp : Generates Z p) {x : V3} (hx : x ⬝ᵥ x = 1) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (Function.uncurry (sheet Z p)) (s,x) := by
  have hd := (graph_smooth hp hx ((sub_sky Z hx).ge hs)).comp (s,x)
    ((radial_smooth Z hx hs).prodMk contDiffAt_snd)
  exact hd

lemma parallel_track (Z : Test θ) (ω : Angle) (hs : 0 ≤ s) :
    HasDerivAt (fun t => parallel Z ω (Z.radius t (sky ω)))
      ((-Z.d ω / Z.radius s (sky ω) ^ 2) • direction Z (Z.radius s (sky ω)) (sky ω)) s := by
  have h := subcritical Z ω
  rw [direction_eq]
  simp only [Test.radius,← Z.d_sq]
  refine (((Cangle_ray h hs).smul_const (Z.basis ω 0)).add
    (((Sangle_ray h hs).const_mul (Z.d ω)).smul_const (sky ω))).congr_deriv ?_
  module

lemma direction_track (Z : Test θ) (ω : Angle) (hs : 0 ≤ s) :
    HasDerivAt (fun t => direction Z (Z.radius t (sky ω)) (sky ω))
      ((Z.d ω / Z.radius s (sky ω) ^ 2) • parallel Z ω (Z.radius s (sky ω))) s := by
  have h := subcritical Z ω
  simp only [direction_eq,Test.radius,← Z.d_sq]
  refine (((Cangle_ray h hs).smul_const (sky ω)).sub
    (((Sangle_ray h hs).const_mul (Z.d ω)).smul_const (Z.basis ω 0))).congr_deriv ?_
  rw [parallel]
  module

lemma generator_eq (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (hs : 0 ≤ s) :
    HasDerivAt (fun t => sheet Z p t (sky ω))
      (generator Z ω (Z.radius s (sky ω))) s := by
  have hu := (retard_ray (Z.domain ω) hs).const_sub (p (sky ω))
  simp only [neg_div,neg_neg] at hu
  have hr := (Z.domain ω).diff_R hs
  rw [generator,timeSpeed,Z.d_sq]
  exact hu.prodMk (hr.prodMk (direction_track Z ω hs))

lemma retarded_at_infinity (Z : Test θ) (p : V3 → ℝ) (ω : Angle) :
    Tendsto (fun s => (sheet Z p s (sky ω)).1) atTop (𝓝 (p (sky ω))) := by
  have hx := (retard_zero (Z.domain ω)).comp (Z.domain ω).tendsto_R
  exact sub_zero (p (sky ω)) ▸ hx.const_sub (p (sky ω))

lemma direction_at_infinity (Z : Test θ) (p : V3 → ℝ) (ω : Angle) :
    Tendsto (fun s => (sheet Z p s (sky ω)).2.2) atTop (𝓝 (sky ω)) := by
  have h := Z.domain ω
  have hh := ((Cangle_limit h).smul_const (sky ω)).sub
    ((Sangle_zero h).smul_const (Z.b (sky ω)))
  rw [one_smul,zero_smul,sub_zero] at hh
  exact hh.comp h.tendsto_R

section Speed

variable {a y : ℝ} (h : Sub θ a y) (hr : a ≤ r)

include h hr

lemma escape : 0 < D θ a y r := D_pos h.range (h.range.left.le.trans hr)

lemma speed_product : timeSpeed θ a y r * (1 + D θ a y r) = y / r^2 := by
  have hd := escape h hr
  rw [timeSpeed]
  field_simp

lemma conservation : D θ a y r + f θ a r * timeSpeed θ a y r = 1 := by
  have hp := add_pos one_pos (escape h hr)
  apply mul_right_cancel₀ hp.ne'
  rw [add_mul,mul_assoc (f θ a r),speed_product h hr]
  have he := D_sq h.range (h.range.left.le.trans hr)
  rw [Q] at he
  linear_combination he

end Speed

lemma killing_energy (Z : Test θ) (ω : Angle) (hr : Z.a ≤ r) :
    metric θ Z.a r timeField (generator Z ω r) = -1 := by
  simp only [metric,generator,timeField,zero_dotProduct,mul_zero,mul_one,one_mul,add_zero]
  linarith only [conservation (subcritical Z ω) hr]

lemma tangent_velocity (Z : Test θ) (ω : Angle) (r : ℝ) :
    (generator Z ω r).2.2 ⬝ᵥ direction Z r (sky ω) = 0 := by
  simp only [generator,smul_dotProduct,(parallel_frame Z ω r).hux,smul_zero]

lemma angular_speed (Z : Test θ) (ω : Angle) (r : ℝ) :
    (generator Z ω r).2.2 ⬝ᵥ (generator Z ω r).2.2 = Z.d ω ^ 2 / r ^ 4 := by
  simp only [generator,smul_dotProduct,dotProduct_smul,(parallel_frame Z ω r).hu,smul_eq_mul]
  ring

lemma null (Z : Test θ) (ω : Angle) (hr : Z.a ≤ r) :
    metric θ Z.a r (generator Z ω r) (generator Z ω r) = 0 := by
  have hp := (Z.ha.trans_le hr).ne'
  have h := subcritical Z ω
  rw [metric,angular_speed,show r^2 * (Z.d ω ^ 2 / r ^ 4) = Z.d ω ^ 2 / r ^ 2 by field_simp,
    ←speed_product h hr]
  dsimp only [generator]
  linear_combination -(timeSpeed θ Z.a (Z.d ω ^ 2) r) * conservation h hr

lemma angular_momentum (Z : Test θ) (ω : Angle) (hr : Z.a ≤ r) :
    r ^ 2 • (generator Z ω r).2.2 = Z.d ω • parallel Z ω r := by
  dsimp only [generator]
  rw [smul_smul]
  congr 1
  field_simp [(Z.ha.trans_le hr).ne']

section Acceleration

variable {a y : ℝ} (h : Sub θ a y) (hs : 0 ≤ s)

include h hs

lemma radius_acceleration : let r := R θ a y s
    HasDerivAt (fun t => D θ a y (R θ a y t))
      (y * f θ a r / r^3 - y * k θ a r / (2*r)) s := by
  have hr := (h.pos hs).ne'
  refine (D_diff h hs).congr_deriv ?_
  simp only [crossTide,lamY,tidal,k,f_expand]
  field_simp
  ring

lemma time_acceleration : let r := R θ a y s
    HasDerivAt (fun t => timeSpeed θ a y (R θ a y t))
      (k θ a r * r * timeSpeed θ a y r ^ 2 / 2 - y / r^3) s := by
  have hr := (h.pos hs).ne'
  have hd := (add_pos one_pos (h.D_pos hs)).ne'
  have hW := mul_ne_zero (pow_ne_zero 2 hr) hd
  have hv := ((h.diff_R hs).pow 2).mul ((radius_acceleration h hs).const_add 1)
  refine ((hasDerivAt_const s y).div hv hW).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub, pow_one,timeSpeed,Pi.mul_apply,Pi.pow_apply]
  have he : R θ a y s^2 * D θ a y (R θ a y s)^2 =
      R θ a y s^2 - y * f θ a (R θ a y s) := by
    rw [h.D_sq hs]
    field_simp
  field_simp
  linear_combination -2 * y * he

end Acceleration

/-- Affinely parametrized outgoing null geodesic in the exterior
metric. The angular geodesic equation uses the Euclidean embedding
of the unit sphere. Its normal term is fixed by the unit constraint. -/
structure IsRay (θ : Voltage) (a : ℝ) (X V : ℝ → Coordinates) : Prop where
  velocity : ∀ t ≥ 0, HasDerivAt X (V t) t
  unit : ∀ t ≥ 0, (X t).2.2 ⬝ᵥ (X t).2.2 = 1
  tangent : ∀ t ≥ 0, (V t).2.2 ⬝ᵥ (X t).2.2 = 0
  light : ∀ t ≥ 0, metric θ a (X t).2.1 (V t) (V t) = 0
  energy : ∀ t ≥ 0, metric θ a (X t).2.1 timeField (V t) = -1
  time : ∀ t ≥ 0, let r := (X t).2.1
    HasDerivAt (fun u => (V u).1)
      (k θ a r * r * (V t).1 ^ 2 / 2 - r * ((V t).2.2 ⬝ᵥ (V t).2.2)) t
  radial : ∀ t ≥ 0, let r := (X t).2.1
    HasDerivAt (fun u => (V u).2.1)
      ((r*f θ a r - k θ a r*r^3/2) * ((V t).2.2 ⬝ᵥ (V t).2.2)) t
  angular : ∀ t ≥ 0, let r := (X t).2.1
    HasDerivAt (fun u => (X u).2.1 ^ 2 • (V u).2.2)
      (-(r^2 * ((V t).2.2 ⬝ᵥ (V t).2.2)) • (X t).2.2) t

theorem affine (Z : Test θ) (p : V3 → ℝ) (ω : Angle) :
    IsRay θ Z.a (fun t => sheet Z p t (sky ω))
      (fun t => generator Z ω (Z.radius t (sky ω))) := by
  have h := Z.domain ω
  refine ⟨fun _ ht => generator_eq Z p ω ht,
    fun _ _ => direction_unit Z _ (nVec_dot_self _ _),
    fun _ _ => tangent_velocity Z ω _,fun _ ht => null Z ω (h.ge ht),
    fun _ ht => killing_energy Z ω (h.ge ht),?_,?_,?_⟩
  · intro t ht
    rw [angular_speed]
    simp only [sheet,graph,generator,Test.radius,Z.d_sq]
    refine (time_acceleration h ht).congr_deriv ?_
    field_simp [(h.pos ht).ne']
  · intro t ht
    rw [angular_speed]
    simp only [sheet,graph,generator,Test.radius,Z.d_sq]
    refine (radius_acceleration h ht).congr_deriv ?_
    field_simp [(h.pos ht).ne']
  intro t ht
  rw [angular_speed]
  refine (((parallel_track Z ω ht).const_smul (Z.d ω)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only [sheet,graph]
    rw [smul_smul]
    have hr : Z.radius t (sky ω) ≠ 0 := (h.pos ht).ne'
    congr 1
    field_simp
  filter_upwards [(h.diff_R ht).continuousAt.eventually_ne (h.pos ht).ne'] with u hu
  have hr : Z.radius u (sky ω) ≠ 0 := hu
  dsimp only [sheet,graph,generator]
  rw [smul_smul]
  congr 1
  field_simp

end Exterior

end NullPenrose.ShearedFit.RN
