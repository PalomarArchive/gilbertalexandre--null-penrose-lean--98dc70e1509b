module

public import NullPenrose.Uniformization.FGStaticExpansion

/-!
# Exact static geometry in the constructed FG chart

The tensor coefficients obey the wall trace relation at every angle. We
identify the physical metric with the static Schwarzschild–AdS metric by
differentiating the area radius and exhibit the nonzero radical of the
graph. The common physical time coordinate is L times the cylinder time.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
namespace Static

open Matrix

namespace Solution

variable {γ β : ℝ} (U : Solution γ β)

def d : ℝ → ℝ := U.angular_coefficient.choose

lemma d_smooth : ContDiffAt ℝ ∞ U.d 0 := U.angular_coefficient.choose_spec.1
lemma d₀ : U.d 0 = γ / 3 := U.angular_coefficient.choose_spec.2.1
lemma q_sq : ∀ᶠ z in 𝓝[>] 0, U.q z ^ 2 = minus z ^ 2 + z ^ 3 * U.d z :=
  U.angular_coefficient.choose_spec.2.2

variable {L : ℝ} (hL : 0 < L)

/-- The compact metric has zero shift and a rank-two angular correction. -/
def data : Data where
  L := L
  t₀ := 0
  φ p := U.time p.1
  tt c := γ / U.q c.1 - U.d c.1 - β * c.1 / U.q c.1^2
  ta _ := 0
  aa c := U.d c.1 • P (c.1, c.2.2)
  length := hL
  graph := first_regular U.regular
  arrival _ := U.time₀
  tt_smooth x := by
    have hh : ContDiffAt ℝ ∞ (fun z => γ/U.q z - U.d z - β*z/U.q z^2) 0 := by
      have hq := U.smooth
      have hd := U.d_smooth
      fun_prop (disch := simp [U.q₀])
    exact hh.comp ((0,0,pt x) : Cyl) contDiffAt_fst
  ta_smooth _ _ := contDiffAt_const
  aa_smooth i j x := by
    have hd : ContDiffAt ℝ ∞ (fun c : Cyl => U.d c.1) (0,0,pt x) :=
      U.d_smooth.comp ((0,0,pt x) : Cyl) contDiffAt_fst
    exact hd.mul ((contDiffAt_const (c := (1 : Mat) i j)).sub
      (show ContDiffAt ℝ ∞ (fun c : Cyl => c.2.2 i * c.2.2 j) (0,0,pt x) by fun_prop))
  mixed_tan _ _ _ := dotProduct_zero _
  angular_tan z _ x := by
    change (U.d z • P (cut z x)) *ᵥ pt x = 0
    rw [smul_mulVec, P_self, smul_zero]
  symm z _ x := (P_symm (cut z x)).smul _
  trace x := by
    change Matrix.trace (U.d 0 • P (cut 0 x)) = γ / U.q 0 - U.d 0 - β*0/U.q 0^2
    rw [trace_scalar_project 0 _ x, U.d₀, U.q₀]
    ring

lemma boundary_value (v : V3) : (U.data hL).Htt v = 2 * γ / 3 := by
  change γ / U.q 0 - U.d 0 - β*0/U.q 0^2 = _
  rw [U.q₀, U.d₀]
  ring

lemma tilt_zero (z : ℝ) (x : Sph) : (U.data hL).tilt (cut z x) = 0 := by
  ext i
  by_cases h : DifferentiableAt ℝ (U.data hL).φ (cut z x)
  · exact da_const_on_sphere h (fun _ => rfl) i
  · simp [Data.tilt, da, fderiv_zero_of_not_differentiableAt h]

lemma mixed_zero (c : Cyl) : (U.data hL).gta c = 0 := smul_zero _

lemma gtt_eq : ∀ᶠ z in 𝓝[>] 0, ∀ (t : ℝ) (v : V3),
    (U.data hL).gtt (z,t,v) = -(U.D z ^ 2) := by
  filter_upwards [U.q_sq,U.valid.filter_mono nhdsWithin_le_nhds] with z hq hv t v
  change -(plus z) ^ 2 + z ^ 3 * (γ / U.q z - U.d z - β*z/U.q z^2) = -(U.D z ^ 2)
  rw [hv.2.2, hq]
  unfold plus minus
  ring

lemma gaa_mul : ∀ᶠ z in 𝓝[>] 0, ∀ (t : ℝ) (x : Sph) (v : V3),
    pt x ⬝ᵥ v = 0 → (U.data hL).gaa (z,t,pt x) *ᵥ v = U.q z ^ 2 • v := by
  filter_upwards [U.q_sq] with z hq t x v hv
  change (minus z ^ 2 • (1 : Mat) + z ^ 3 • (U.d z • P (cut z x))) *ᵥ v = _
  rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, smul_mulVec, P_mulVec,
    project_apply, hq, cut]
  simp [hv, add_smul, mul_smul]

lemma dz_eq : ∀ᶠ p in collar, dz (U.data hL).φ p = (U.D p.1)⁻¹ := by
  filter_upwards [first_event U.ode, (U.data hL).graph.differentiable] with p hy hp
  exact (hasDerivAt_radial_slice hp).unique hy.2

theorem null : (U.data hL).IsNull := by
  rw [Data.IsNull, eventually_collar]
  filter_upwards [U.gtt_eq hL, U.valid.filter_mono nhdsWithin_le_nhds,
    eventually_collar.mp (U.dz_eq hL)] with z hgt hv ht x
  refine ⟨(1,0), by simp, dotProduct_zero _, fun v _ => ?_⟩
  have hgt' : (U.data hL).gtt ((U.data hL).atGraph (cut z x)) = -(U.D z ^ 2) := hgt _ _
  rw [Data.metric,hgt', mixed_zero, Data.liftGraph,Data.liftGraph,
    ht x, tilt_zero]
  simp [cut]
  have hd := hv.2.1.ne'
  field_simp
  ring

/-- Area radius R, in ordinary units. -/
def radius (L z : ℝ) : ℝ := L * U.q z / z

/-- The static potential with mass M = Lγ/2. -/
def potential (γ L r : ℝ) (β : ℝ := 0) : ℝ :=
  1 - L * γ / r + r ^ 2 / L ^ 2 + β * L^2 / r^2

include hL in
lemma potential_eq : ∀ᶠ z in 𝓝[>] 0,
    potential γ L (U.radius L z) β = U.D z ^ 2 / z ^ 2 := by
  filter_upwards [self_mem_nhdsWithin, U.valid.filter_mono nhdsWithin_le_nhds] with z hz hv
  rw [potential, radius, hv.2.2]
  have hq := hv.1
  change 0 < z at hz
  field_simp
  ring

lemma radius_deriv (L : ℝ) : ∀ᶠ z in 𝓝[>] 0,
    HasDerivAt (U.radius L) (-L * U.D z / z ^ 2) z := by
  filter_upwards [self_mem_nhdsWithin, U.evolution.filter_mono nhdsWithin_le_nhds,
    U.ode.filter_mono nhdsWithin_le_nhds] with z hz he hy
  change 0 < z at hz
  rw [hy.1.deriv] at he
  have h := (hy.1.const_mul L).div (hasDerivAt_id' z) hz.ne'
  have he' : -L * U.D z / z ^ 2 =
      (L * speed γ z (U.q z) β * z - L * U.q z * 1) / z ^ 2 := by
    rw [div_left_inj₀ (pow_ne_zero 2 hz.ne')]
    linear_combination -L * he
  rw [he']
  exact h

include hL in
theorem radius_limit : Tendsto (U.radius L) (𝓝[>] 0) atTop := by
  have h := (tendsto_const_nhds (x := L)).mul
    (U.smooth.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  exact h.pos_mul_atTop (by rw [U.q₀,mul_one]; exact hL)
    tendsto_inv_nhdsGT_zero |>.congr (fun z => (div_eq_mul_inv _ _).symm)

/-- Identification of the physical metric, including the radial change of
variable. The angular vectors in this identity are tangent to the unit sky. -/
theorem static_metric : ∀ᶠ z in 𝓝[>] 0, ∀ (t : ℝ) (x : Sph) (v w : Cyl),
    pt x ⬝ᵥ w.2.2 = 0 →
    (U.data hL).physical (z,t,pt x) v w =
      -(potential γ L (U.radius L z) β) * (L * v.2.1) * (L * w.2.1) +
      (deriv (U.radius L) z * v.1) * (deriv (U.radius L) z * w.1) /
        potential γ L (U.radius L z) β +
      (U.radius L z) ^ 2 * (v.2.2 ⬝ᵥ w.2.2) := by
  filter_upwards [U.gtt_eq hL, U.gaa_mul hL, U.potential_eq hL, U.radius_deriv L,
    self_mem_nhdsWithin, U.valid.filter_mono nhdsWithin_le_nhds] with z ht hq hp hr hz hv
  intro t x v w hw
  rw [Data.physical,Data.metric, ht, mixed_zero, hq _ x _ hw, hp, hr.deriv, radius]
  simp only [zero_dotProduct, mul_zero, add_zero,dotProduct_smul,smul_eq_mul]
  have hd := hv.2.1
  change 0 < z at hz
  change L ^ 2 / z ^ 2 * _ = _
  field_simp
  ring

end Solution

end Static

end NullPenrose.Uniformization.FG
end
