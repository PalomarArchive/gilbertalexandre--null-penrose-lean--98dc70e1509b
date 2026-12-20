module

public import NullPenrose.Characteristic.ZonalCaps

/-!
# Exact azimuthal quadrature on a latitude

The two equatorial coordinates combine to form characters of the rotations
about the polar axis. A regular polygon annuls each nonconstant character
of order smaller than its number of vertices. Rotation invariance annuls
the very same characters in the sky average.
-/

@[expose] public section

set_option autoImplicit false

namespace NullPenrose.Characteristic.SkyDesign

noncomputable section

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.SphereGreenOperator NullPenrose.Characteristic.ZonalCaps


/-- Complex mean with the same angular normalization as `smean`. -/
def cmean (f : V3 → ℂ) := ∫ ω, f (nVec ω.1 ω.2) ∂skyProb

lemma integrable_angular {f : V3 → ℂ} (hf : Continuous f) :
    Integrable (fun ω : ℝ × ℝ => f (nVec ω.1 ω.2)) skyProb :=
  (integrable_norm_iff (hf.comp continuous_nVec).aestronglyMeasurable).mp (integrable_comp hf.norm)

lemma cmean_rotZ {f : V3 → ℂ} (hf : Continuous f) (α : ℝ) :
    cmean (fun v => f (rotZ α v)) = cmean f := by
  let R := SkyRot.ofFam rotZFam α
  let g : Fit.Sph → ℂ := fun y => f (WithLp.ofLp (y : Fit.E3))
  have hg : Continuous g := hf.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  have h := R.integral_comp g
  rw [integral_skyMeasure (f := fun y => g (R.map y))
    (hg.comp R.continuous_map).aestronglyMeasurable,
    integral_skyMeasure hg.aestronglyMeasurable] at h
  exact h

/-- The complex coordinate `x + iy` in the equatorial plane. -/
def east (v : V3) := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

/-- The conjugate equatorial coordinate. -/
def west (v : V3) := (v 0 : ℂ) - (v 1 : ℂ) * Complex.I

/-- A monomial in the complex coordinates and the height. -/
def mode (a b c : ℕ) (v : V3) := east v ^ a * west v ^ b * (v 2 : ℂ) ^ c

lemma continuous_mode (a b c : ℕ) : Continuous (mode a b c) := by
  unfold mode east west
  fun_prop

def phase (α : ℝ) := Complex.exp (α * Complex.I)

lemma phase_ne_zero (α : ℝ) : phase α ≠ 0 := Complex.exp_ne_zero _

lemma east_rotZ (α : ℝ) (v : V3) : east (rotZ α v) = phase α * east v := by
  simp [east, rotZ_apply, rotZf, phase, Complex.exp_mul_I]
  linear_combination -(Complex.sin α * ↑(v 1)) * Complex.I_sq

lemma west_rotZ (α : ℝ) (v : V3) : west (rotZ α v) = (phase α)⁻¹ * west v := by
  rw [phase, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I]
  simp [west, rotZ_apply, rotZf]
  linear_combination -(Complex.sin α * ↑(v 1)) * Complex.I_sq

lemma mode_rotZ (α : ℝ) (a b c : ℕ) (v : V3) :
    mode a b c (rotZ α v) = (phase α ^ a / phase α ^ b) * mode a b c v := by
  change east (rotZ α v) ^ a * west (rotZ α v) ^ b * (v 2 : ℂ) ^ c = _
  rw [east_rotZ, west_rotZ, mode, mul_pow, mul_pow, inv_pow, div_eq_mul_inv]
  ring

/-- Angular spacing of a regular polygon. -/
def step (n : ℕ) := 2 * Real.pi / n

lemma phase_step {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (phase (step n)) n := by
  rw [phase, step, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, div_mul_eq_mul_div]
  exact Complex.isPrimitiveRoot_exp n hn.ne'

lemma phase_step_mul (n k : ℕ) : phase (k * step n) = phase (step n) ^ k := by
  rw [phase, phase, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

lemma ratio_ne_one {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    phase (step n) ^ a / phase (step n) ^ b ≠ 1 := by
  intro he
  exact hab ((phase_step (by omega : 0 < n)).pow_inj ha hb
    ((div_eq_one_iff_eq (pow_ne_zero _ (phase_ne_zero _))).mp he))

lemma cmean_mode_zero {a b : ℕ} (hab : a ≠ b) (c : ℕ) :
    cmean (mode a b c) = 0 := by
  let n := a + b + 1
  have h := cmean_rotZ (continuous_mode a b c) (step n)
  unfold cmean at h
  simp_rw [mode_rotZ] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp (show (phase (step n) ^ a / phase (step n) ^ b - 1) *
    cmean (mode a b c) = 0 by rw [sub_mul, one_mul]; exact sub_eq_zero.mpr h)).resolve_left
      (sub_ne_zero.mpr (ratio_ne_one (by unfold n; omega) (by unfold n; omega) hab))

/-- A regular polygon on the latitude of height `z`. -/
def point (z : ℝ) (n k : ℕ) : V3 := rotZ (k * step n) ![Real.sqrt (1 - z ^ 2), 0, z]

lemma point_height (z : ℝ) (n k : ℕ) : point z n k 2 = z := rfl

lemma point_unit {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) (n k : ℕ) :
    point z n k ⬝ᵥ point z n k = 1 := by
  have h : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  rw [point, rotZ_dot]
  simp [dotProduct, Fin.sum_univ_three, ← sq, Real.sq_sqrt h]

lemma point_inj {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) (n : ℕ) :
    InjOn (point z n) ↑(Finset.range n) := by
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have h : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have h₀ : east ![Real.sqrt (1 - z ^ 2), 0, z] ≠ 0 := by
    simpa [east] using (Real.sqrt_pos.mpr h).ne'
  have he' := congrArg east he
  simp only [point, east_rotZ, phase_step_mul] at he'
  exact (phase_step (by omega : 0 < n)).pow_inj hi' hj' (mul_right_cancel₀ h₀ he')

/-- Cancellation of all nonconstant azimuthal modes of the polygon. -/
theorem sum_mode_zero {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) (c : ℕ) (z : ℝ) :
    ∑ k ∈ Finset.range n, mode a b c (point z n k) = 0 := by
  let q := phase (step n) ^ a / phase (step n) ^ b
  have hq : q ^ n = 1 := by
    unfold q
    rw [div_pow, pow_right_comm _ a, pow_right_comm _ b,
      (phase_step (by omega : 0 < n)).pow_eq_one, one_pow, one_pow, div_one]
  have hs : ∑ k ∈ Finset.range n, q ^ k = 0 := by
    have hm := geom_sum_mul q n
    rw [hq, sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr (ratio_ne_one ha hb hab))
  have e (k : ℕ) : mode a b c (point z n k) =
      q ^ k * mode a b c ![Real.sqrt (1 - z ^ 2), 0, z] := by
    unfold point q
    rw [mode_rotZ, phase_step_mul, div_pow, pow_right_comm _ k a, pow_right_comm _ k b]
  simp_rw [e]
  rw [← Finset.sum_mul, hs, zero_mul]

end

end NullPenrose.Characteristic.SkyDesign
