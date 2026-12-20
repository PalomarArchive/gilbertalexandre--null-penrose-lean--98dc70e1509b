module

public import NullPenrose.Characteristic.Boost

/-!
# Optimizing the measured time direction

The energy and spatial dipole are the zeroth and first sky moments of the
same density. Pairing with the hyperboloid of future unit time vectors
gives the invariant bound, with equality equivalent to saturation in a
rest frame.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace SkyMomentum

open Boost

/-- The observed energy and spatial moment of a doubled mass aspect. -/
def energy (F : ℝ → ℝ → ℝ) : ℝ := (∫ ω : ℝ × ℝ, F ω.1 ω.2 ∂skyProb) / 2

def dipole (F : ℝ → ℝ → ℝ) : FiniteInequality.E3 :=
  (1 / 2 : ℝ) • ∫ ω : ℝ × ℝ, F ω.1 ω.2 • (WithLp.toLp 2 (nVec ω.1 ω.2) : FiniteInequality.E3) ∂skyProb

/-- Twice the observed energy paired with a boosted time direction. -/
def pair (v : V3) (t : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ ω : ℝ × ℝ, fac v t (nVec ω.1 ω.2) * F ω.1 ω.2 ∂skyProb

lemma int_pair {F : ℝ → ℝ → ℝ} (hF : C2 F) (v : V3) (t : ℝ) :
    Integrable (fun ω : ℝ × ℝ => fac v t (nVec ω.1 ω.2) * F ω.1 ω.2) skyProb :=
  integrable_skyProb (((fac_C2 v t).continuous.comp continuous_nVec).mul hF).continuousOn

lemma pair_add {F G : ℝ → ℝ → ℝ} (hF : C2 F) (hG : C2 G) (v : V3) (t : ℝ) :
    pair v t (fun θ φ => F θ φ + G θ φ) = pair v t F + pair v t G := by
  unfold pair
  simp_rw [mul_add]
  exact integral_add (int_pair hF v t) (int_pair hG v t)

lemma int_dipole {F : ℝ → ℝ → ℝ} (hF : C2 F) :
    Integrable (fun ω : ℝ × ℝ => F ω.1 ω.2 • (WithLp.toLp 2 (nVec ω.1 ω.2) : FiniteInequality.E3)) skyProb := by
  have hc : Continuous (fun ω : ℝ × ℝ =>
      F ω.1 ω.2 • (WithLp.toLp 2 (nVec ω.1 ω.2) : FiniteInequality.E3)) :=
    hF.smul ((PiLp.continuous_toLp 2 _).comp continuous_nVec)
  obtain ⟨C, hC⟩ := isCompact_skyDomain.exists_bound_of_continuousOn hc.continuousOn
  exact SphereGreenOperator.integrable_skyProb_of_bound hc.aestronglyMeasurable
    (C := C) fun ω hω => (mul_le_of_le_one_left (norm_nonneg _) (sin_le_one _)).trans (hC ω hω)

lemma dipole_projection {F : ℝ → ℝ → ℝ} (hF : C2 F) (v : V3) :
    inner ℝ (WithLp.toLp 2 v : FiniteInequality.E3) (dipole F) =
      (∫ ω : ℝ × ℝ, (v ⬝ᵥ nVec ω.1 ω.2) * F ω.1 ω.2 ∂skyProb) / 2 := by
  rw [dipole, inner_smul_right, ← innerSL_apply_apply, ← ContinuousLinearMap.integral_comp_comm
    _ (int_dipole hF), one_div, inv_mul_eq_div]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [innerSL_apply_apply, inner_smul_right, ← Schauder.dotE_eq_inner, mul_comm]
  rfl

/-- Boost covariance of the energy directly from the observed dipole. -/
theorem pair_eq {F : ℝ → ℝ → ℝ} (hF : C2 F) {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    pair v t F = 2 * (cosh t * energy F + sinh t * inner ℝ (WithLp.toLp 2 v : FiniteInequality.E3) (dipole F)) := by
  have hi : Integrable (fun ω : ℝ × ℝ => (v ⬝ᵥ nVec ω.1 ω.2) * F ω.1 ω.2) skyProb :=
    integrable_skyProb ((continuous_const.dotProduct continuous_nVec).mul hF).continuousOn
  rw [dipole_projection hF, energy, pair]
  simp only [fac_eq hv t (nVec_unit _ _), raw, add_mul, mul_assoc]
  rw [integral_add ((int_C2 hF).const_mul _) (hi.const_mul _),
    integral_const_mul, integral_const_mul]
  ring

/-- There is a unit axis opposite any given spatial vector. -/
lemma opposite_axis (D : FiniteInequality.E3) :
    ∃ v : V3, v ⬝ᵥ v = 1 ∧ inner ℝ (WithLp.toLp 2 v : FiniteInequality.E3) D = -‖D‖ := by
  by_cases hd : D = 0
  · exact ⟨nVec 0 0, nVec_unit _ _, by simp [hd]⟩
  have hn := norm_pos_iff.mpr hd
  let a := (-1 / ‖D‖) • D
  refine ⟨WithLp.ofLp a, ?_, ?_⟩
  · rw [dot_ofLp]
    simp only [a, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_norm]
    field_simp
  · change inner ℝ ((-1 / ‖D‖) • D) D = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp

/-- The boost used to optimize the lower bound, with the mass parameter
strictly positive. -/
lemma optimizing_pair {F : ℝ → ℝ → ℝ} (hF : C2 F) {m : ℝ} (hm : 0 < m) :
    ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧
      m * pair v t F = 2 * (Real.sqrt (‖dipole F‖ ^ 2 + m ^ 2) * energy F - ‖dipole F‖ ^ 2) := by
  obtain ⟨v, hv, hd⟩ := opposite_axis (dipole F)
  let t := arsinh (‖dipole F‖ / m)
  have hs : sinh t = ‖dipole F‖ / m := sinh_arsinh _
  have hc : cosh t * m = Real.sqrt (‖dipole F‖ ^ 2 + m ^ 2) := by
    have hp := mul_pos (cosh_pos t) hm
    have h : (cosh t * m) ^ 2 = ‖dipole F‖ ^ 2 + m ^ 2 := by
      have h := cosh_sq_sub_sinh_sq t
      rw [hs] at h
      field_simp at h
      nlinarith
    rw [← h, Real.sqrt_sq hp.le]
  refine ⟨v, t, hv, ?_⟩
  rw [pair_eq hF hv, hd, hs, ← hc]
  field_simp
  ring

lemma pair_mass {F : ℝ → ℝ → ℝ} (hF : C2 F) {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    energy F ^ 2 ≤ ‖dipole F‖ ^ 2 + (pair v t F / 2) ^ 2 := by
  let a := (WithLp.toLp 2 v : FiniteInequality.E3)
  have hn : ‖a‖ = 1 := by
    have h : ‖a‖ ^ 2 = 1 := (norm_sq_toLp v).trans hv
    nlinarith [norm_nonneg a]
  have hi := abs_real_inner_le_norm a (dipole F)
  rw [hn, one_mul] at hi
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hsq
  rw [pair_eq hF hv]
  let c := inner ℝ a (dipole F)
  change energy F ^ 2 ≤ ‖dipole F‖ ^ 2 + (2 * (cosh t * energy F + sinh t * c) / 2) ^ 2
  change c ^ 2 ≤ _ at hsq
  linear_combination hsq + (sq_nonneg (sinh t * energy F + cosh t * c)) +
    (c ^ 2 - energy F ^ 2) * cosh_sq_sub_sinh_sq t

theorem invariant {F : ℝ → ℝ → ℝ} (hF : C2 F) {m : ℝ} (hm : 0 < m)
    (h : ∀ (v : V3), v ⬝ᵥ v = 1 → ∀ t, 2 * m ≤ pair v t F) :
    Real.sqrt (‖dipole F‖ ^ 2 + m ^ 2) ≤ energy F := by
  obtain ⟨v, t, hv, he⟩ := optimizing_pair hF hm
  have hk := mul_le_mul_of_nonneg_left (h v hv t) hm.le
  rw [he] at hk
  have hp : 0 < Real.sqrt (‖dipole F‖ ^ 2 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
  apply le_of_mul_le_mul_left _ hp
  nlinarith [Real.sq_sqrt (show 0 ≤ ‖dipole F‖ ^ 2 + m ^ 2 by positivity)]

/-- The invariant inequality is sharp exactly when it is sharp in some frame. -/
theorem invariant_eq_iff {F : ℝ → ℝ → ℝ} (hF : C2 F) {m : ℝ} (hm : 0 < m)
    (h : ∀ (v : V3), v ⬝ᵥ v = 1 → ∀ t, 2 * m ≤ pair v t F) :
    energy F = Real.sqrt (‖dipole F‖ ^ 2 + m ^ 2) ↔
      ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ pair v t F = 2 * m := by
  have hsq := Real.sq_sqrt (show 0 ≤ ‖dipole F‖ ^ 2 + m ^ 2 by positivity)
  constructor
  · intro he
    obtain ⟨v, t, hv, hk⟩ := optimizing_pair hF hm
    refine ⟨v, t, hv, mul_left_cancel₀ hm.ne' ?_⟩
    rw [hk, he]
    nlinarith
  · rintro ⟨v, t, hv, he⟩
    refine le_antisymm ?_ (invariant hF hm h)
    have hk := pair_mass hF hv t
    rw [he] at hk
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Real.sqrt_nonneg _) (by nlinarith)

end SkyMomentum

end

end NullPenrose.Characteristic
