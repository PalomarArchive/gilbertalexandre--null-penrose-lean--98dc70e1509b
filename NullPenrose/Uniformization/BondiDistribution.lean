module

public import NullPenrose.Uniformization.BondiAspect

/-!
# Distributional convergence in generator labels

Smooth ambient test functions distinguish continuous coefficients on
the physical sky. This converts the weak asymptotic hypothesis on the
angular metric to a separating system of bounded linear tests.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

variable {α : Exponent} [S : FunctionScale α]

open scoped ContDiff

theorem smooth_separates {f : Sph → ℝ} (hf : Continuous f)
    (h : ∀ (φ : Fit.E3 → ℝ), ContDiff ℝ ∞ φ →
      (∫ x : Sph, f x * φ (x:Fit.E3) ∂skyMeasure) = 0) :
    ∀ x, f x = 0 := by
  intro x
  by_contra hx
  have hpos : {y | 0 < f y * f x} ∈ 𝓝 x :=
    (hf.mul continuous_const).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show 0 < f x * f x by nlinarith [sq_pos_of_ne_zero hx]))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hpos
  let b : ContDiffBump (x : Fit.E3) := ⟨r/2, r, by positivity, by linarith⟩
  let g (y : Sph) := f y * (f x * b (y:Fit.E3))
  have hg : Continuous g := hf.mul (continuous_const.mul (b.continuous.comp continuous_subtype_val))
  have hn : 0 ≤ g := by
    intro y
    by_cases hy : dist y x < r
    · rw [Pi.zero_apply, show g y = (f y * f x) * b (y:Fit.E3) by unfold g; ring]
      exact mul_nonneg (le_of_lt (hball hy)) b.nonneg
    have hb : b (y:Fit.E3) = 0 := b.zero_of_le_dist (not_lt.mp hy)
    simp [g, hb]
  have hi : (∫ y, g y ∂skyMeasure) = 0 := h (fun z => f x * b z) (contDiff_const.mul b.contDiff)
  have hz := (integral_eq_zero_iff_of_nonneg hn (integrable_of_continuous hg)).mp hi
  have hsq : (∫ y, g y ^ 2 ∂skyMeasure) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hz] with y hy
    simp [hy]
  have h₀ := eq_zero_of_integral_sq hg hsq x
  have hb : b (x:Fit.E3) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  simp [g, hb, hx] at h₀

/-- Tensor convergence to the round metric against smooth ambient
test functions. Each defining integral has continuous integrand. -/
def DistributionalRound (A : ℝ → M) : Prop :=
  ∀ (p : Index) (φ : Fit.E3 → ℝ), ContDiff ℝ ∞ φ →
    Tendsto (fun t => ∫ x : Sph, (A t - round) p x * φ (x:Fit.E3) ∂skyMeasure)
      atTop (𝓝 0)

lemma smooth_test_integrable {φ : Fit.E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Integrable (fun x : Sph => φ (x:Fit.E3)) skyMeasure :=
  integrable_of_continuous (hφ.continuous.comp continuous_subtype_val)

/-- Tensor component tested against a fixed smooth function. -/
def smooth_test (p : Index) {φ : Fit.E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : M →L[ℝ] ℝ :=
  (density (smooth_test_integrable hφ)).comp (ContinuousLinearMap.proj p)

theorem DistributionalRound.weak {A : ℝ → M} (h : DistributionalRound A) :
    WeakZero (fun r => A r - round) := by
  let T : Set (M →L[ℝ] ℝ) := {L | ∃ (p : Index) (φ : Fit.E3 → ℝ)
    (hφ : ContDiff ℝ ∞ φ), L = smooth_test p hφ}
  refine ⟨T, ?_, ?_⟩
  · intro v hv
    ext p x
    exact smooth_separates (v p).sf.continuous
      (fun φ hφ => hv (smooth_test p hφ) ⟨p, φ, hφ, rfl⟩) x
  rintro L ⟨p, φ, hφ, rfl⟩
  exact h p φ hφ

/-- Consequences of the angular energy and the distributional boundary
condition, in the full norm of the metric. -/
theorem DistributionalRound.estimates {A dA : ℝ → M} {a : ℝ} (h : DistributionalRound A)
    (ha : 0 < a) (hd : ∀ r ∈ Ioi a, HasDerivAt A (dA r) r)
    (hi : IntegrableOn (fun t => t ^ 2 * ‖dA t‖ ^ 2) (Ioi a)) :
    IntegrableOn dA (Ioi a) ∧ Tendsto A atTop (𝓝 round) ∧
    (∀ r ∈ Ioi a, ‖A r - round‖ ≤ tail (fun t => ‖dA t‖) r) ∧
    IntegrableOn (fun r => ‖A r - round‖ ^ 2) (Ioi a) ∧
    (∫ r in Ioi a, ‖A r - round‖ ^ 2) ≤ 4 * (∫ t in Ioi a, t ^ 2 * ‖dA t‖ ^ 2) ∧
    Tendsto (fun r => Real.sqrt r * ‖A r - round‖) atTop (𝓝 0) := by
  have ht := metric_tail ha h.weak (fun r hr => (hd r hr).sub_const round)
    (derivative_measurable hd) hi
  exact ⟨ht.1, tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using ht.2.1.norm), ht.2.2⟩

end NullPenrose.Uniformization.Bondi
