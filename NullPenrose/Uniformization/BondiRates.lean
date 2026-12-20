module

public import NullPenrose.Uniformization.BondiAndAdSLimits

/-!
# Bondi projection error

The angular weight error involves the dual norm of the luminosity
density. The remaining projected terms are quadratic in the metric
and connection errors except for the linear projected connection.
Only eventual estimates on these two contributions are needed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

/-- The rate of the error in the projected energy and momentum. -/
def chargeError (C₁ C₂ : ℝ) (H W Z v : ℝ → ℝ) (r : ℝ) :=
  C₁ * H r * (Z r + r * (H r + W r + W r ^ 2)) +
  C₂ * r * (H r ^ 2 + |v r| + H r * W r + W r ^ 2)

lemma tendsto_of_sqrt_mul {f : ℝ → ℝ}
    (h : Tendsto (fun r => Real.sqrt r * f r) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have h' := h.div_atTop Real.tendsto_sqrt_atTop
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hr).ne'

lemma sqrt_product {f g : ℝ → ℝ}
    (hf : Tendsto (fun r => Real.sqrt r * f r) atTop (𝓝 0))
    (hg : Tendsto (fun r => Real.sqrt r * g r) atTop (𝓝 0)) :
    Tendsto (fun r => r * (f r * g r)) atTop (𝓝 0) := by
  have h := hf.mul hg
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hr]

lemma sqrt_square {f : ℝ → ℝ}
    (hf : Tendsto (fun r => Real.sqrt r * f r) atTop (𝓝 0)) :
    Tendsto (fun r => r * f r ^ 2) atTop (𝓝 0) := by
  simpa only [sq] using sqrt_product hf hf

lemma weight_error_tendsto {H W Z : ℝ → ℝ}
    (hH : Tendsto (fun r => Real.sqrt r * H r) atTop (𝓝 0))
    (hW : Tendsto (fun r => Real.sqrt r * W r) atTop (𝓝 0))
    (hZ : Tendsto (fun r => Z r / Real.sqrt r) atTop (𝓝 0)) :
    Tendsto (fun r => H r * (Z r + r * (H r + W r + W r ^ 2))) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun r => H r * Z r) atTop (𝓝 0) := by
    have h := hH.mul hZ
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr' := Real.sqrt_pos.mpr hr
    field_simp
  have h := ((h₁.add (sqrt_square hH)).add (sqrt_product hH hW)).add
    ((sqrt_square hW).mul (tendsto_of_sqrt_mul hH))
  simp only [zero_mul, add_zero] at h
  exact h.congr' (Eventually.of_forall fun r => by dsimp only; ring)

theorem chargeError_tendsto (C₁ C₂ : ℝ) {H W Z v : ℝ → ℝ}
    (hH : Tendsto (fun r => Real.sqrt r * H r) atTop (𝓝 0))
    (hW : Tendsto (fun r => Real.sqrt r * W r) atTop (𝓝 0))
    (hZ : Tendsto (fun r => Z r / Real.sqrt r) atTop (𝓝 0))
    (hv : Tendsto (fun r => r * v r) atTop (𝓝 0)) :
    Tendsto (chargeError C₁ C₂ H W Z v) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun r => r * |v r|) atTop (𝓝 0) := by
    have h := hv.abs
    rw [abs_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (abs_mul r _).trans (by rw [abs_of_nonneg hr])
  have h := ((weight_error_tendsto hH hW hZ).const_mul C₁).add
    (((((sqrt_square hH).add h₀).add (sqrt_product hH hW)).add (sqrt_square hW)).const_mul C₂)
  simp only [mul_zero, add_zero] at h
  exact h.congr' (Eventually.of_forall fun r => by unfold chargeError; ring)

end NullPenrose.Uniformization.Bondi
