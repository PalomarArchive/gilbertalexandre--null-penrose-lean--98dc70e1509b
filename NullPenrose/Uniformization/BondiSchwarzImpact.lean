module

public import NullPenrose.Uniformization.BondiSchwarzQuadrature

/-!
# Variation of the angle and retarded time

Differentiation is performed at fixed areal radius. Keeping squared
impact as the parameter handles vanishing angular momentum with
the same identities as every other generator.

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

variable {θ : Voltage} {a y r ρ z : ℝ}

def oscDy (θ : Voltage) (ρ z : ℝ) := barrier θ z / (2 * speed θ ρ z^3)
def arcDy (θ : Voltage) (a y r : ℝ) := lens (oscDy θ) a y r / a^2
def delayDensity (θ : Voltage) (ρ z : ℝ) := ρ * lag θ ρ z

section
variable (hu : ρ < 1 / peak θ) (hz : z ∈ Icc (0:ℝ) 1)
include hu hz

lemma speed_rho :
    HasDerivAt (fun t => speed θ t z)
      (-barrier θ z / (2 * speed θ ρ z)) ρ := by
  refine ((((hasDerivAt_id' ρ).mul_const _).const_sub 1).sqrt
    (Real.sqrt_pos.mp (speed_pos hu hz)).ne').congr_deriv ?_
  simp [speed]

lemma osc_rho :
    HasDerivAt (fun t => osc θ t z) (oscDy θ ρ z) ρ := by
  refine ((hasDerivAt_const ρ (1:ℝ)).div (speed_rho hu hz) (speed_pos hu hz).ne').congr_deriv ?_
  rw [oscDy]
  field_simp [(speed_pos hu hz).ne']
  ring

lemma delayDensity_rho :
    HasDerivAt (fun t => delayDensity θ t z) (stretch θ ρ z / 2) ρ := by
  have hs := speed_rho hu hz
  have hp := speed_pos hu hz
  have hd := (hasDerivAt_const ρ (1:ℝ)).div (hs.mul (hs.const_add 1))
    (mul_pos hp (add_pos one_pos hp)).ne'
  refine ((hasDerivAt_id' ρ).mul hd).congr_deriv ?_
  rw [stretch]
  have he := speed_sq hu hz
  simp only [Pi.div_apply,Pi.mul_apply]
  field_simp [(add_pos one_pos hp).ne']
  linear_combination (1 + 2*speed θ ρ z) * he

lemma combine : osc θ ρ z + 2*ρ*oscDy θ ρ z = stretch θ ρ z := by
  have hs := speed_pos hu hz
  rw [osc,oscDy,stretch]
  field_simp
  linarith only [speed_sq hu hz]

end

variable (h : Sub θ a y)
include h

lemma regular_oscDy : Regular (oscDy θ) (y/a^2) := by
  intro z hz
  refine ContDiffAt.div ?_ (contDiffAt_const.mul ((smooth_speed h.ratio_lt hz).pow 3))
    (mul_ne_zero two_ne_zero (pow_ne_zero _ (speed_pos h.ratio_lt hz).ne'))
  unfold barrier factor
  fun_prop

lemma regular_delay : Regular (delayDensity θ) (y/a^2) :=
  fun _ hz => contDiffAt_fst.mul (regular_lag h _ hz)

lemma lens_y {f g : ℝ → ℝ → ℝ} (hf : Regular f (y/a^2))
    (hg : ∀ z ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => f t z) (g (y/a^2) z) (y/a^2))
    (hr : a ≤ r) :
    HasDerivAt (fun t => lens f a t r) (lens g a y r / a^2) y := by
  have hz : uIcc 0 (a/r) ⊆ Icc 0 1 := by
    rw [uIcc_of_le (compact h hr).1]
    exact Icc_subset_Icc_right (compact h hr).2
  have hd := integral_partial (F := f) (G := g (y/a^2)) (u := 0) (v := a/r)
    (x := y/a^2) (fun z ht => hf z (hz ht)) (fun z ht => hg z (hz ht))
  refine ((hd.comp y ((hasDerivAt_id' y).div_const (a^2))).div_const a).congr_deriv ?_
  unfold lens
  ring

lemma arc_y (hr : a ≤ r) :
    HasDerivAt (fun t => arc θ a t r) (arcDy θ a y r) y :=
  lens_y h (regular_osc h) (fun _ hz => osc_rho h.ratio_lt hz) hr

lemma lens_integrable {f : ℝ → ℝ → ℝ} (hf : Regular f (y/a^2)) (hr : a ≤ r) :
    IntervalIntegrable (f (y/a^2)) MeasureTheory.volume 0 (a/r) := by
  apply ContinuousOn.intervalIntegrable_of_Icc (compact h hr).1
  intro t ht
  have hi := hf t ⟨ht.1, ht.2.trans (compact h hr).2⟩
  exact (hi.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma arc_sensitivity (hr : a ≤ r) :
    arc θ a y r + 2 * y * arcDy θ a y r = sensitivity θ a y r := by
  have he : (∫ z in (0:ℝ)..a/r, stretch θ (y/a^2) z) =
      (∫ z in (0:ℝ)..a/r, osc θ (y/a^2) z) +
      2*(y/a^2) * ∫ z in (0:ℝ)..a/r, oscDy θ (y/a^2) z := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (lens_integrable h (regular_osc h) hr)
      ((lens_integrable h (regular_oscDy h) hr).const_mul _)]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (compact h hr).1] at hz
    exact (combine h.ratio_lt ⟨hz.1,hz.2.trans (compact h hr).2⟩).symm
  unfold arc arcDy sensitivity lens
  rw [he]
  ring

lemma retard_y (hr : a ≤ r) :
    HasDerivAt (fun t => retard θ a t r) (sensitivity θ a y r / 2) y := by
  have he : (fun t => retard θ a t r) = fun t => a^2 * lens (delayDensity θ) a t r := by
    funext t
    simp only [retard,lens,delayDensity,intervalIntegral.integral_const_mul]
    field_simp [h.ha.ne']
  have hd := lens_y h (g := fun u v => stretch θ u v / 2) (regular_delay h)
    (fun _ hz => delayDensity_rho h.ratio_lt hz) hr
  rw [he]
  refine (hd.const_mul (a^2)).congr_deriv ?_
  simp only [lens,intervalIntegral.integral_div,sensitivity]
  field_simp [h.ha.ne']

end Exterior

end NullPenrose.ShearedFit.RN
