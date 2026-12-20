module

public import NullPenrose.ShearedComplete.RNScale

/-!
# Divergence of the delay at critical impact, including the extremal potential
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN

variable {θ : Voltage} {a y ρ z : ℝ}

lemma drag_ratio (h : ρ < 1 / peak θ) (hz : z ∈ Icc (0:ℝ) 1) :
    1 + z^2 * drag θ ρ z = 1 / speed θ ρ z := by
  have hp := speed_pos h hz
  have ha := speed_sq h hz
  unfold barrier at ha
  unfold drag
  field_simp
  linear_combination ha

lemma speed_cost (h : ρ < 1 / peak θ) (h₀ : 0 ≤ ρ) (hz : z ∈ Icc (0:ℝ) 1) :
    1 / speed θ ρ z ≤ 1 + drag θ ρ z := by
  have hn : 0 ≤ drag θ ρ z := div_nonneg (mul_nonneg h₀ (factor_nonneg θ hz))
    (mul_nonneg (speed_pos h hz).le (add_pos one_pos (speed_pos h hz)).le)
  rw [← drag_ratio h hz]
  exact add_le_add (le_refl _) (mul_le_of_le_one_left hn (by nlinarith [hz.1,hz.2]))

lemma stationary (hz : z ∈ Ioo (0:ℝ) 1) (h : barrier θ z = peak θ) :
    2*z - 3*(1+θ.val^2)*z^2 + 4*θ.val^2*z^3 = 0 := by
  have he : IsLocalMax (barrier θ) z :=
    eventually_of_mem (Icc_mem_nhds hz.1 hz.2) fun _ hx => h.symm ▸ barrier_le θ hx
  have hd : HasDerivAt (barrier θ) (2*z - 3*(1+θ.val^2)*z^2 + 4*θ.val^2*z^3) z := by
    refine (((hasDerivAt_id' z).pow 2).mul (((hasDerivAt_id' z).const_sub 1).mul
      (((hasDerivAt_id' z).const_mul (θ.val^2)).const_sub 1))).congr_deriv ?_
    simp only [Pi.pow_apply,Pi.mul_apply]
    ring
  exact he.hasDerivAt_eq_zero hd

lemma peak_remainder (hz : z ∈ Ioo (0:ℝ) 1) (h : barrier θ z = peak θ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    peak θ - barrier θ t ≤ 5 * (t-z)^2 := by
  let W := -1 + (1+θ.val^2)*(t+2*z) - θ.val^2*(t^2+2*t*z+3*z^2)
  have h₁ : peak θ - barrier θ t = W * (t-z)^2 := by
    have hs := stationary hz h
    rw [← h]
    unfold W barrier factor
    linear_combination -(t-z) * hs
  have h₂ : 0 ≤ t^2 + 2*t*z + 3*z^2 := by nlinarith [sq_nonneg (t+z)]
  have h₃ : (1+θ.val^2)*(t+2*z) ≤ 2*3 :=
    mul_le_mul (by linarith [voltage_sq θ]) (by linarith [ht.2,hz.2])
      (by linarith [ht.1,hz.1]) (by norm_num)
  rw [h₁]
  exact mul_le_mul_of_nonneg_right (by unfold W; linarith [mul_nonneg (sq_nonneg θ.val) h₂])
    (sq_nonneg _)

lemma speed_upper (h : ρ < 1 / peak θ) (h₀ : 0 ≤ ρ) (hz : z ∈ Ioo (0:ℝ) 1)
    (he : barrier θ z = peak θ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz' : z ≤ t)
    (hm : 1 - ρ * peak θ ≤ (t-z)^2) :
    speed θ ρ t ≤ 9 * (t-z) := by
  have hρ : ρ ≤ 16 := by
    have := (lt_div_iff₀ (peak_pos θ)).mp h
    nlinarith [mul_le_mul_of_nonneg_left (peak_lower θ) h₀]
  have hp := mul_le_mul hρ (peak_remainder hz he ht) (sub_nonneg.mpr (barrier_le θ ht))
    (by norm_num : (0:ℝ) ≤ 16)
  rw [← sq_le_sq₀ (speed_pos h ht).le (by linarith),speed_sq h ht]
  linarith

lemma delay_log (h : ρ < 1 / peak θ) (h₀ : 0 ≤ ρ)
    (hz : z ∈ Ioo (0:ℝ) 1) (he : barrier θ z = peak θ)
    {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1-z) (hc : 1 - ρ * peak θ ≤ δ^2) :
    Real.log ((1-z)/δ) ≤ 9 * (1 + delay θ ρ) := by
  have hz1 : z+δ ≤ 1 := by linarith
  have h0 : 0 ≤ z+δ := by linarith [hz.1]
  have hi := (intervalIntegrable_const (c := (1:ℝ))).add (drag_int h)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] (fun t : ℝ => (1:ℝ)) + drag θ ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    exact (one_div_pos.mpr (speed_pos h ht')).le.trans (speed_cost h h₀ ht')
  have hm := intervalIntegral.integral_mono_interval h0 hz1 le_rfl hn hi
  have hj : IntervalIntegrable (fun t => 1/(t-z)) volume (z+δ) 1 :=
    (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
      (fun t ht => (show 0 < t-z by change z+δ ≤ t ∧ t ≤ 1 at ht; linarith [ht.1]).ne')
      : ContinuousOn (fun t => 1/(t-z)) (Icc (z+δ) 1)).intervalIntegrable_of_Icc hz1
  have hI : IntervalIntegrable ((fun t : ℝ => (1:ℝ)) + drag θ ρ) volume (z+δ) 1 :=
    hi.mono_set (by rw [uIcc_of_le hz1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 le_rfl)

  have hstep : (∫ t in z+δ..1, 1/(t-z)) ≤
      ∫ t in z+δ..1, 9 * (1 + drag θ ρ t) := by
    refine intervalIntegral.integral_mono_on hz1 hj (hI.const_mul 9) fun t ht => ?_
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨h0.trans ht.1,ht.2⟩
    have ht0 : δ ≤ t-z := by linarith [ht.1]
    have hg := speed_upper h h₀ hz he ht' (by linarith)
      (hc.trans (pow_le_pow_left₀ hd.le ht0 _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (speed_cost h h₀ ht') (by norm_num : (0:ℝ) ≤ 9))
    have hp := speed_pos h ht'
    have ht1 := hd.trans_le ht0
    field_simp
    linarith
  rw [intervalIntegral.integral_comp_sub_right (f := fun t => 1/t),
    add_sub_cancel_left, integral_one_div_of_pos hd (sub_pos.mpr hz.2),
    intervalIntegral.integral_const_mul] at hstep
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 9))
  refine hm.trans ?_
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (intervalIntegrable_const (c := (1:ℝ))) (drag_int h)]
  simp [delay,drag]

theorem delay_unbounded (θ : Voltage) (M : ℝ) : ∃ ρ, 0 < ρ ∧ ρ < 1 / peak θ ∧ M < delay θ ρ := by
  obtain ⟨z,hz,he⟩ := critical_point θ
  let t := 9*(2 + |M|)
  have ht : 0 ≤ t := by unfold t; positivity
  let δ := (1-z) / Real.exp t
  have hd : 0 < δ := div_pos (sub_pos.mpr hz.2) (Real.exp_pos _)
  have hδ : δ ≤ 1-z := div_le_self (sub_nonneg.mpr hz.2.le) (Real.one_le_exp ht)
  have hδ₁ : δ < 1 := by linarith [hz.1]
  let r := (1 - δ^2) / peak θ
  have h0 : 0 < r := div_pos (by nlinarith) (peak_pos θ)
  have h : r < 1 / peak θ :=
    div_lt_div_of_pos_right (by nlinarith) (peak_pos θ)
  have hc : 1 - r * peak θ ≤ δ^2 := by
    rw [show r * peak θ = 1 - δ^2 from div_mul_cancel₀ _ (peak_pos θ).ne']
    linarith
  have hk := delay_log h h0.le hz he hd hδ hc
  rw [show (1-z)/δ = Real.exp t by unfold δ; field_simp [(sub_pos.mpr hz.2).ne'],
    Real.log_exp] at hk
  exact ⟨r,h0,h,by unfold t at hk; linarith [le_abs_self M]⟩

end RN


end

end NullPenrose.ShearedFit
