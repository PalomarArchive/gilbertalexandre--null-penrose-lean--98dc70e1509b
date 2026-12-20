module

public import NullPenrose.ShearedComplete.RNTail
public import NullPenrose.ShearedComplete.RNWeights

/-!
# Uniform near-horizon estimates at all voltages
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


def rise (θ : Voltage) := 32 + 2 / length θ 0

lemma length_zero_pos (θ : Voltage) : 0 < length θ 0 := length_pos (one_div_pos.mpr (peak_pos θ))

lemma rise_ge (θ : Voltage) : 32 ≤ rise θ :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (length_zero_pos θ).le)

lemma rise_pos (θ : Voltage) : 0 < rise θ := lt_of_lt_of_le (by norm_num) (rise_ge θ)

namespace Sub

variable {θ : Voltage} {a y s : ℝ} (h : Sub θ a y)
include h

lemma R_bound (hs : 0 ≤ s) : R θ a y s ≤ a+s := by
  rcases eq_or_lt_of_le hs with h₀|hs
  · rw [← h₀,h.R_zero,add_zero]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (R θ a y) (fun t => D θ a y (R θ a y t))
    hs (fun t ht => (h.diff_R ht.1).continuousAt.continuousWithinAt) (fun t ht => h.diff_R ht.1.le)
  rw [h.R_zero,sub_zero] at he
  linarith [(div_le_iff₀ hs).mp (he.symm.trans_le (h.D_le (h.ge ht.1.le)))]

lemma f_near (hs : 0 ≤ s) (hb : 32*s ≤ a) : fY θ a y s ≤ 1/32 := by
  have hr := h.pos hs
  have hu := h.ge hs
  have ha := h.ha
  unfold fY f factor
  refine (mul_le_of_le_one_right (sub_nonneg.mpr (div_le_one_of_le₀ hu hr.le))
    (sub_le_self _ (show 0 ≤ θ.val^2*(a/R θ a y s) by positivity))).trans ?_
  field_simp
  linarith [h.R_bound hs]


lemma g_near (hs : 0 ≤ s) (hb : 32*s ≤ a) : a^2/2 ≤ gY θ a y s ^ 2 := by
  have hr := h.pos hs
  have h₁ := pow_le_pow_left₀ h.ha.le (h.ge hs) 2
  have h₂ : y * fY θ a y s ≤ 16*a^2*(1/32) :=
    mul_le_mul h.coarse (h.f_near hs hb) (f_nonneg θ h.ha (h.ge hs)) (by positivity)
  rw [gY,g,mul_pow,h.D_sq hs,mul_sub,mul_one,mul_div_cancel₀ _
    (pow_ne_zero 2 hr.ne')]
  unfold fY at h₂
  linarith

lemma l_near (hs : 0 ≤ s) (hb : 32*s ≤ a) :
    lY θ a y s ≤ (2/a^2)*s := by
  rcases eq_or_lt_of_le hs with h₀|hs
  · rw [← h₀,h.l_zero,mul_zero]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (lY θ a y) (fun t => fY θ a y t / gY θ a y t^2)
    hs (fun t ht => (h.l_diff ht.1).continuousAt.continuousWithinAt) (fun t ht => h.l_diff ht.1.le)
  rw [h.l_zero,sub_zero,sub_zero] at he
  have hv : 32*t ≤ a := by linarith [ht.2]
  apply (div_le_iff₀ hs).mp
  rw [← he]
  have hg := h.g_pos ht.1.le
  have ha := h.ha
  field_simp
  nlinarith [h.f_near ht.1.le hv,h.g_near ht.1.le hv]


lemma L_lower : length θ 0 ≤ a * Lker θ a y := by
  rw [Lker,mul_div_cancel₀ _ h.ha.ne']
  exact length_mono h.ratio_nonneg h.ratio_lt

lemma l_scale (hs : 0 ≤ s) : a * lY θ a y s ≤ rise θ * Lker θ a y * (1+s) := by
  have ha := h.ha
  have hp := length_zero_pos θ
  have hL := h.L_pos
  have hk := rise_pos θ
  by_cases hb : 32*s ≤ a
  · calc
      _ ≤ a * ((2/a^2)*s) := mul_le_mul_of_nonneg_left (h.l_near hs hb) ha.le
      _ = 2 / length θ 0 * (length θ 0 / a) * s := by field_simp
      _ ≤ _ := by
        have hu : 2 / length θ 0 ≤ rise θ := le_add_of_nonneg_left (by norm_num)
        have hv : length θ 0 / a ≤ Lker θ a y := (div_le_iff₀' ha).mpr h.L_lower
        gcongr
        linarith
  calc
    _ ≤ a * Lker θ a y := mul_le_mul_of_nonneg_left (h.l_bounds_s hs).2 ha.le
    _ ≤ rise θ * (1+s) * Lker θ a y := by
      gcongr
      nlinarith [rise_ge θ]
    _ = _ := by ring


lemma chi_bound : chi θ a y ≤ 2 * Lker θ a y := by
  let F := fun z => factor θ z / (speed θ (y/a^2) z * (1 + speed θ (y/a^2) z))
  have hc : ContinuousOn F (Icc 0 1) := by
    intro z hz
    have hd : ContinuousAt (speed θ (y/a^2)) z :=
      (smooth_speed h.ratio_lt hz).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hp := speed_pos h.ratio_lt hz
    refine ContinuousAt.continuousWithinAt ?_
    unfold F factor
    fun_prop (disch := positivity)
  have he : (∫ z in (0:ℝ)..1, F z) ≤ length θ (y/a^2) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (hc.intervalIntegrable_of_Icc zero_le_one) (dist_int h.ratio_lt)
    intro z hz
    have hp := speed_pos h.ratio_lt hz
    have hl := speed_le h.ratio_nonneg hz θ
    apply div_le_div_of_nonneg_left (factor_nonneg θ hz) (by positivity)
    rw [pow_succ',mul_le_mul_iff_right₀ hp]
    nlinarith
  rw [chi,Lker,← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left he (div_nonneg two_pos.le h.ha.le)


lemma iso_integral :
    IntegrableOn (isotropic θ a y) (Ioi 0) ∧
      (∫ s in Ioi (0:ℝ), isotropic θ a y s) ≤ 1 := by
  have he : isotropic θ a y = fun s =>
      (shiftedK θ a y 1 s - shiftedK θ a y 0 s) / (2 * Lker θ a y) := by
    funext s
    rw [isotropic,shiftedK,shiftedK]
    ring
  have h₁ := h.integrableK 1
  have h₀ := h.integrableK 0
  have hf (u : ℝ) : (∫ s in Ioi (0:ℝ), shiftedK θ a y u s) = baseX θ a y u :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 (h.integrableK u) tendsto_id)
      (h.tends_shiftK u)
  rw [he]
  refine ⟨Integrable.div_const (h₁.fun_sub h₀) _,?_⟩
  rw [MeasureTheory.integral_div,integral_sub h₁ h₀,hf,hf,baseX,baseX,
    div_le_one (mul_pos two_pos h.L_pos)]
  linarith [h.chi_bound]


lemma inverse_integral (c : ℝ) :
    IntegrableOn (fun s => c*a * (gY θ a y s / R θ a y s ^ 3)) (Ioi 0) ∧
      (∫ s in Ioi (0:ℝ), c*a * (gY θ a y s / R θ a y s ^ 3)) = c := by
  have hi : (∫ s in Ioi (0:ℝ), gY θ a y s / R θ a y s ^ 3) = -0 - (-(R θ a y)⁻¹) 0 := by
    refine integral_Ioi_of_hasDerivAt_of_nonneg' ?_ (fun s hs =>
      div_nonneg (h.g_pos hs.le).le (pow_nonneg (h.pos hs.le).le _)) h.tendsto_R.inv_tendsto_atTop.neg
    intro s hs
    have hr := h.pos hs
    refine ((h.diff_R hs).inv hr.ne').neg.congr_deriv ?_
    unfold gY g
    field_simp
  refine ⟨Integrable.const_mul h.invCube_int _,?_⟩
  rw [integral_const_mul,hi,Pi.neg_apply,Pi.inv_apply,h.R_zero]
  field_simp [h.ha.ne']
  ring

lemma aniso_uniform (hs : 0 ≤ s) :
    |anisotropic θ a y s| * Real.sqrt y ^ 2 ≤
      (112:ℝ) * a * (gY θ a y s / R θ a y s ^ 3) := by
  have hg := h.g_pos hs
  have hr := h.pos hs
  have hL := h.L_pos
  have ha := h.ha
  obtain ⟨hl,hk⟩ := h.l_bounds_s hs
  rw [Real.sq_sqrt h.hy,anisotropic,abs_div,abs_of_pos (mul_pos two_pos hL),hY,
    abs_mul,abs_mul,abs_mul,abs_of_pos two_pos,abs_of_pos hg,abs_of_nonneg hl]
  have hb := tidal_bound θ ha (h.ge hs)
  have hy := h.hy
  calc
    _ ≤ 2 * (7 / R θ a y s ^ 4) * gY θ a y s * Lker θ a y / (2 * Lker θ a y) *
        (16 * a ^ 2) := by gcongr; exact h.coarse
    _ ≤ _ := by
      field_simp
      linarith [h.ge hs]


lemma current_uniform (hs : 0 ≤ s) :
    |chargeWeight θ a y s / (1+s)| * Real.sqrt y ≤
      4 * rise θ * a * (gY θ a y s / R θ a y s ^ 3) := by
  have hg := h.g_pos hs
  have hr := h.pos hs
  have hL := h.L_pos
  have ha := h.ha
  obtain ⟨hl,-⟩ := h.l_bounds_s hs
  obtain ⟨hq,hq'⟩ := charge_bounds θ ha
  rw [chargeWeight,wY,abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2 * a * gY θ a y s * lY θ a y s / R θ a y s ^ 3 /
        (2 * Lker θ a y) / (1+s) * (4*a) := by gcongr; exact h.sqrt_le
    _ ≤ _ := by
      field_simp
      linarith [h.l_scale hs]

end Sub

end RN


end

end NullPenrose.ShearedFit
