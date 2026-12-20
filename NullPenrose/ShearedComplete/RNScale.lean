module

public import NullPenrose.ShearedComplete.RNImpact

/-!
# Scale-invariant delay and angular length of the charged comparison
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

variable {θ : Voltage} {a y ρ u z : ℝ}

def drag (θ : Voltage) (ρ z : ℝ) :=
  ρ * factor θ z / (speed θ ρ z * (1 + speed θ ρ z))

def dist (θ : Voltage) (ρ z : ℝ) := factor θ z / speed θ ρ z ^ 3

lemma speed_sq (h : ρ < 1 / peak θ) (hz : z ∈ Icc (0:ℝ) 1) :
    speed θ ρ z ^ 2 = 1 - ρ * barrier θ z :=
  Real.sq_sqrt (Real.sqrt_pos.mp (speed_pos h hz)).le

lemma speed_le (h : 0 ≤ ρ) (hz : z ∈ Icc (0:ℝ) 1) (θ : Voltage) : speed θ ρ z ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self _ (mul_nonneg h (barrier_nonneg θ hz)))

lemma smooth_speed (h : ρ < 1 / peak θ) (hz : z ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (speed θ).uncurry (ρ,z) := by
  refine ContDiffAt.sqrt ?_ (Real.sqrt_pos.mp (speed_pos h hz)).ne'
  unfold barrier factor
  fun_prop

lemma smooth_drag (h : ρ < 1 / peak θ) (hz : z ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (drag θ).uncurry (ρ,z) := by
  have hp := speed_pos h hz
  have hd := smooth_speed h hz
  refine ContDiffAt.div ?_ (hd.mul (contDiffAt_const.add hd))
    (mul_ne_zero hp.ne' (add_pos one_pos hp).ne')
  unfold factor
  fun_prop

lemma smooth_dist (h : ρ < 1 / peak θ) (hz : z ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (dist θ).uncurry (ρ,z) := by
  refine ContDiffAt.div ?_ ((smooth_speed h hz).pow 3) (pow_ne_zero _ (speed_pos h hz).ne')
  unfold factor
  fun_prop

lemma drag_cont (h : ρ < 1 / peak θ) : ContinuousOn (drag θ ρ) (Icc 0 1) :=
  fun _ hz => ((smooth_drag h hz).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma dist_cont (h : ρ < 1 / peak θ) : ContinuousOn (dist θ ρ) (Icc 0 1) :=
  fun _ hz => ((smooth_dist h hz).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma drag_int (h : ρ < 1 / peak θ) :
    IntervalIntegrable (drag θ ρ) volume 0 1 :=
  (drag_cont h).intervalIntegrable_of_Icc zero_le_one

lemma dist_int (h : ρ < 1 / peak θ) :
    IntervalIntegrable (dist θ ρ) volume 0 1 :=
  (dist_cont h).intervalIntegrable_of_Icc zero_le_one

lemma smooth_delay (h : ρ < 1 / peak θ) : ContDiffAt ℝ 2 (delay θ) ρ :=
  smooth_integral (f := drag θ) (fun _ hz => smooth_drag h hz)

lemma smooth_length (h : ρ < 1 / peak θ) : ContDiffAt ℝ 2 (length θ) ρ :=
  smooth_integral (f := dist θ) (fun _ hz => smooth_dist h hz)

lemma speed_anti (h : ρ ≤ u) (hz : z ∈ Icc (0:ℝ) 1) (θ : Voltage) :
    speed θ u z ≤ speed θ ρ z :=
  Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_right h (barrier_nonneg θ hz)) _)

lemma length_mono (h : ρ ≤ u) (hu : u < 1 / peak θ) : length θ ρ ≤ length θ u := by
  refine intervalIntegral.integral_mono_on zero_le_one (dist_int (h.trans_lt hu))
    (dist_int hu) fun t ht => ?_
  exact div_le_div_of_nonneg_left (factor_nonneg θ ht) (pow_pos (speed_pos hu ht) _)
    (pow_le_pow_left₀ (speed_pos hu ht).le (speed_anti h ht θ) _)

lemma delay_mono (h₀ : 0 ≤ ρ) (h : ρ ≤ u) (hu : u < 1 / peak θ) :
    delay θ ρ ≤ delay θ u := by
  refine intervalIntegral.integral_mono_on zero_le_one (drag_int (h.trans_lt hu))
    (drag_int hu) fun t ht => ?_
  have hp := speed_pos hu ht
  have ha := speed_anti h ht θ
  refine div_le_div₀ (mul_nonneg (h₀.trans h) (factor_nonneg θ ht))
    (mul_le_mul_of_nonneg_right h (factor_nonneg θ ht)) (by positivity) ?_
  exact mul_le_mul ha (by linarith) (by positivity) (hp.le.trans ha)

lemma delay_zero (θ : Voltage) : delay θ 0 = 0 := by simp [delay]

lemma delay_nonneg (h : ρ < 1 / peak θ) (h₀ : 0 ≤ ρ) : 0 ≤ delay θ ρ := by
  rw [← delay_zero θ]
  exact delay_mono le_rfl h₀ h

lemma length_pos (h : ρ < 1 / peak θ) : 0 < length θ ρ := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (dist_int h) (fun t ht => ?_) zero_lt_one
  have hk := Ioo_subset_Icc_self ht
  exact div_pos ((pow_pos (sub_pos.mpr ht.2) _).trans_le (factor_bounds θ hk).1)
    (pow_pos (speed_pos h hk) _)

namespace Sub

variable (h : Sub θ a y)
include h

lemma c_le : c θ a y ≤ a :=
  mul_le_of_le_one_right h.ha.le (sub_le_self _ (delay_nonneg h.ratio_lt h.ratio_nonneg))

lemma L_pos : 0 < Lker θ a y := div_pos (length_pos h.ratio_lt) h.ha

lemma smooth_c : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => c θ p.1 p.2) (a,y) :=
  contDiffAt_fst.mul (contDiffAt_const.sub ((smooth_delay h.ratio_lt).comp (a,y)
    (contDiffAt_snd.div (contDiffAt_fst.pow 2) (pow_ne_zero _ h.ha.ne'))))

lemma smooth_L : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Lker θ p.1 p.2) (a,y) :=
  ((smooth_length h.ratio_lt).comp (a,y)
    (contDiffAt_snd.div (contDiffAt_fst.pow 2) (pow_ne_zero _ h.ha.ne'))).div contDiffAt_fst h.ha.ne'

end Sub

lemma drag_diff (h : ρ < 1 / peak θ) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => drag θ t z) (dist θ ρ z / 2) ρ := by
  have hp := speed_pos h hz
  have hq : 0 < 1 - ρ * barrier θ z := Real.sqrt_pos.mp hp
  have hs : HasDerivAt (fun t => speed θ t z)
      (- barrier θ z / (2*speed θ ρ z)) ρ := by
    simpa only [one_mul,speed] using
      (((hasDerivAt_id' ρ).mul_const (barrier θ z)).const_sub 1).sqrt hq.ne'
  refine (((hasDerivAt_id' ρ).mul_const (factor θ z)).div
    (hs.mul (hs.const_add 1)) (mul_ne_zero hp.ne' (add_pos one_pos hp).ne')).congr_deriv ?_
  unfold dist
  have ha := speed_sq h hz
  simp only [Pi.mul_apply]
  field_simp
  linear_combination factor θ z * (1 + 2 * speed θ ρ z) * ha


lemma delay_diff (h : ρ < 1 / peak θ) :
    HasDerivAt (delay θ) (length θ ρ / 2) ρ := by
  unfold length
  rw [← intervalIntegral.integral_div]
  apply integral_partial (F := drag θ)
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact smooth_drag h ht
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact drag_diff h ht

lemma Sub.diff_c (h : Sub θ a y) :
    HasDerivAt (c θ a) (-(Lker θ a y / 2)) y := by
  refine (((delay_diff h.ratio_lt).comp y ((hasDerivAt_id' y).div_const (a^2))).const_sub 1
    |>.const_mul a).congr_deriv ?_
  unfold Lker
  field_simp [h.ha.ne']

end RN


end

end NullPenrose.ShearedFit
