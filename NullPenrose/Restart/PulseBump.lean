module

public import NullPenrose.ShearedComplete.RNModels
public import NullPenrose.Characteristic.ZonalCaps
public import NullPenrose.ChargedPenrose
public import NullPenrose.ShearedComplete.ScreenMetric

/-!
# Normalized smooth lobes and their focusing profiles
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

structure Lobe where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  nonneg : ∀ t, 0 ≤ f t
  active : ∃ t ∈ Ioo (0:ℝ) 2, 0 < f t
  window : ∀ t, t ∉ Ioo (4/3:ℝ) (5/3) → f t = 0
  moment : (∫ t in (0:ℝ)..2, t * f t ^ 2) = 1

def bump (a b : ℝ) (t : ℝ) :=
  Real.smoothTransition ((t-a)/((b-a)/2)) * Real.smoothTransition ((b-t)/((b-a)/2))

theorem bump_smooth (a b : ℝ) : ContDiff ℝ ∞ (bump a b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem bump_zero {a b : ℝ} (h : a < b) {t : ℝ} (ht : t ∉ Ioo a b) : bump a b t = 0 := by
  have hp := half_pos (sub_pos.mpr h)
  rw [bump]
  by_cases hs : a < t
  · have hh : b ≤ t := le_of_not_gt fun he => ht ⟨hs,he⟩
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hh) hp.le),mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_gt hs)) hp.le),zero_mul]

theorem bump_one {a b : ℝ} (h : a < b) : bump a b ((a+b)/2) = 1 := by
  have hp := half_pos (sub_pos.mpr h)
  unfold bump
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hp).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hp).mpr (by linarith)),one_mul]

def firstMoment (a b : ℝ) := ∫ t in (0:ℝ)..2, t * (bump a b t)^2

theorem moment_pos {a b : ℝ} (ha : 4/3 ≤ a) (h : a < b) (hb : b ≤ 5/3) :
    0 < firstMoment a b := by
  have hc := (bump_smooth a b).continuous
  apply intervalIntegral.integral_pos zero_lt_two
    (continuous_id.mul (hc.pow 2)).continuousOn
  · exact fun t ht => mul_nonneg ht.1.le (sq_nonneg _)
  · refine ⟨(a+b)/2,⟨by linarith,by linarith⟩,?_⟩
    simp only [Pi.mul_apply,Pi.pow_apply,id_eq,bump_one h,one_pow,mul_one]
    linarith


def normalized {a b : ℝ} (ha : 4/3 ≤ a) (h : a < b) (hb : b ≤ 5/3) : Lobe where
  f t := bump a b t / Real.sqrt (firstMoment a b)
  smooth := (bump_smooth a b).div_const _
  nonneg _ := div_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)) (Real.sqrt_nonneg _)
  active := by
    refine ⟨(a+b)/2,⟨by linarith,by linarith⟩,?_⟩
    rw [bump_one h]
    exact div_pos one_pos (Real.sqrt_pos.mpr (moment_pos ha h hb))
  window t ht := by
    rw [bump_zero h (fun hh => ht ⟨ha.trans_lt hh.1,hh.2.trans_le hb⟩),zero_div]
  moment := by
    have hp := moment_pos ha h hb
    simp_rw [div_pow,Real.sq_sqrt hp.le,← mul_div_assoc]
    rw [intervalIntegral.integral_div]
    exact div_self hp.ne'

def early := normalized (a:=4/3) (b:=3/2) le_rfl (by norm_num) (by norm_num)
def late := normalized (a:=3/2) (b:=5/3) (by norm_num) (by norm_num) le_rfl

theorem disjoint (t : ℝ) : early.f t * late.f t = 0 := by
  rcases le_total t (3/2) with h | h
  · simp [late,normalized,bump_zero (a:=3/2) (b:=5/3) (by norm_num)
      (show t ∉ Ioo (3/2:ℝ) (5/3) from fun hh => h.not_gt hh.1)]
  · simp [early,normalized,bump_zero (a:=4/3) (b:=3/2) (by norm_num)
      (show t ∉ Ioo (4/3:ℝ) (3/2) from fun hh => h.not_gt hh.2)]


namespace Lobe

variable (B : Lobe)

def tail (y : ℝ) := ∫ t in y..(2:ℝ), B.f t ^ 2

def part (y : ℝ) := ∫ t in y..(2:ℝ), t * B.f t ^ 2

def profile (y : ℝ) := B.part y - y * B.tail y

theorem tail_derivative (y : ℝ) : HasDerivAt B.tail (-B.f y ^ 2) y := by
  have hc : Continuous (fun t => B.f t ^ 2) := B.smooth.continuous.pow 2
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem part_derivative (y : ℝ) : HasDerivAt B.part (-(y * B.f y ^ 2)) y := by
  have hc : Continuous (fun t => t * B.f t ^ 2) :=
    continuous_id.mul (B.smooth.continuous.pow 2)
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem profile_derivative (y : ℝ) : HasDerivAt B.profile (-B.tail y) y := by
  apply ((B.part_derivative y).fun_sub
    ((hasDerivAt_id' y).fun_mul (B.tail_derivative y))).congr_deriv
  ring

theorem smooth_tail : ContDiff ℝ ∞ B.tail := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (B.tail_derivative t).differentiableAt,?_⟩
  rw [show deriv B.tail = fun t => - B.f t ^ 2 from funext fun t => (B.tail_derivative t).deriv]
  exact (B.smooth.pow 2).neg

theorem smooth_profile : ContDiff ℝ ∞ B.profile := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (B.profile_derivative t).differentiableAt,?_⟩
  rw [show deriv B.profile = fun t => - B.tail t from funext fun t => (B.profile_derivative t).deriv]
  exact B.smooth_tail.neg

theorem profile_zero : B.profile 0 = 1 := by rw [profile,part,B.moment,zero_mul,sub_zero]

theorem after {y : ℝ} (hy : 2 ≤ y) : B.profile y = 0 ∧ B.tail y = 0 := by
  have hz : ∀ t ∈ uIcc (2:ℝ) y, B.f t = 0 := by
    rw [uIcc_of_le hy]
    exact fun t ht => B.window t (fun h => by linarith [h.2,ht.1])
  have h : B.tail y = 0 := by
    rw [tail,intervalIntegral.integral_symm]
    convert congrArg Neg.neg (intervalIntegral.integral_congr (a:=2) (b:=y)
      (f := fun t => B.f t ^ 2) (g := fun _ => 0)
      (fun t ht => by simp [hz t ht])) using 1
    simp
  refine ⟨?_,h⟩
  rw [profile,h,mul_zero,sub_zero,part,intervalIntegral.integral_symm]
  convert congrArg Neg.neg (intervalIntegral.integral_congr (a:=2) (b:=y)
      (f := fun t => t * B.f t ^ 2) (g := fun _ => 0)
      (fun t ht => by simp [hz t ht])) using 1
  simp


theorem profile_integral (y : ℝ) :
    B.profile y = ∫ t in y..(2:ℝ), (t-y) * B.f t ^ 2 := by
  have hc : Continuous (fun t => t * B.f t ^ 2) :=
    continuous_id.mul (B.smooth.continuous.pow 2)
  have hd : Continuous (fun t => y * B.f t ^ 2) :=
    continuous_const.mul (B.smooth.continuous.pow 2)
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  rfl

theorem tail_nonneg (y : ℝ) : 0 ≤ B.tail y := by
  rcases le_total y 2 with h | h
  · exact intervalIntegral.integral_nonneg h fun _ _ => sq_nonneg _
  · exact (B.after h).2.ge

theorem nonneg_profile (y : ℝ) : 0 ≤ B.profile y := by
  rcases le_total y 2 with h | h
  · rw [B.profile_integral]
    exact intervalIntegral.integral_nonneg h fun _ ht =>
      mul_nonneg (sub_nonneg.mpr ht.1) (sq_nonneg _)
  · exact (B.after h).1.ge

theorem profile_le {y : ℝ} (hy : 0 ≤ y) : B.profile y ≤ 1 := by
  have hm : Antitone B.profile :=
    antitone_of_deriv_nonpos (fun t => (B.profile_derivative t).differentiableAt)
      fun t => by rw [(B.profile_derivative t).deriv]; exact neg_nonpos.mpr (B.tail_nonneg t)
  exact (hm hy).trans_eq B.profile_zero

theorem small_profile {y : ℝ} (hy : 4/3 ≤ y) : B.profile y ≤ 1/4 := by
  rcases le_total y 2 with h | h
  · have hc : Continuous (fun t => t * B.f t ^ 2) :=
      continuous_id.mul (B.smooth.continuous.pow 2)
    have hd : Continuous (fun t => (t-y) * B.f t ^ 2) :=
      (continuous_id.sub continuous_const).mul (B.smooth.continuous.pow 2)
    have hz : 0 ≤ y := by linarith
    have hm : B.part y ≤ 1 := by
      rw [← B.moment]
      exact intervalIntegral.integral_mono_interval hz h le_rfl
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht =>
          mul_nonneg (le_of_lt ht.1) (sq_nonneg _)) (hc.intervalIntegrable _ _)
    rw [B.profile_integral]
    calc
      _ ≤ ∫ t in y..(2:ℝ), (1/4:ℝ) * (t * B.f t ^ 2) := by
        apply intervalIntegral.integral_mono_on h (hd.intervalIntegrable _ _)
          ((continuous_const.mul hc).intervalIntegrable _ _)
        intro t _
        by_cases hh : t ∈ Ioo (4/3:ℝ) (5/3)
        · rw [Pi.mul_apply,← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith [hh.2]) (sq_nonneg _)
        · simp [B.window t hh]
      _ ≤ 1/4 := by
        rw [intervalIntegral.integral_const_mul]
        unfold part at hm
        linarith only [hm]

  · rw [(B.after h).1]
    norm_num

end Lobe

end Pulse

end RN


end

end NullPenrose.ShearedFit
