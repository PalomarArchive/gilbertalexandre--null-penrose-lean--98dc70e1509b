module

public import NullPenrose.Restart.PulseReturn

/-!
# Smooth fields solving the affine optical equation with a returning pulse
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

namespace Amplitude

variable (C : Amplitude)

def r (p : Params) (y : ℝ) : ℝ := C.extended p (C.choice p) y

def speed (p : Params) (y : ℝ) : ℝ :=
  C.delay p.1 + C.weight p.2 * (C.choice p * early.tail y + (1-C.choice p) * late.tail y)

def power (p : Params) (y : ℝ) : ℝ :=
  C.choice p * (early.f y)^2 + (1-C.choice p) * (late.f y)^2

def wave (p : Params) (y : ℝ) : ℝ :=
  Real.sqrt (C.choice p) * C.integrand early p (C.choice p) y -
    Real.sqrt (1-C.choice p) * C.integrand late p (C.choice p) y

theorem r_smooth : ContDiff ℝ ∞ C.r.uncurry := by
  have h := C.extended_smooth.comp (show ContDiff ℝ ∞ (fun z : Params × ℝ =>
    ((z.1,C.choice z.1),z.2)) from (contDiff_fst.prodMk
      (C.choice_smooth.comp contDiff_fst)).prodMk contDiff_snd)
  simpa only [Function.comp_def,uncurry,r] using! h

theorem speed_smooth : ContDiff ℝ ∞ C.speed.uncurry := by
  have hs := C.choice_smooth.comp (contDiff_fst (F := ℝ))
  exact (C.delay_smooth.comp contDiff_fst.fst).add
    ((C.weight_smooth.comp contDiff_fst.snd).mul
      ((hs.mul (early.smooth_tail.comp contDiff_snd)).add
        ((contDiff_const.sub hs).mul (late.smooth_tail.comp contDiff_snd))))

theorem r_pos (p : Params) (y : ℝ) : 0 < C.r p y := C.extended_pos _ _ _

theorem wave_smooth : ContDiff ℝ ∞ C.wave.uncurry := by
  have hs : ContDiff ℝ ∞ (fun z : Params × ℝ => C.choice z.1) :=
    C.choice_smooth.comp contDiff_fst
  have hr := C.r_smooth.sqrt (fun z => (C.r_pos z.1 z.2).ne')
  exact ((hs.sqrt (fun z => (C.choice_mem _).1.ne')).mul
      (hr.mul (early.smooth.comp contDiff_snd))).sub
    (((contDiff_const.sub hs).sqrt (fun z => (sub_pos.mpr (C.choice_mem _).2).ne')).mul
      (hr.mul (late.smooth.comp contDiff_snd)))

theorem wave_sq (p : Params) (y : ℝ) :
    (C.wave p y)^2 = C.r p y * C.power p y := by
  have hw := C.choice_mem p
  unfold wave integrand power r
  rw [sub_sq,mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hw.1.le,
    Real.sq_sqrt (sub_nonneg.mpr hw.2.le),Real.sq_sqrt (C.extended_pos _ _ _).le]
  linear_combination -2 * Real.sqrt (C.choice p) * Real.sqrt (1-C.choice p) *
    (Real.sqrt (C.extended p (C.choice p) y))^2 * disjoint y

theorem wave_zero (p : Params) (y : ℝ) (h : y ∉ Ioo (4/3:ℝ) (5/3)) :
    C.wave p y = 0 := by
  simp [wave,integrand,early.window y h,late.window y h]

theorem wave_integral (p : Params) :
    (∫ y in (0:ℝ)..2, C.wave p y) = 0 := by
  unfold wave
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · exact C.choice_root p
  all_goals exact (continuous_const.mul (C.integrand_cont _ _ _)).intervalIntegrable _ _


variable {p : Params} {y : ℝ}

theorem r_eventually (hp : 0 ≤ p.1) (hy : 0 ≤ y) :
    C.r p =ᶠ[𝓝 y] C.radius p (C.choice p) := by
  have hl := C.lower hp (Ioo_subset_Icc_self (C.choice_mem p)) hy
  have hc : Continuous (C.radius p (C.choice p)) := by
    have h := C.radius_smooth.continuous.comp (show Continuous
      (fun t : ℝ => ((p,C.choice p),t)) from continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def] using h
  have h : (C.b-C.d)/2 < C.radius p (C.choice p) y := by linarith [C.hdb]
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with t ht
  exact C.extended_eq (le_of_lt ht)

theorem r_eq (hp : 0 ≤ p.1) (hy : 0 ≤ y) :
    C.r p y = C.b + p.1 * y - C.weight p.2 * mixture (C.choice p) y := by
  rw [(C.r_eventually hp hy).eq_of_nhds,radius,C.delay_eq hp]

theorem r_initial (hp : 0 ≤ p.1) : C.r p 0 = C.b - C.weight p.2 := by
  rw [C.r_eq hp le_rfl, mixture, early.profile_zero, late.profile_zero]
  ring

theorem r_tail (hp : 0 ≤ p.1) (hy : 2 ≤ y) :
    C.r p y = C.b + p.1 * y ∧ C.speed p y = p.1 := by
  simp [C.r_eq hp (zero_le_two.trans hy), mixture, speed, C.delay_eq hp,
    (early.after hy).1,(early.after hy).2,(late.after hy).1,(late.after hy).2]

theorem r_derivative (hp : 0 ≤ p.1) (hy : 0 ≤ y) :
    HasDerivAt (C.r p) (C.speed p y) y := by
  have h := ((hasDerivAt_id' y).const_mul (C.delay p.1)).const_add C.b
  have hg := (((early.profile_derivative y).const_mul (C.choice p)).add
    ((late.profile_derivative y).const_mul (1-C.choice p))).const_mul (C.weight p.2)
  apply HasDerivAt.congr_of_eventuallyEq _ (C.r_eventually hp hy)
  convert h.sub hg using 1
  · rfl
  unfold speed
  ring

theorem speed_derivative (p : Params) (y : ℝ) :
    HasDerivAt (C.speed p) (-(C.weight p.2 * C.power p y)) y := by
  have h := ((((early.tail_derivative y).const_mul (C.choice p)).add
    ((late.tail_derivative y).const_mul (1-C.choice p))).const_mul (C.weight p.2)).const_add
      (C.delay p.1)
  convert h using 1
  · rfl
  unfold power
  ring

theorem weight_nonneg {u : V3} (hu : u ∈ S2) : 0 ≤ C.weight (u 2) := by
  rw [← C.norm_identity hu, dotProduct]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem speed_lower {u : V3} (hu : u ∈ S2) {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) :
    δ ≤ C.speed (δ,u 2) y := by
  have hw := C.choice_mem (δ,u 2)
  rw [speed,C.delay_eq hδ]
  exact le_add_of_nonneg_right (mul_nonneg (C.weight_nonneg hu) (add_nonneg
    (mul_nonneg hw.1.le (early.tail_nonneg y))
    (mul_nonneg (sub_nonneg.mpr hw.2.le) (late.tail_nonneg y))))

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
