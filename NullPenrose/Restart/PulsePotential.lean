module

public import NullPenrose.Restart.PulseSmooth

/-!
# Moving primitives and the compactly supported electromagnetic potential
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

section Integration

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem primitive_smooth {f : E → ℝ → F} (hf : ContDiff ℝ ∞ f.uncurry) (a : ℝ) :
    ContDiff ℝ ∞ (fun z : E × ℝ => ∫ y in a..z.2, f z.1 y) := by
  let g : (E × ℝ) → ℝ → F := fun z t => f z.1 (a + (z.2-a)*t)
  have hg : ContDiff ℝ ∞ g.uncurry := by
    have h := hf.comp (show ContDiff ℝ ∞ (fun z : (E × ℝ) × ℝ =>
      (z.1.1,a+(z.1.2-a)*z.2)) by fun_prop)
    simpa only [Function.comp_def,uncurry,g] using! h
  have hI : ContDiff ℝ ∞ (fun z => ∫ t in (0:ℝ)..1, g z t) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact contDiffOn_univ.mp (ContDiffOn.parametric_integral (n := ⊤)
      (μ := MeasureTheory.volume) (f := g) isOpen_univ isCompact_Icc Ioc_subset_Icc_self
        hg.contDiffOn measure_Ioc_lt_top.ne)
  have h := (contDiff_snd.sub (contDiff_const (c := a))).smul hI
  convert h using 1
  funext z
  change _ = (z.2-a) • ∫ t in (0:ℝ)..1, (fun y => f z.1 (a+y)) ((z.2-a)*t)
  rw [intervalIntegral.smul_integral_comp_mul_left (fun y => f z.1 (a+y)),mul_zero,mul_one,
    intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel]

theorem primitive_diff {f : E → ℝ → F} (hf : ContDiff ℝ ∞ f.uncurry) (a : ℝ) (p : E)
    (y : ℝ) : HasDerivAt (fun u => ∫ t in a..u, f p t) (f p y) y := by
  have hc : Continuous (f p) := by
    have h := hf.continuous.comp (show Continuous (fun t : ℝ => (p,t)) from
      continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def,uncurry] using! h
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

end Integration


namespace Amplitude

variable (C : Amplitude)

def potential (p : Params) (y : ℝ) := ∫ t in (0:ℝ)..y, C.wave p t

theorem potential_smooth : ContDiff ℝ ∞ C.potential.uncurry :=
  primitive_smooth C.wave_smooth 0

theorem potential_diff (p : Params) (y : ℝ) :
    HasDerivAt (C.potential p) (C.wave p y) y :=
  primitive_diff C.wave_smooth 0 p y

theorem potential_zero (p : Params) {y : ℝ} (hy : y ≤ 4/3) :
    C.potential p y = 0 := by
  rw [potential]
  calc
    _ = ∫ _ in (0:ℝ)..y, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply C.wave_zero
      exact fun h => (lt_irrefl t) (lt_of_le_of_lt
        (ht.2.trans (sup_le (by norm_num) hy)) h.1)
    _ = 0 := by simp

theorem potential_after (p : Params) {y : ℝ} (hy : 5/3 ≤ y) :
    C.potential p y = 0 := by
  have hc : Continuous (C.wave p) := by
    have h := C.wave_smooth.continuous.comp (show Continuous
      (fun t : ℝ => (p,t)) from continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def,uncurry] using! h
  rw [potential,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 2) (hc.intervalIntegrable 2 y),C.wave_integral,zero_add]
  calc
    _ = ∫ _ in (2:ℝ)..y, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply C.wave_zero
      exact fun h => (lt_irrefl t) (lt_of_lt_of_le h.2
        ((le_inf (by norm_num) hy).trans ht.1))
    _ = 0 := by simp

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
