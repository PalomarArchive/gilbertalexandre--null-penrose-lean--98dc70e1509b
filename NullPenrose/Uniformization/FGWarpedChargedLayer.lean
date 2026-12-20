module

public import NullPenrose.Uniformization.FGWarpedSharpness
public import NullPenrose.Uniformization.FGMaxwellObservations

/-!
# Radial charged mass profiles

The electrostatic tail carries charge Q and mass M. A compact layer outside
the initial sphere accounts for any additional mass above the charged radial
value. A monotone smooth extension below the sphere keeps the exterior
formula unchanged on a neighborhood of every point of the sheet.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace Warped

open EM BoundaryMaxwell ChargedPenrose
namespace Charged

def radiusFloor (a r : ℝ) :=
  a/2 + (r-a/2) * Real.smoothTransition ((4*r-2*a)/a)

variable {a L m Q : ℝ}

lemma radiusFloor_regular (a : ℝ) : ContDiff ℝ ∞ (radiusFloor a) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)))

variable (ha : 0 < a)
include ha

lemma radiusFloor_small {r : ℝ} (hr : r ≤ a/2) : radiusFloor a r = a/2 := by
  rw [radiusFloor,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith : 4*r-2*a ≤ 0) ha.le),mul_zero,add_zero]

lemma radiusFloor_large {r : ℝ} (hr : 3*a/4 ≤ r) : radiusFloor a r = r := by
  rw [radiusFloor,Real.smoothTransition.one_of_one_le
    ((one_le_div ha).mpr (by linarith : a ≤ 4*r-2*a))]
  ring

lemma radiusFloor_le (r : ℝ) : a/2 ≤ radiusFloor a r := by
  by_cases h : r ≤ a/2
  · exact (radiusFloor_small ha h).symm.le
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
    (Real.smoothTransition.nonneg _))

lemma radiusFloor_pos (r : ℝ) : 0 < radiusFloor a r :=
  lt_of_lt_of_le (by positivity) (radiusFloor_le ha r)

lemma radiusFloor_mono : Monotone (radiusFloor a) := by
  intro r t h
  by_cases hr : r ≤ a/2
  · rw [radiusFloor_small ha hr]
    exact radiusFloor_le ha _
  unfold radiusFloor
  exact add_le_add le_rfl (mul_le_mul (sub_le_sub_right h _)
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_left h (by norm_num)) _) ha.le))
    (Real.smoothTransition.nonneg _) (sub_nonneg.mpr ((le_of_not_ge hr).trans h)))

def reference (ν a Q : ℝ) := mν ν a + Q^2/(2*a)

def profile (a L m Q r : ℝ) :=
  reference (1/L^2) a Q + (m - reference (1/L^2) a Q) * Real.smoothTransition (r-a) -
    Q^2 / (2*radiusFloor a r)

/-- Arbitrary exterior mass above the charged radial value. -/
def layer (hL : 0 < L) (hm : reference (1/L^2) a Q ≤ m) : Mass where
  a := a
  L := L
  M := m
  Q := Q
  m := profile a L m Q
  horizon := ha
  length := hL
  regular := (contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))).sub
      (contDiff_const.div (contDiff_const.mul (radiusFloor_regular a))
        (fun r => (mul_pos (by norm_num) (radiusFloor_pos ha r)).ne'))
  growth r t h := sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (sub_le_sub_right h _)) (sub_nonneg.mpr hm)))
    (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) (radiusFloor_pos ha r))
      (mul_le_mul_of_nonneg_left (radiusFloor_mono ha h) (by norm_num)))
  initial := by
    rw [profile,radiusFloor_large ha (by linarith : 3*a/4 ≤ a),reference]
    simp
  exterior := by
    filter_upwards [eventually_ge_atTop (a+1)] with r hr
    rw [profile,radiusFloor_large ha (by linarith : 3*a/4 ≤ r),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ r-a)]
    ring

lemma profile_deriv (s : ℝ) (hs : 0 ≤ s) :
    deriv (profile a L m Q) (a+s) =
      (m-reference (1/L^2) a Q)*deriv Real.smoothTransition s + Q^2/(2*(a+s)^2) := by
  have hn := add_pos_of_pos_of_nonneg ha hs
  have he := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp)
  have hd := (he ((a+s)-a)).hasDerivAt.comp (a+s) ((hasDerivAt_id' (a+s)).sub_const a)
  have ht := (hd.const_mul (m-reference (1/L^2) a Q)).const_add
    (reference (1/L^2) a Q)
  have hf := (hasDerivAt_const (a+s) (Q^2)).div
    ((hasDerivAt_id' (a+s)).const_mul 2) (mul_pos (by norm_num) hn).ne'
  apply HasDerivAt.deriv
  refine ((ht.sub hf).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds (by linarith : 3*a/4 < a+s)] with r hr
    simp only [profile,radiusFloor_large ha hr.le,Function.comp_apply]
    rfl
  · rw [add_sub_cancel_left]
    field_simp
    ring

lemma slope (hm : reference (1/L^2) a Q ≤ m) (s : ℝ) (hs : 0 ≤ s) :
    Q^2/(2*(a+s)^2) ≤ deriv (profile a L m Q) (a+s) := by
  rw [profile_deriv ha s hs]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hm)
    Real.smoothTransition.monotone.deriv_nonneg)

end Charged
end Warped
end GaussianEnd

end NullPenrose.Uniformization.FG
end
