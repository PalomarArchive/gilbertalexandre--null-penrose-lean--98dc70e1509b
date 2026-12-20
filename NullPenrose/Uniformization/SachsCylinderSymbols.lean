module

public import NullPenrose.Uniformization.SachsCylinderDerivative

/-!
# Tangential derivatives of the moving connection symbols
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Jet

variable (M : Gaussian.Raw) (A : Direction) (z : Base) {Y U V W : Vector}

lemma metric_cont (hY : ContDiff ℝ 1 Y) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) :
    ContDiff ℝ 1 (fun p => M.g (Y p) (U p) (V p)) :=
  (((M.smooth.of_le (by norm_num)).comp hY).clm_apply hU).clm_apply hV

lemma derivative_cont (hY : ContDiff ℝ 1 Y) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hW : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (fun p => M.d (Y p) (U p) (V p) (W p)) :=
  (((M.smooth_d.comp hY).clm_apply hU).clm_apply hV).clm_apply hW

lemma metric_rate (hY : ContDiff ℝ 1 Y) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) :
    d A (fun p => M.g (Y p) (U p) (V p)) z =
      M.d (Y z) (d A Y z) (U z) (V z) +
      M.g (Y z) (d A U z) (V z) + M.g (Y z) (U z) (d A V z) := by
  have ht := (M.smooth.differentiable (by norm_num) (Y z)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (diff A z (hY.differentiable one_ne_zero z)) (by rw [Function.comp_apply,line_zero])
  have hg := (ht.clm_apply (diff A z (hU.differentiable one_ne_zero z))).clm_apply
    (diff A z (hV.differentiable one_ne_zero z))
  exact (diff A z ((metric_cont M hY hU hV).differentiable one_ne_zero z)).unique
    (hg.congr_deriv (by simp [line_zero,Gaussian.Raw.d]))

lemma derivative_rate (hY : ContDiff ℝ 1 Y) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hW : ContDiff ℝ 1 W) :
    d A (fun p => M.d (Y p) (U p) (V p) (W p)) z =
      M.dd (Y z) (d A Y z) (U z) (V z) (W z) +
      M.d (Y z) (d A U z) (V z) (W z) +
      M.d (Y z) (U z) (d A V z) (W z) +
      M.d (Y z) (U z) (V z) (d A W z) := by
  have ht := (M.smooth_d.differentiable one_ne_zero (Y z)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (diff A z (hY.differentiable one_ne_zero z)) (by rw [Function.comp_apply,line_zero])
  have hg := ((ht.clm_apply (diff A z (hU.differentiable one_ne_zero z))).clm_apply
    (diff A z (hV.differentiable one_ne_zero z))).clm_apply
    (diff A z (hW.differentiable one_ne_zero z))
  exact (diff A z ((derivative_cont M hY hU hV hW).differentiable one_ne_zero z)).unique
    (hg.congr_deriv (by simp [line_zero,Gaussian.Raw.dd,Gaussian.Raw.d]))

lemma K_cont (hY : ContDiff ℝ 1 Y) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hW : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (fun p => M.K (Y p) (U p) (V p) (W p)) :=
  (((derivative_cont M hY hU hV hW).add
    (derivative_cont M hY hV hU hW)).sub (derivative_cont M hY hW hU hV)).div_const _

lemma K_rate (hY : ContDiff ℝ 1 Y) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hW : ContDiff ℝ 1 W) :
    d A (fun p => M.K (Y p) (U p) (V p) (W p)) z =
      partialK M (Y z) (d A Y z) (U z) (V z) (W z) +
      M.K (Y z) (d A U z) (V z) (W z) +
      M.K (Y z) (U z) (d A V z) (W z) +
      M.K (Y z) (U z) (V z) (d A W z) := by
  have h {a b c : Vector} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
      (hc : ContDiff ℝ 1 c) :=
    diff A z ((derivative_cont M hY ha hb hc).differentiable one_ne_zero z)
  have ht := (((h hU hV hW).add (h hV hU hW)).sub (h hW hU hV)).div_const (2:ℝ)
  refine (diff A z ((K_cont M hY hU hV hW).differentiable one_ne_zero z)).unique
    (ht.congr_deriv ?_)
  rw [derivative_rate M A z hY hU hV hW,derivative_rate M A z hY hV hU hW,
    derivative_rate M A z hY hW hU hV]
  unfold Gaussian.Raw.K partialK
  ring

end Cylinder.Jet

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
