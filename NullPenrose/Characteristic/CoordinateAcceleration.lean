module

public import NullPenrose.Characteristic.CoordinateEinstein

/-!
# Accelerations of coordinate lines

The angular background produces a correction when both differentiation
directions have angular components. In particular the pure radial and
pure transverse accelerations are ordinary second derivatives.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

open Gaussian.Normal

namespace Change

variable (P : Change)

def H := fderiv ℝ P.D

lemma H_C2 : ContDiff ℝ 2 P.H := P.D_C3.fderiv_right (by norm_num)

lemma line (y a : Event) :
    HasDerivAt (fun t => P.f (affineLine y a t)) (P.D y a) 0 :=
  derivative (P.smooth.of_le (by norm_num)) _ _

lemma line_derivative (y a b : Event) :
    HasDerivAt (fun t => P.D (affineLine y a t) b) (P.H y a b) 0 := by
  have hd := (derivative (P.D_C3.of_le (by norm_num)) y a).clm_apply
    (hasDerivAt_const (0:ℝ) b)
  exact hd.congr_deriv (by simp [H])

namespace At

variable {P} {y : Event} (h : P.At y)

lemma hessian {a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) :
    h.chart.H 0 a b = P.H y a b - inner a b • P.D y (N y) := by
  have hd := derivative ((local_C3 y).of_le (by norm_num)) 0 a
  rw [local_center ha] at hd
  have hp := (P.D_C3.differentiable (by norm_num) y).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd (by rw [affine_zero,local_zero])
  have hJ := J_deriv y 0 a b
  have hh := h.chart.move 0 a b
  apply hh.unique
  refine ((hp.clm_apply hJ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · rw [h.diff, local_diff, project_eq hb]
    have he : projectAt y (affineLine 0 a t) = affineLine 0 a t := by
      simp [affineLine,project_eq ha]
    rw [he]
    rfl
  · simp only [Function.comp_apply,affine_zero,local_zero,J_zero,second_zero,map_smul,
      neg_smul,map_neg,← sub_eq_add_neg]
    rfl

lemma hessian_ell :
    h.chart.H 0 ell ell = P.H y ell ell := by
  rw [h.hessian (ell_tan _) (ell_tan _)]
  simp [inner,ell]

lemma hessian_other :
    h.chart.H 0 other other = P.H y other other := by
  rw [h.hessian (other_tan _) (other_tan _)]
  simp [inner,other]

include h in
lemma ell_symbol (M : Raw) {a : Event} (ha : Tan y.2.2 a) :
    (P.pullback M).K y ell ell a =
      M.K (P.f y) (P.D y ell) (P.D y ell) (P.D y a) +
        M.g (P.f y) (P.H y ell ell) (P.D y a) := by
  rw [h.koszul M (ell_tan _) (ell_tan _) ha,h.hessian_ell]

include h in
lemma other_symbol (M : Raw) {a : Event} (ha : Tan y.2.2 a) :
    (P.pullback M).K y other other a =
      M.K (P.f y) (P.D y other) (P.D y other) (P.D y a) +
        M.g (P.f y) (P.H y other other) (P.D y a) := by
  rw [h.koszul M (other_tan _) (other_tan _) ha,h.hessian_other]

end At

end Change

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
