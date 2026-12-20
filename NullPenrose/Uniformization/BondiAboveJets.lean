module

public import NullPenrose.Uniformization.BondiAbove

/-!
# Agreement of differentiated data up to the lower graph

Interior agreement of two smooth coefficients on the graph domain
determines their radial and tangential derivatives at the initial
cut. Continuity from the right removes any dependence on the
extension across that cut.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity.Coeff

open GeometricPullback

variable {C : Cut} {r : ℝ} {x : Sph} {A B : Coeff}

/-- Agreement in the interior of a generator-dependent domain. -/
def Agrees (A B : Coeff) (C : Cut) : Prop :=
  ∀ (t : ℝ) (y : Sph), C.radius (pt y) < t → A.atPoint t y = B.atPoint t y

lemma tangent_eq (A : Coeff) (i : Idx) (r : ℝ) (v : V3) :
    Sobolev.tangentD i (A.atRadius r) v = fderiv ℝ A.val (r,v) (0,project v (basis i)) := by
  let L := (0 : V3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V3)
  have hd : HasFDerivAt (fun y : V3 => (r,y)) L v :=
    (hasFDerivAt_const r _).prodMk (hasFDerivAt_id _)
  change fderiv ℝ (A.val ∘ fun y => (r,y)) v _ = _
  rw [fderiv_comp _ (A.smooth.differentiable (by simp) _) hd.differentiableAt,hd.fderiv]
  rfl

lemma tangent_cont (A : Coeff) (i : Idx) (v : V3) :
    Continuous (fun t => Sobolev.tangentD i (A.atRadius t) v) := by
  simp_rw [tangent_eq]
  exact ((A.smooth.continuous_fderiv (by simp)).comp
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const

namespace Agrees

variable (h : A.Agrees B C)
include h

lemma value (hr : C.radius (pt x) ≤ r) : A.atPoint r x = B.atPoint r x := by
  have H (D : Coeff) : Continuous (fun t => D.atPoint t x) :=
    D.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((H A).continuousAt.continuousWithinAt (s := Ioi r))
    ((H B).continuousAt.continuousWithinAt (s := Ioi r))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t x (hr.trans_lt ht)

lemma radial : A.dot.Agrees B.dot C := by
  intro t y ht
  apply (A.point_deriv t y).unique
  refine (B.point_deriv t y).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact h s y hs

lemma interior (ht : C.radius (pt x) < r) (i : Idx) :
    Sobolev.tangentD i (A.atRadius r) (pt x) = Sobolev.tangentD i (B.atRadius r) (pt x) := by
  have he : (A.atPoint r ∘ CK.pole) =ᶠ[𝓝 (pt x)] (B.atPoint r ∘ CK.pole) := by
    have hc := C.smooth.continuous.continuousAt.comp
      (AngularFrame.radial_smooth_at x).continuousAt
    have hv : C.radius (CK.radial (pt x)) < r := by simpa using ht
    filter_upwards [hc.preimage_mem_nhds (gt_mem_nhds hv)] with y hy
    exact h r (CK.pole y) hy
  have H (D : Coeff) :
      Sobolev.tangentD i (D.atRadius r) (pt x) = AngularFrame.D i (D.atPoint r) x :=
    (AngularFrame.D_trace i x ((D.regular r).differentiable (by simp) _)).symm
  rw [H,H,AngularFrame.D,AngularFrame.D,he.fderiv_eq]

lemma tangent (hr : C.radius (pt x) ≤ r) (i : Idx) :
    Sobolev.tangentD i (A.atRadius r) (pt x) = Sobolev.tangentD i (B.atRadius r) (pt x) := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((tangent_cont A i (pt x)).continuousAt.continuousWithinAt (s := Ioi r))
    ((tangent_cont B i (pt x)).continuousAt.continuousWithinAt (s := Ioi r))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.interior (hr.trans_lt ht) i

end Agrees

end Luminosity.Coeff

end NullPenrose.Uniformization.Bondi
end
