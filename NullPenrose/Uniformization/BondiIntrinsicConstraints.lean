module

public import NullPenrose.Uniformization.BondiIntrinsicGeometry

/-!
# Physical equations are independent of ambient representatives

At a fixed point of the closed physical sheet the tangential
and radial derivatives of either extension give the same constraints.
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

namespace Luminosity.Fields.IdenticalAbove

open GeometricPullback

variable {X Y : Fields} {C : Cut} (h : X.IdenticalAbove Y C)
include h

lemma pressure : X.pressure.Agrees Y.pressure C :=
  fun t y ht => (h t y ht.le).pressure

lemma z : X.z.Agrees Y.z C := by
  intro t y ht
  change t ^ 2 * X.pressure.atPoint t y + t = t ^ 2 * Y.pressure.atPoint t y + t
  rw [h.pressure t y ht]

lemma acceleration : X.acceleration.Agrees Y.acceleration C :=
  fun t y ht => h.kappa t y ht.le

lemma form (i : Idx) : (X.w i).Agrees (Y.w i) C :=
  fun t y ht => (h t y ht.le).connection i

lemma lifted (i : Idx) : (X.lifted X.w i).Agrees (Y.lifted Y.w i) C := by
  intro t y ht
  change Ambient.up (X.g.atRadius t) (X.w.atRadius t) i (pt y) =
    Ambient.up (Y.g.atRadius t) (Y.w.atRadius t) i (pt y)
  exact Finset.sum_congr rfl fun j _ =>
    congrArg₂ (· * ·) (h.inverse t y ht.le i j) (h.form j t y ht)

lemma up (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) (i : Idx) :
    Ambient.up (X.g.atRadius r) (X.w.atRadius r) i (pt x) =
      Ambient.up (Y.g.atRadius r) (Y.w.atRadius r) i (pt x) :=
  (h.lifted i).value hr

lemma square_w (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) :
    X.square X.w r x = Y.square Y.w r x :=
  Finset.sum_congr rfl fun i _ =>
    congrArg₂ (· * ·) ((h.form i).value hr) (h.up r x hr i)

lemma div (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) : X.div r x = Y.div r x := by
  have hd (i : Idx) :
      Sobolev.tangentD i (Ambient.up (X.g.atRadius r) (X.w.atRadius r) i) (pt x) =
      Sobolev.tangentD i (Ambient.up (Y.g.atRadius r) (Y.w.atRadius r) i) (pt x) :=
    (h.lifted i).tangent hr i
  simp only [Fields.div,Ambient.divergence,Ambient.derivativeUp,hd,h.up r x hr,h.gamma r x hr]

lemma square_J (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) :
    X.square X.J r x = Y.square Y.J r x := by
  have H (j : Idx) : X.J.atRadius r j (pt x) = Y.J.atRadius r j (pt x) := (h r x hr).mixed j
  have K (j : Idx) : (X.J j).atPoint r x = (Y.J j).atPoint r x := H j
  simp only [Fields.square,Ambient.up,K,H,h.inverse r x hr]

lemma connection (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) (i : Idx)
    (he : 2 * r * (X.w i).atPoint r x + r ^ 2 * (X.w.dot i).atPoint r x =
      r ^ 2 * (-X.divShear r i (pt x) + Sobolev.tangentD i (X.kappa r) (pt x) +
        (X.J i).atPoint r x)) :
    2 * r * (Y.w i).atPoint r x + r ^ 2 * (Y.w.dot i).atPoint r x =
      r ^ 2 * (-Y.divShear r i (pt x) + Sobolev.tangentD i (Y.kappa r) (pt x) +
        (Y.J i).atPoint r x) := by
  have hw : (X.w.dot i).atPoint r x = (Y.w.dot i).atPoint r x := (h.form i).radial.value hr
  have hk : Sobolev.tangentD i (X.kappa r) (pt x) = Sobolev.tangentD i (Y.kappa r) (pt x) :=
    h.acceleration.tangent hr i
  have hJ : (X.J i).atPoint r x = (Y.J i).atPoint r x := (h r x hr).mixed i
  rwa [(h.form i).value hr,hw,h.divShear r x hr,hk,hJ] at he

lemma luminosity (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r)
    (he : X.z.dot.atPoint r x + X.kappa r (pt x) * X.z.atPoint r x =
      1 - X.curvature r x + X.div r x + X.square X.w r x + r * X.kappa r (pt x) +
        r ^ 2 * X.e.atPoint r x) :
    Y.z.dot.atPoint r x + Y.kappa r (pt x) * Y.z.atPoint r x =
      1 - Y.curvature r x + Y.div r x + Y.square Y.w r x + r * Y.kappa r (pt x) +
        r ^ 2 * Y.e.atPoint r x := by
  have hi : X.e.atPoint r x = Y.e.atPoint r x := (h r x hr).incoming
  rwa [h.z.radial.value hr,h.kappa r x hr,h.z.value hr,h.curvature r x hr,
    h.div r x hr,h.square_w r x hr,hi] at he

end Luminosity.Fields.IdenticalAbove

end NullPenrose.Uniformization.Bondi
end
