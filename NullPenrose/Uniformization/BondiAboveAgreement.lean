module

public import NullPenrose.Uniformization.BondiAboveRestriction

/-!
# Independence of the luminosity equations from extensions

The only differentiated fields beyond the common angular metric
are the pressure, connection, and nonaffinity. Comparing two smooth
representatives on the actual graph domain fixes every term.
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

namespace Luminosity.Fields

structure Agree (X Y : Fields) (C : Cut) : Prop where
  metric : X.g = Y.g
  connection : ∀ i, (X.w i).Agrees (Y.w i) C
  pressure : X.pressure.Agrees Y.pressure C
  outgoing : X.j.Agrees Y.j C
  incoming : X.e.Agrees Y.e C
  mixed : ∀ i, (X.J i).Agrees (Y.J i) C

namespace Agree

variable {X Y : Fields} {C : Cut} {r : ℝ} {x : Sph} (h : X.Agree Y C)
include h

lemma z : X.z.Agrees Y.z C := by
  intro t y ht
  change t ^ 2 * X.pressure.atPoint t y + t = t ^ 2 * Y.pressure.atPoint t y + t
  rw [h.pressure t y ht]

lemma acceleration : X.acceleration.Agrees Y.acceleration C := by
  intro t y ht
  change X.kappa t (pt y) = Y.kappa t (pt y)
  unfold kappa
  rw [h.metric]
  exact congrArg (fun u => t / 2 * (traceSq (Y.g.atRadius t) (Y.g.dot.atRadius t) (pt y) +
    2 * u)) (h.outgoing t y ht)

lemma lifted (i : Idx) : (X.lifted X.w i).Agrees (Y.lifted Y.w i) C := by
  intro t y ht
  change Ambient.up (X.g.atRadius t) (X.w.atRadius t) i (pt y) =
    Ambient.up (Y.g.atRadius t) (Y.w.atRadius t) i (pt y)
  rw [h.metric]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (h.connection j t y ht)

lemma kappa_eq (hr : C.radius (pt x) ≤ r) :
    X.kappa r (pt x) = Y.kappa r (pt x) := h.acceleration.value hr

lemma up_eq (hr : C.radius (pt x) ≤ r) (i : Idx) :
    Ambient.up (X.g.atRadius r) (X.w.atRadius r) i (pt x) =
      Ambient.up (Y.g.atRadius r) (Y.w.atRadius r) i (pt x) :=
  (h.lifted i).value hr

lemma square_w (hr : C.radius (pt x) ≤ r) :
    X.square X.w r x = Y.square Y.w r x :=
  Finset.sum_congr rfl fun i _ =>
    congrArg₂ (· * ·) ((h.connection i).value hr) (h.up_eq hr i)

lemma div_eq (hr : C.radius (pt x) ≤ r) : X.div r x = Y.div r x := by
  have hd (i : Idx) :
      Sobolev.tangentD i (Ambient.up (X.g.atRadius r) (X.w.atRadius r) i) (pt x) =
      Sobolev.tangentD i (Ambient.up (Y.g.atRadius r) (Y.w.atRadius r) i) (pt x) :=
    (h.lifted i).tangent hr i
  simp only [Fields.div,Ambient.divergence,Ambient.derivativeUp,hd,h.up_eq hr]
  rw [h.metric]

lemma square_J (hr : C.radius (pt x) ≤ r) :
    X.square X.J r x = Y.square Y.J r x := by
  have H (j : Idx) : X.J.atRadius r j (pt x) = Y.J.atRadius r j (pt x) := (h.mixed j).value hr
  simp only [Fields.square,Ambient.up,fun i => (h.mixed i).value hr,H,h.metric]

end Agree

end Luminosity.Fields

end NullPenrose.Uniformization.Bondi
end
