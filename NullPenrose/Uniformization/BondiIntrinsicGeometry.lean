module

public import NullPenrose.Uniformization.BondiIntrinsicJets

/-!
# Intrinsic tensors up to the initial graph

Projected derivatives of the angular metric determine the connection
and curvature. The radial jet and one further tangential derivative
determine the shear divergence. Every quantity is independent of
the extension below the cut.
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

lemma residual (i j : Idx) : (X.residual i j).Agrees (Y.residual i j) C :=
  fun r x hr => congrArg (· - _) ((h r x hr.le).metric i j)

lemma inverse (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) (i j : Idx) :
    Ambient.inverse (X.g.atRadius r - sphere) i j (pt x) =
      Ambient.inverse (Y.g.atRadius r - sphere) i j (pt x) := by
  have he (k l : Idx) : X.g.atRadius r k l (pt x) = Y.g.atRadius r k l (pt x) :=
    (h r x hr).metric k l
  simp only [Ambient.inverse,adj,Pi.sub_apply,he]

lemma derivative (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) (k i j : Idx) :
    Ambient.deriv (X.g.atRadius r - sphere) k i j (pt x) =
      Ambient.deriv (Y.g.atRadius r - sphere) k i j (pt x) := by
  have hd : Sobolev.tangentD k ((X.g.atRadius r - sphere) i j) (pt x) =
      Sobolev.tangentD k ((Y.g.atRadius r - sphere) i j) (pt x) :=
    (h.residual i j).tangent hr k
  have he (a b : Idx) : (X.g.atRadius r - sphere) a b (pt x) =
      (Y.g.atRadius r - sphere) a b (pt x) := (h.residual a b).value hr
  simp only [Ambient.deriv,hd,he]

lemma gamma (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) (l i j : Idx) :
    Ambient.gamma (X.g.atRadius r - sphere) l i j (pt x) =
      Ambient.gamma (Y.g.atRadius r - sphere) l i j (pt x) := by
  simp only [Ambient.gamma,Ambient.lower,h.inverse r x hr,h.derivative r x hr]

lemma christoffel (l i j : Idx) : (X.christoffel l i j).Agrees (Y.christoffel l i j) C :=
  fun r x hr => h.gamma r x hr.le l i j

lemma derivative3 (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) (k l i j : Idx) :
    Ambient.deriv3 (Ambient.gamma (X.g.atRadius r - sphere)) k l i j (pt x) =
      Ambient.deriv3 (Ambient.gamma (Y.g.atRadius r - sphere)) k l i j (pt x) := by
  have hd : Sobolev.tangentD k (Ambient.gamma (X.g.atRadius r - sphere) l i j) (pt x) =
      Sobolev.tangentD k (Ambient.gamma (Y.g.atRadius r - sphere) l i j) (pt x) :=
    (h.christoffel l i j).tangent hr k
  simp only [Ambient.deriv3,hd,h.gamma r x hr]

lemma curvature (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) :
    X.curvature r x = Y.curvature r x := by
  simp only [Fields.curvature,Ambient.gauss,Ambient.ricci,ricciSquare,
    h.inverse r x hr,h.derivative3 r x hr,h.gamma r x hr]

lemma shear (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) (i j : Idx) :
    Ambient.raise (X.g.atRadius r - sphere) (X.g.dot.atRadius r) i j (pt x) =
      Ambient.raise (Y.g.atRadius r - sphere) (Y.g.dot.atRadius r) i j (pt x) := by
  have hd (a b : Idx) : X.g.dot.atRadius r a b (pt x) = Y.g.dot.atRadius r a b (pt x) :=
    h.metric_dot r x hr a b
  simp only [Ambient.raise,h.inverse r x hr,hd]

lemma raised (i j : Idx) : (X.raised i j).Agrees (Y.raised i j) C :=
  fun r x hr => h.shear r x hr.le i j

lemma divShear (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) (j : Idx) :
    X.divShear r j (pt x) = Y.divShear r j (pt x) := by
  have hd (k l i : Idx) :
      Sobolev.tangentD k (Ambient.raise (X.g.atRadius r - sphere) (X.g.dot.atRadius r) l i) (pt x) =
      Sobolev.tangentD k (Ambient.raise (Y.g.atRadius r - sphere) (Y.g.dot.atRadius r) l i) (pt x) :=
    (h.raised l i).tangent hr k
  simp only [Fields.divShear,Ambient.shearDiv,Ambient.shapeDerivative,Ambient.deriv,hd,
    h.shear r x hr,h.gamma r x hr]

end Luminosity.Fields.IdenticalAbove

end NullPenrose.Uniformization.Bondi
end
