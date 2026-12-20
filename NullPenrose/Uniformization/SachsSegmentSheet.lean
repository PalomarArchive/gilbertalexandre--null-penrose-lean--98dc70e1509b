module

public import NullPenrose.Characteristic.MaxwellBondi
public import NullPenrose.Characteristic.LorentzScreen
public import NullPenrose.Uniformization.BondiAlignedInverse

/-!
# One geometric null sheet with an exterior luminosity foliation

The generator label stays fixed. The time of a luminosity section can depend
on both radius and label. All normalizations below use the original metric
and the original labels, before any terminal uniformization.
-/

@[expose] public section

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

/-- A regular null sheet in a normalized Gaussian chart. The initial cut
is at time zero. The generator time can be nonaffine. -/
structure Cylinder where
  M : Gaussian.Raw
  smooth : ContDiff ℝ 6 M.g
  split : ∀ t, 0 ≤ t → ∀ x ∈ S2, M.Split (atH (t,x))
  spacelike : ∀ t, 0 ≤ t → ∀ x ∈ S2, M.Positive (atH (t,x))
  trapped : InitiallyTrapped M

namespace Cylinder

variable (D : Cylinder)

/-- Intrinsic metric of a time section in the original labels. -/
def screen (t : ℝ) (x : V3) :=
  induced horizontal ⟨horizontal_add,fun r v => horizontal_smul v r⟩ (D.M.g (atH (t,x)))

lemma screen_pair (t : ℝ) (x u v : V3) :
    D.screen t x v ⬝ᵥ u = D.M.g (atH (t,x)) (horizontal u) (horizontal v) :=
  induced_pair ..

/-- The area radius of the single initial cut. -/
def areaRadius := Real.sqrt (∫ x : Sph, Real.sqrt
  (FG.Rest.Geometry.gramDet x (D.screen 0 (pt x))) ∂skyMeasure)

def causal (t : ℝ) (x : V3) (a : Event) : Prop :=
  Tan x a ∧ 0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ D.M.g (atH (t,x)) a a ≤ 0

def Dominant : Prop :=
  ∀ t, 0 ≤ t → ∀ x ∈ S2, ∃ u v : Event,
    (Tetrad.standard u v).Valid D.M (atH (t,x)) ∧
    ∀ a, D.causal t x a → 0 ≤ D.M.einstein 0 (atH (t,x)) u v ell a

/-- Source-free Maxwell fields on the full sheet, with the dominant
condition on the residual stress. -/
structure Charged (W U : EM.TwoForm) : Prop where
  faraday : ∀ t, 0 ≤ t → ∀ x ∈ S2, W.ClosedAt (atH (t,x))
  gauss : ∀ t, 0 ≤ t → ∀ x ∈ S2, U.ClosedAt (atH (t,x))
  hodge : ∀ t, 0 ≤ t → ∀ x ∈ S2, W.DualAt U D.M (atH (t,x))
  energy : ∀ t, 0 ≤ t → ∀ x ∈ S2, ∃ T : Tetrad, T.Valid D.M (atH (t,x)) ∧
    ∀ a, D.causal t x a → 0 ≤ W.residual D.M T 0 (atH (t,x)) ell a

/-- A family of sections. The luminosity outgoing generator is
`speed • ell`. Its conjugate null normal is `N`. -/
structure Foliation (a : ℝ) where
  time : ℝ → V3 → ℝ
  speed : ℝ → V3 → ℝ
  N : ℝ → V3 → Event
  cut : ∀ r > a, ContDiff ℝ 6 (time r)
  lapse : ∀ r > a, ContDiff ℝ 1 (speed r)
  normal : ∀ r > a, ContDiff ℝ 1 (N r)
  height : ∀ r > a, ∀ x ∈ S2, 0 < time r x
  increasing : ∀ r > a, ∀ x ∈ S2, 0 < speed r x
  derivative : ∀ r > a, ∀ x ∈ S2, HasDerivAt (fun t => time t x) (speed r x) r
  tangent : ∀ r > a, ∀ x ∈ S2, Tan x (N r x)
  null : ∀ r > a, ∀ x ∈ S2, D.M.g (atH (time r x,x)) (N r x) (N r x) = 0
  pair : ∀ r > a, ∀ x ∈ S2, D.M.g (atH (time r x,x)) (N r x) (speed r x • ell) = -1
  orthogonal : ∀ r > a, ∀ x ∈ S2, ∀ v : V3, v ⬝ᵥ x = 0 →
    D.M.g (atH (time r x,x)) (N r x) (fderiv ℝ (time r) x v,0,v) = 0

namespace Foliation

variable {D} {a : ℝ} (L : D.Foliation a)

def point (r : ℝ) (x : V3) := atH (L.time r x,x)

def lift (r : ℝ) (x v : V3) : Event := (fderiv ℝ (L.time r) x v,0,v)

/-- Incoming second form in the original luminosity normalization. -/
def incoming (r : ℝ) (x v : V3) :=
  D.M.g (L.point r x) (fderiv ℝ (L.N r) x v) (L.lift r x v) +
    D.M.K (L.point r x) (L.lift r x v) (L.N r x) (L.lift r x v)

/-- Normal connection in the original luminosity normalization. -/
def torsion (r : ℝ) (x v : V3) :=
  -(D.M.g (L.point r x) (fderiv ℝ (L.speed r) x v • ell) (L.N r x) +
    D.M.K (L.point r x) (L.lift r x v) (L.speed r x • ell) (L.N r x))

/-- The angular metric, incoming expansion and connection coefficients
of this foliation. The trace is independent of the orthonormal pair. -/
structure Represents (X : Fields) : Prop where
  metric : ∀ r > a, ∀ x : Sph, ∀ u v : V3, u ⬝ᵥ pt x = 0 → v ⬝ᵥ pt x = 0 →
    D.M.g (L.point r (pt x)) (horizontal u) (horizontal v) =
      r ^ 2 * (X.angularMetric r (pt x) u ⬝ᵥ v)
  pressure : ∀ r > a, ∀ x : Sph, ∀ u v,
    D.M.ScreenPair (L.point r (pt x)) u v →
      L.incoming r (pt x) u + L.incoming r (pt x) v = X.pressure.atPoint r x
  connection : ∀ r > a, ∀ x : Sph, ∀ v : V3, v ⬝ᵥ pt x = 0 →
    (fun i => (X.w i).atPoint r x) ⬝ᵥ v = L.torsion r (pt x) v

def Matter (X : Fields) : Prop :=
  ∀ r > a, ∀ x : Sph, ∀ T : Tetrad, T.Valid D.M (L.point r (pt x)) →
    T.einstein D.M 0 (L.point r (pt x)) (L.speed r (pt x) • ell) (L.N r (pt x)) =
      X.e.atPoint r x

end Foliation

end Cylinder

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
