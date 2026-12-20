module

public import NullPenrose.Uniformization.BondiSpacetimeCanonical
public import NullPenrose.Uniformization.BondiSpacetimeRigidity
public import NullPenrose.Uniformization.BondiCoulombReading

/-!
# Bondi and charged Bondi conclusions from spacetime coefficients

The metric and incoming cut determine all representatives. Differentiated
falloff is imposed on those coefficients. A source-free Hodge pair gives
the dyonic version after the electromagnetic stress is removed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff

namespace Sachs
namespace Metric
namespace Canonical


open NullPenrose.ShearedFit NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.Uniformization.Bondi.Rest
open Rest.Affine Rest.Affine.Transport

variable {M : Metric} {a b : ℝ} (h : M.Regular a) (hab : a < b)
  (P : Falloff (traces h hab)) (C : Cut)
  (hC : ∀ x : Sph, b < C.radius (pt x))
  (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure (traces h hab) C (pt x))

include P hC hp

theorem bondi_metric (p : Ex) (hn : M.profiles.Normalized) (hd : M.Dominant a) :
    let X := traces h hab
    ∃ B, Strong.Measurements M X p B ∧ ‖B.2‖ < B.1 ∧
      √(‖B.2‖^2 + (C.areaRadius/2)^2) ≤ B.1 ∧
      (B.1 = √(‖B.2‖^2 + (C.areaRadius/2)^2) ↔
        (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ Strong.VacuumCurrent M C ∧
          ∃ O : Observer, (Rest.action O B).2 = 0 ∧
            ∃ (Z : RN.Test RN.uncharged) (ψ : V3 → ℝ), Z.a = C.areaRadius ∧ Reading.Matches C O X Z ψ) :=
  Strong.schwarzschild P C (restriction h hab) hC hp p hn (dominant hd hab.le)


theorem charged_metric (p : Ex) (hn : M.profiles.Normalized) {W U : EM.TwoForm}
    (hF : Light.Physical (restriction h hab) W U) :
    let X := traces h hab
    let Q := Light.total C W U
    let R := max C.areaRadius Q
    ∃ B, Strong.Measurements M X p B ∧ ‖B.2‖ < B.1 ∧
      let L := √(‖B.2‖^2 + ((R + Q^2/R)/2)^2)
      L ≤ B.1 ∧ (B.1 = L ↔ Light.Pullback C X B W U) ∧
        (C.areaRadius < Q → L < B.1) := by
  let H := restriction h hab
  let s := P.solves p H hF.dominant
  let Y := P.orders s
  exact ⟨_,Strong.measurements P H p hn s,
    (Compact.End.bound C Y s P.differentiated hC hp).1,
    Light.charged_explicit C Y s P.differentiated hC hp (hF.source Y s)⟩

end Canonical
end Metric
end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
