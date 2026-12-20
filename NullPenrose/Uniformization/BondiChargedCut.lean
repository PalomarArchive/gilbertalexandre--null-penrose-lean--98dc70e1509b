module

public import NullPenrose.Uniformization.SobolevTerminal
public import NullPenrose.ChargedPenrose

/-!
# Radiative Maxwell fields on aligned luminosity cuts

The two Maxwell flux densities are taken in the normalized terminal
frame. The incoming energy controls their squares before the change
of area. The charged correction then
contributes to both moments of the terminal reading.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose

namespace Fields

/-- The doubled charged aspect, with the normal Maxwell components on
the finite sheet. Both components may vary over the terminal sphere. -/
def chargedReading (S : Physical) (P B : ℝ → ℝ → ℝ) (θ φ : ℝ) :=
  S.fitted.measured 0 θ φ + S.fitted.R (nVec θ φ) ^ 3 * (P θ φ ^ 2 + B θ φ ^ 2)

/-- The data supplied by the charged finite theorem on each large cut.
The terminal affine frame and the luminosity frame differ by a boost,
which preserves the normal electric and magnetic components. -/
def ChargedTerminal (X : Fields) (p : Ex) (aC Q : ℝ) : Prop :=
  let _s := Sobolev.scale p
  ∀ K : ℝ, 0 < K → ∀ᶠ r in atTop, ∀ e : GaugeAt p,
    Uniformizes (X.g.sky p r) e → PositiveDiffeo (skyAt e) →
      ‖e‖ ≤ K * X.size p r → Aligned e (K * X.size p r) →
      ∃ (S : Physical) (P B : ℝ → ℝ → ℝ), S.aC = aC ∧ X.SameCut r e S ∧ C2 P ∧ C2 B ∧
      (∀ x θ φ, skyAt e (pt x) = nVec θ φ → P θ φ ^ 2 + B θ φ ^ 2 ≤ X.e.atPoint r x) ∧
      Real.sqrt (‖SkyMomentum.dipole (chargedReading S P B)‖ ^ 2 + mCharged 0 Q aC ^ 2) ≤
        SkyMomentum.energy (chargedReading S P B)

end Fields

end NullPenrose.Uniformization.Bondi.Luminosity
