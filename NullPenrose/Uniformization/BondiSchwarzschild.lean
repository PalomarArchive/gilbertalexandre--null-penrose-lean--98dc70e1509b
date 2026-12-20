module

public import NullPenrose.Uniformization.BondiSmoothEnd
public import NullPenrose.Uniformization.BondiRNSheet

/-!
# The rest-frame equality criterion for a smooth Bondi end

The full equality criterion consists of a potential in a rest sky,
a subcritical impact field, and agreement with the metric and
normal connection induced by the embedded Schwarzschild sheet.
The proof works in both directions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Luminosity NullPenrose.Potential.Schauder

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x)) (O : Observer)

theorem schwarzschild_equivalence :
    AllExact C Y h d O ha ↔
      ∃ (Z : Test uncharged) (ψ : V3 → ℝ),
        Exterior.Schwarzschild (data C O Y h d ha).toComplete Z ψ := by
  unfold AllExact
  dsimp only
  rw [← area C O Y h d ha,← initial_zero C O Y h d ha]
  exact exists_congr fun Z => Exterior.schwarzschild_sheet_iff
    (rays_of_fields C O Y h d ha).optical_continuous Z

variable (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))

include hp

theorem schwarzschild_rigidity :
    (momentum Y.m).1 = sqrt (‖(momentum Y.m).2‖^2 + (C.areaRadius/2)^2) ↔
      ∃ O : Observer, (action O (momentum Y.m)).2 = 0 ∧
        ∃ (Z : Test uncharged) (ψ : V3 → ℝ),
          Exterior.Schwarzschild (data C O Y h d ha).toComplete Z ψ := by
  rw [Compact.End.equality C Y h d ha hp]
  exact exists_congr fun O => and_congr_right fun _ => schwarzschild_equivalence C Y h d ha O

theorem profile_rigidity (P : Compact.Profiles X) :
    (momentum P.mass).1 = sqrt (‖(momentum P.mass).2‖^2 + (C.areaRadius/2)^2) ↔
      ∃ O : Observer, (action O (momentum P.mass)).2 = 0 ∧
        ∃ (Z : Test uncharged) (ψ : V3 → ℝ),
          Exterior.Schwarzschild
            (data C O (P.orders h) h P.differentiated ha).toComplete Z ψ :=
  schwarzschild_rigidity C (P.orders h) h P.differentiated ha hp

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
