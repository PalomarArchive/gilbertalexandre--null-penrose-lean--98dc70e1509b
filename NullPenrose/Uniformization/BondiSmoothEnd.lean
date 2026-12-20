module

public import NullPenrose.Uniformization.BondiCompactCut
public import NullPenrose.Uniformization.SachsGraphFocus

/-!
# The Bondi inequality in a smooth complete luminosity gauge

The equations on luminosity spheres suffice for both transformed
constraints. Applying the complete optical comparison in the rest
frame removes all boundary matching and finite-strip assumptions.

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

open NullPenrose.ShearedFit
open scoped ContDiff

namespace Compact

open Luminosity NullPenrose.Potential.Schauder

namespace End

variable {X : Fields} {p : Ex} {a : ℝ}
  (C : Cut) (Y : Smooth.Orders X) (s : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x))
  (hp : ∀ x : Sph, 0 ≤ graphPressure X C (pt x))

theorem affine (O : Observer) :
    let D := Transport.data C O Y s d ha
    D.toComplete.Laws ∧ D.energy = (action O (momentum Y.m)).1 ∧
    D.area = C.areaRadius ∧
    (D.toComplete.InitialPressure ↔ ∀ x : Sph, 0 ≤ graphPressure X C (pt x)) := by
  have hc := SkyFamily.local_cross C O Y s d ha
  rw [← graphPressure_eq C Y s]
  exact ⟨Transport.laws C O Y s d ha hc (Transport.Mixed.local_mixed C O Y s d ha),
    Transport.energy C O Y s d ha hc,Transport.area C O Y s d ha,
    Transport.initial_pressure C O Y s d ha⟩

include s d ha hp

theorem bound :
    ‖(momentum Y.m).2‖ < (momentum Y.m).1 ∧
    sqrt (‖(momentum Y.m).2‖^2 + (C.areaRadius/2)^2) ≤ (momentum Y.m).1 := by
  rw [← graphPressure_eq C Y s] at hp
  exact ⟨Transport.future_timelike C Y s d ha
    (fun O => SkyFamily.local_cross C O Y s d ha) hp,
    Transport.invariant_bound C Y s d ha (fun O => SkyFamily.local_cross C O Y s d ha) hp⟩

theorem equality :
    (momentum Y.m).1 = sqrt (‖(momentum Y.m).2‖^2 + (C.areaRadius/2)^2) ↔
      ∃ O : Observer, (action O (momentum Y.m)).2 = 0 ∧ Transport.AllExact C Y s d O ha := by
  rw [← graphPressure_eq C Y s] at hp
  exact Transport.invariant_equality C Y s d ha
    (fun O => SkyFamily.local_cross C O Y s d ha) hp

theorem rigidity
    (he : (momentum Y.m).1 = sqrt (‖(momentum Y.m).2‖^2 + (C.areaRadius/2)^2)) :
    (∀ x : Sph, graphPressure X C (pt x) = 0) ∧
    ∀ x : Sph, ∀ r ≥ C.radius (pt x),
      X.j.atPoint r x = 0 ∧ X.e.atPoint r x = 0 ∧ ∀ i, (X.J i).atPoint r x = 0 := by
  rw [← graphPressure_eq C Y s] at hp ⊢
  exact Transport.equality_matter C Y s d ha
    (fun O => SkyFamily.local_cross C O Y s d ha) hp he

end End

theorem Profiles.complete {X : Fields} {p : Ex} {a : ℝ} (P : Profiles X)
    (C : Cut) (s : X.Solves p a)
    (ha : ∀ x : Sph, a < C.radius (pt x))
    (hp : ∀ x : Sph, 0 ≤ graphPressure X C (pt x)) :
    let M := momentum P.mass
    ‖M.2‖ < M.1 ∧ sqrt (‖M.2‖^2 + (C.areaRadius/2)^2) ≤ M.1 ∧
      (M.1 = sqrt (‖M.2‖^2 + (C.areaRadius/2)^2) →
        (∀ x : Sph, graphPressure X C (pt x) = 0) ∧
        ∀ x : Sph, ∀ r ≥ C.radius (pt x),
          X.j.atPoint r x = 0 ∧ X.e.atPoint r x = 0 ∧ ∀ i, (X.J i).atPoint r x = 0) :=
  P.penrose C s ha hp (fun O => SkyFamily.local_cross C O (P.orders s) s P.differentiated ha)

end Compact

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
