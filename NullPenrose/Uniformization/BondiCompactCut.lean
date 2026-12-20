module

public import NullPenrose.Uniformization.BondiCompactLimit
public import NullPenrose.Uniformization.BondiAffineBound

/-!
# The smooth Bondi inequality for any initial graph

Express the tilted pressure entirely in the input coefficients. No
affine coordinate, asymptotic tensor law or pressure on a transformed
sky is part of the initial graph criterion.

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

open Luminosity Ambient NullPenrose.Potential.Schauder

variable (X : Fields) (C : Cut)

def graphVector (x : V3) : V3 :=
  let d := tgrad (fun y => log (C.radius y)) x
  let h (i j : Idx) := (X.g i j).val (C.radius x,x) - sphere i j x
  fun i => d i - ((∑ j, h j i * d j) - (∑ j, h j j) * d i)

def graphPressure (x : V3) :=
  let r := C.radius x
  let d := tgrad (fun y => log (C.radius y)) x
  let v := graphVector X C x
  X.pressure.val (r,x) + (∑ i, fderiv ℝ (graphVector X C) x (project x (basis i)) i) / r +
    2 * ((fun i => (X.w i).val (r,x)) ⬝ᵥ v) / r + X.kappa r x * (d ⬝ᵥ v)

variable {X} {p : Ex} {a : ℝ} (Y : Smooth.Orders X) (s : X.Solves p a)

lemma graphVector_eq : C.direction (Y.expansion s) = graphVector X C := by
  funext x
  let A := Smooth.deviation X (C.radius x,x)
  have ht : trace3 A = ∑ j, ((X.g j j).val (C.radius x,x) - sphere j j x) := by
    rw [trace3_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ j, ((X.g j i).val (C.radius x,x) - sphere j i x) * (Pi.single i 1 : V3) j = _
    simp [Pi.single_apply,mul_ite]
  change C.slope x - (A (C.slope x) - trace3 A • C.slope x) = _
  rw [ht]
  rfl

lemma graphPressure_eq : C.pressure (Y.expansion s) = graphPressure X C := by
  funext x
  simp only [Cut.pressure,graphVector_eq,divergence,tangentialTrace,trace3_apply]
  rfl

namespace Profiles

variable (P : Profiles X)

theorem penrose (s : X.Solves p a)
    (ha : ∀ x : Sph, a < C.radius (pt x))
    (hp : ∀ x : Sph, 0 ≤ graphPressure X C (pt x))
    (hc : ∀ O, SkyFamily.LocalCross C O (P.orders s) s P.differentiated) :
    let M := momentum P.mass
    ‖M.2‖ < M.1 ∧ sqrt (‖M.2‖^2 + (C.areaRadius/2)^2) ≤ M.1 ∧
      (M.1 = sqrt (‖M.2‖^2 + (C.areaRadius/2)^2) →
        (∀ x : Sph, graphPressure X C (pt x) = 0) ∧
        ∀ x : Sph, ∀ r ≥ C.radius (pt x),
          X.j.atPoint r x = 0 ∧ X.e.atPoint r x = 0 ∧ ∀ i, (X.J i).atPoint r x = 0) := by
  rw [← graphPressure_eq C (P.orders s) s] at hp ⊢
  exact ⟨Transport.future_timelike C (P.orders s) s P.differentiated ha hc hp,
    Transport.invariant_bound C (P.orders s) s P.differentiated ha hc hp,
    Transport.equality_matter C (P.orders s) s P.differentiated ha hc hp⟩

end Profiles

end Compact

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
