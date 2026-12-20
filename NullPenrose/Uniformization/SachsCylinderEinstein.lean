module

public import NullPenrose.Uniformization.SachsCylinderGaussTrace

/-!
# Physical cross-focusing on the exterior sections
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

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

namespace Cylinder.Foliation

open Jet
open Sachs.Metric (Dir Label)

variable {D : Cylinder} {a r : ℝ} {X : Fields} {L : D.Foliation a}

def nablaW (X : Fields) (r : ℝ) (x : Sph) (i l : Idx) :=
  AngularFrame.D i (fun y => W X r y l) x + pt x l * W X r x i +
    ∑ j, (product X).Γ r x i j l * W X r x j

def divW (X : Fields) (r : ℝ) (x : Sph) := ∑ i, nablaW X r x i i

def squareW (X : Fields) (r : ℝ) (x : Sph) := ∑ i, (X.w i).atPoint r x * W X r x i

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

theorem incoming_curvature (x : Sph) (i l : Idx) :
    (L.R X none (some i) .inward r x).2.2 l =
      Sachs.Metric.delta none (fun t y => (L.move X (some i) .inward t y).2.2 l) r x -
      (X.w i).atPoint r x * W X r x l + (∑ j, L.C X r x i j * (product X).B r x j l) -
      nablaW X r x i l + L.acceleration r x * L.C X r x i l := by
  have ht : pt x ⬝ᵥ W X r x = 0 := H.screen.lift_tangent hr x ((fun i => (X.w i).atPoint r x))
  have he := Sachs.Metric.Regular.tangent_action (M := product X) (r := r) ht i l
  simp only [R,adjust,sub_zero,Prod.snd_sub,Pi.sub_apply,nabla,Sachs.Metric.delta,Sachs.Metric.correction,
    H.move_in hr,H.move_en hr,H.move_ee hr,H.move_ie hr,H.move_ij hr,H.move_ei hr,he,nablaW]
  ring

lemma trace_incoming (x : Sph) :
    ∑ i, (L.R X none (some i) .inward r x).2.2 i =
      X.pressure.dot.atPoint r x - squareW X r x +
      (∑ i, ∑ j, L.C X r x i j * (product X).B r x j i) - divW X r x +
      L.acceleration r x * X.pressure.atPoint r x := by
  simp only [H.incoming_curvature hr,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,H.pressure_radial hr,H.C_trace hr,squareW,divW]

/-- The nonaffine equation before introducing the luminosity aspect. -/
theorem einstein_LN (x : Sph) :
    L.einsteinLN X r x =
      X.pressure.dot.atPoint r x +
      (2 / r + L.acceleration r x) * X.pressure.atPoint r x +
      Ambient.gauss ((product X).slice.atRadius r-sphere) x / r ^ 2 - divW X r x - squareW X r x := by
  rw [einsteinLN,H.trace_incoming hr,H.gauss_trace hr]
  ring


end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
