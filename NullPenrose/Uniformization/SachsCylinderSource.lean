module

public import NullPenrose.Uniformization.SachsCylinderCommutator

/-!
# Measured energy and the outgoing spacetime curvature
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

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma readings (x : Sph) :
    2 * X.j.atPoint r x = L.ricciLL X r x ∧
    X.e.atPoint r x = L.einsteinLN X r x ∧
    ∀ i, (X.J i).atPoint r x = L.ricciLA X r x i := by
  obtain ⟨T,ht,hj,he,hJ⟩ := H.source r hr x
  have hT : T.Valid D.M (L.chart (r,pt x)) := ht
  have h₁ := H.outgoing_row hr hT
  have h₂ := H.incoming_row hr hT
  have h₃ := H.mixed_row hr hT
  simp only [H.curvature hr hT,H.joint.out hr] at h₁ h₂ h₃
  refine ⟨hj.symm.trans h₁,he.symm.trans h₂,fun i => ?_⟩
  have h := h₃ i
  rw [H.joint.axis hr] at h
  have hv := hJ (basis i)
  rw [Sobolev.ContinuousGradient.coordinate_dot] at hv
  exact hv.symm.trans h

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
