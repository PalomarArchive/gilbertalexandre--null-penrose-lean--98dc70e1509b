module

public import NullPenrose.Uniformization.SachsCylinderKoszul

/-!
# Connection coefficients in the moving luminosity frame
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

def C (L : D.Foliation a) (X : Fields) (r : ℝ) (x : Sph) (i : Idx) :=
  (product X).liftForm r x (L.incomingForm r x i)

def W (X : Fields) (r : ℝ) (x : Sph) :=
  (product X).liftForm r x (fun i => (X.w i).atPoint r x)

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma move_ee (x : Sph) :
    L.move X none .out r x = (L.acceleration r x,0,0) := by
  simp [move,upper,acceleration,H.oo hr,H.acceleration_angular hr]
  funext k
  simp [Sachs.Metric.liftForm]

lemma move_ie (x : Sph) (i : Idx) :
    L.move X (some i) .out r x = ((X.w i).atPoint r x,0,(product X).B r x i) := by
  simp only [move,upper,LinearMap.coe_mk,AddHom.coe_mk,H.lower_connection hr,H.oo hr,
    H.lower_outgoing hr,Sachs.Metric.B,neg_neg,neg_zero]

lemma move_ei (x : Sph) (i : Idx) :
    L.move X none (.axis i) r x = ((X.w i).atPoint r x,0,(product X).B r x i) := by
  rw [← H.move_ie hr]
  simp only [move,H.torsion_radial]

lemma move_en (x : Sph) :
    L.move X none .inward r x = (0,-L.acceleration r x,W X r x) := by
  simp only [move,upper,LinearMap.coe_mk,AddHom.coe_mk,H.nn hr,H.swap_in hr none .out,
    H.swap_in hr none (.axis _),H.torsion_radial,H.lower_connection hr,neg_neg,neg_zero,
    W,acceleration]

lemma move_in (x : Sph) (i : Idx) :
    L.move X (some i) .inward r x = (0,-(X.w i).atPoint r x,L.C X r x i) := by
  simp only [move,upper,LinearMap.coe_mk,AddHom.coe_mk,H.nn hr,H.swap_in hr (some i) .out,
    H.lower_connection hr,neg_neg,neg_zero,C]
  rfl

lemma move_ij (x : Sph) (i j : Idx) :
    L.move X (some i) (.axis j) r x =
      (L.incomingForm r x i j,(product X).outgoing r x i j,(product X).L r x i j) := by
  simp only [move,upper,LinearMap.coe_mk,AddHom.coe_mk,H.lower_incoming hr,H.swap_out hr,
    H.lower_outgoing hr,H.lower_angular hr,H.screen.lift_angular hr,neg_neg]

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
