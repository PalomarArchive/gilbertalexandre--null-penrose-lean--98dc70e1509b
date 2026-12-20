module

public import NullPenrose.Uniformization.SachsCylinderCombine

/-!
# Raising the physical Gram matrix

The mixed product of inverse and metric is the identity on the null
pair and the orthogonal projection on the angular coefficients.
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

def gram (L : D.Foliation a) (B C : Label) (z : Base) :=
  D.M.g (L.chart z) (L.frame B z) (L.frame C z)

def row (L : D.Foliation a) (r : ℝ) (x : Sph) (B C : Label) :=
  L.gram B C (r,pt x)

def projectEvent (x : Sph) (u : Event) : Event := (u.1,u.2.1,project (pt x) u.2.2)

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma upper_out (x : Sph) : upper X r x (L.row r x .out) = (1,0,0) := by
  simp [upper,row,gram,H.pair hr,H.out_null hr,H.out_axis hr]
  funext i
  simp [Sachs.Metric.liftForm]

lemma upper_in (x : Sph) : upper X r x (L.row r x .inward) = (0,1,0) := by
  simp [upper,row,gram,in_null hr,D.M.symm _ (L.frame .inward _) (L.frame .out _),
    H.pair hr,H.in_axis hr]
  funext i
  simp [Sachs.Metric.liftForm]

lemma upper_axis (x : Sph) (i : Idx) :
    upper X r x (L.row r x (.axis i)) = (0,0,project (pt x) (basis i)) := by
  simp only [upper,LinearMap.coe_mk,AddHom.coe_mk,row,gram,
    D.M.symm _ (L.frame (.axis i) _) (L.frame .out _),
    D.M.symm _ (L.frame (.axis i) _) (L.frame .inward _),H.out_axis hr,H.in_axis hr,
    H.angular hr,neg_zero]
  exact congrArg (fun v : V3 => ((0:ℝ),(0:ℝ),v)) (funext fun k =>
    (H.qInv_pair hr x k i).trans (Sachs.Metric.projection_eq x i k).symm)

lemma upper_metric (x : Sph) (v : Event) :
    upper X r x (fun j => combine v (fun i => L.row r x i j)) = projectEvent x v := by
  rw [upper_combine,combine]
  simp only [H.upper_out hr,H.upper_in hr,H.upper_axis hr,Prod.smul_mk,Prod.mk_add_mk,
    smul_zero,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
  let J : V3 →ₗ[ℝ] Event := ⟨⟨horizontal,horizontal_add⟩,fun t v => horizontal_smul v t⟩
  change (v.1,v.2.1,(0:V3)) + (∑ i, J (v.2.2 i • project (pt x) (basis i))) = _
  simp only [← map_sum,← map_smul,Rest.Affine.Transport.Mixed.axes_sum]
  simp only [J,LinearMap.coe_mk,AddHom.coe_mk,horizontal,projectEvent,Prod.mk_add_mk,
    add_zero,zero_add]

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
