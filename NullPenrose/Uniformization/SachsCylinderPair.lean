module

public import NullPenrose.Uniformization.SachsCylinderScreen

/-!
# Null and angular products of the physical cut frame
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

lemma pair (x : Sph) :
    D.M.g (L.chart (r,pt x)) (L.frame .out (r,pt x)) (L.frame .inward (r,pt x)) = -1 := by
  rw [D.M.symm,H.joint.out hr]
  exact L.pair r hr _ (pt_mem_S2 x)

lemma out_form (x : Sph) (b : Event) :
    D.M.g (L.chart (r,pt x)) (L.frame .out (r,pt x)) b = -L.speed r (pt x) * b.2.1 := by
  rw [H.joint.out hr,map_smul,smul_apply,smul_eq_mul,(L.split hr x).hl,mul_neg,neg_mul]

lemma N_time (x : Sph) :
    L.speed r (pt x) * (L.frame .inward (r,pt x)).2.1 = 1 := by
  have h := H.pair hr x
  rwa [H.out_form hr,neg_mul,neg_inj] at h

lemma out_null (x : Sph) :
    D.M.g (L.chart (r,pt x)) (L.frame .out (r,pt x)) (L.frame .out (r,pt x)) = 0 := by
  rw [H.out_form hr,H.joint.out hr]
  simp [ell]

omit H in
lemma in_null (L : D.Foliation a) (x : Sph) :
    D.M.g (L.chart (r,pt x)) (L.frame .inward (r,pt x)) (L.frame .inward (r,pt x)) = 0 :=
  L.null _ hr _ (pt_mem_S2 x)

lemma out_axis (x : Sph) (i : Idx) :
    D.M.g (L.chart (r,pt x)) (L.frame .out (r,pt x)) (L.frame (.axis i) (r,pt x)) = 0 := by
  rw [H.out_form hr,H.joint.axis hr]
  exact mul_zero _

lemma in_axis (x : Sph) (i : Idx) :
    D.M.g (L.chart (r,pt x)) (L.frame .inward (r,pt x)) (L.frame (.axis i) (r,pt x)) = 0 := by
  rw [H.joint.axis hr]
  exact L.orthogonal r hr _ (pt_mem_S2 x) _ ((dotProduct_comm _ _).trans (project_tan x _))

omit H in
lemma lift_pair (L : D.Foliation a) (x : Sph) (u v : V3) :
    D.M.g (L.chart (r,pt x)) (L.lift r (pt x) u) (L.lift r (pt x) v) = L.q r (pt x) u v := by
  have hl (u : V3) : L.lift r (pt x) u =
      (fderiv ℝ (L.time r) (pt x) u) • ell + horizontal u := by
    simp [lift,ell,horizontal]
  simp only [hl,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,(L.split hr x).hl,
    D.M.symm (L.chart (r,pt x)) (horizontal u) ell]
  simp [horizontal,ell,q,chart]

lemma angular (x : Sph) (i j : Idx) :
    D.M.g (L.chart (r,pt x)) (L.frame (.axis i) (r,pt x)) (L.frame (.axis j) (r,pt x)) =
      r ^ 2 * (X.g i j).atPoint r x := by
  rw [H.joint.axis hr,H.joint.axis hr,lift_pair hr,H.entry hr]

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
