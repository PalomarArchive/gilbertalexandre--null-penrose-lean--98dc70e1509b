module

public import NullPenrose.Uniformization.SachsCylinderPair
public import NullPenrose.Uniformization.BondiMixedConnection

/-!
# The lifted tangent plane of a luminosity section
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

def liftLinear (L : D.Foliation a) (r : ℝ) (x : Sph) : V3 →ₗ[ℝ] Event where
  toFun := L.lift r (pt x)
  map_add' := fun u v => by simp [lift]
  map_smul' := fun t v => by simp [lift]

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma axis_sum (x : Sph) (v : V3) :
    ∑ i, v i • L.frame (.axis i) (r,pt x) = L.lift r (pt x) (project (pt x) v) := by
  have h (u : V3) : L.lift r (pt x) u = L.liftLinear r x u := rfl
  simp only [H.joint.axis hr,h,← map_smul,← map_sum,Rest.Affine.Transport.Mixed.axes_sum]

lemma axis_zero (x : Sph) :
    ∑ i, pt x i • L.frame (.axis i) (r,pt x) = 0 := by
  rw [H.axis_sum hr,project_self]
  exact map_zero (L.liftLinear r x)

lemma in_plane {x : Sph} {b : Event} (ht : Tan (pt x) b)
    (hl : D.M.g (L.chart (r,pt x)) (L.frame .out (r,pt x)) b = 0)
    (hn : D.M.g (L.chart (r,pt x)) (L.frame .inward (r,pt x)) b = 0) :
    b = L.lift r (pt x) b.2.2 := by
  rw [H.out_form hr] at hl
  have he := (mul_eq_zero.mp hl).resolve_left (neg_ne_zero.mpr
    (L.increasing _ hr _ (pt_mem_S2 x)).ne')
  let t := b.1 - fderiv ℝ (L.time r) (pt x) b.2.2
  have hb : b = t • ell + L.lift r (pt x) b.2.2 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [ell,lift,t,he]
  have hq := L.orthogonal r hr _ (pt_mem_S2 x) b.2.2 ht
  have ha : D.M.g (L.chart (r,pt x)) (L.frame .inward (r,pt x)) (L.lift r (pt x) b.2.2) = 0 :=
    hq
  have hw : D.M.g (L.chart (r,pt x)) (L.frame .inward (r,pt x)) ell ≠ 0 := by
    intro hh
    have hp := H.pair hr x
    rw [D.M.symm,H.joint.out hr,map_smul,hh,smul_zero] at hp
    norm_num at hp
  rw [hb,map_add,ha,add_zero,map_smul,smul_eq_mul] at hn
  rwa [(mul_eq_zero.mp hn).resolve_right hw,zero_smul,zero_add] at hb

lemma decompose (x : Sph) {b : Event} (ht : Tan (pt x) b) :
    ∃ v : V3, pt x ⬝ᵥ v = 0 ∧
      b = -D.M.g (L.chart (r,pt x)) (L.frame .inward (r,pt x)) b • L.frame .out (r,pt x) +
          -D.M.g (L.chart (r,pt x)) (L.frame .out (r,pt x)) b • L.frame .inward (r,pt x) +
          ∑ i, v i • L.frame (.axis i) (r,pt x) := by
  let y := L.chart (r,pt x)
  let l := L.frame .out (r,pt x)
  let n := L.frame .inward (r,pt x)
  let c := -D.M.g y n b • l + -D.M.g y l b • n
  let u := b - c
  have h₁ : l.2.2 ⬝ᵥ pt x = 0 := H.joint.tangent hr x .out
  have h₂ : n.2.2 ⬝ᵥ pt x = 0 := H.joint.tangent hr x .inward
  have hu : u.2.2 ⬝ᵥ pt x = 0 := by
    change b.2.2 ⬝ᵥ pt x = 0 at ht
    simp [u,c,sub_dotProduct,add_dotProduct,smul_dotProduct,h₁,h₂,ht]
  have hv := (dotProduct_comm _ _).trans hu
  refine ⟨u.2.2,hv,?_⟩
  change b = c + _
  rw [H.axis_sum hr,project_eq hv,← H.in_plane hr (x := x) (b := u) hu]
  · exact (add_sub_cancel ..).symm
  · simp [u,c,y,l,n,H.out_null hr,H.pair hr]
  · rw [show u = b - c from rfl,map_sub]
    simp [c,y,l,n,in_null hr,D.M.symm _ (L.frame .inward _) (L.frame .out _),H.pair hr]

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
