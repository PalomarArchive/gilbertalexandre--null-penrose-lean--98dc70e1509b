module

public import NullPenrose.Uniformization.SachsCylinderUpper

/-!
# Incoming expansion as an inverse screen trace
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

def incomingPair (L : D.Foliation a) (r : ℝ) (x : Sph) (u v : Event) :=
  D.M.g (L.point r (pt x)) (fderiv ℝ (L.N r) (pt x) u.2.2) (L.liftLinear r x v.2.2) +
    D.M.K (L.point r (pt x)) (L.liftLinear r x u.2.2) (L.N r (pt x))
      (L.liftLinear r x v.2.2)

lemma incoming_first (L : D.Foliation a) (r : ℝ) (x : Sph) (v : Event) :
    IsLinearMap ℝ (fun u => L.incomingPair r x u v) := by
  constructor
  · intro a b
    simp only [incomingPair,Gaussian.Raw.K,Gaussian.Raw.d,Prod.snd_add,map_add,add_apply]
    ring
  · intro t a
    simp only [incomingPair,Gaussian.Raw.K,Gaussian.Raw.d,Prod.smul_snd,
      map_smul,smul_apply,smul_eq_mul]
    ring

lemma incoming_last (L : D.Foliation a) (r : ℝ) (x : Sph) (u : Event) :
    IsLinearMap ℝ (L.incomingPair r x u) := by
  constructor
  · intro a b
    simp only [incomingPair,Gaussian.Raw.K,Gaussian.Raw.d,Prod.snd_add,map_add,add_apply]
    ring
  · intro t a
    simp only [incomingPair,Gaussian.Raw.K,Gaussian.Raw.d,Prod.smul_snd,
      map_smul,smul_apply,smul_eq_mul]
    ring

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma incoming_components (x : Sph) (i j : Idx) :
    L.incomingPair r x (L.frame (.axis i) (r,pt x)) (L.frame (.axis j) (r,pt x)) =
      L.incomingForm r x i j := by
  rw [incomingForm,lowerFrame,symbol,Jet.form,Jet.lower,Jet.angular i r (pt x)
    ((H.joint.frame_one .inward).differentiable one_ne_zero _),
    show d (dir (some i)) L.chart = L.frame (.axis i) from rfl,
    H.joint.axis hr,H.joint.axis hr]
  rfl

lemma C_trace (x : Sph) :
    ∑ i, L.C X r x i i = X.pressure.atPoint r x := by
  obtain ⟨u,v,h⟩ := L.pair_exists hr x
  have ht := H.trace hr (h.valid (L.split hr x)) (L.incoming_first r x) (L.incoming_last r x)
  have hl (b : Event) : L.incomingPair r x (L.frame .out (r,pt x)) b = 0 := by
    rw [H.joint.out hr]
    simp [incomingPair,ell,Gaussian.Raw.K,Gaussian.Raw.d]
  have hr' (b : Event) : L.incomingPair r x b (L.frame .out (r,pt x)) = 0 := by
    rw [H.joint.out hr]
    simp [incomingPair,ell,Gaussian.Raw.K,Gaussian.Raw.d]
  simp only [hl,hr',H.incoming_components hr,neg_zero,sub_zero,zero_add] at ht
  rw [← H.pressure r hr x u v h]
  refine ht.symm.trans ?_
  have he : L.incomingPair r x ell other = 0 := by
    simp [incomingPair,ell,Gaussian.Raw.K,Gaussian.Raw.d]
  have hg : L.incomingPair r x other ell = 0 := by
    simp [incomingPair,ell,Gaussian.Raw.K,Gaussian.Raw.d]
  rw [Tetrad.trace,Tetrad.standard,he,hg,sub_zero,sub_zero]
  rfl

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
