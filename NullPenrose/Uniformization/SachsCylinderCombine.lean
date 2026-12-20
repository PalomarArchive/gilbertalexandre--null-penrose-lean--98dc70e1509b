module

public import NullPenrose.Uniformization.SachsCylinderIncoming

/-!
# Raising and evaluating lower-frame components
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

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def combine (v : Event) (A : Label → V) :=
  v.1 • A .out + v.2.1 • A .inward + ∑ i, v.2.2 i • A (.axis i)

lemma map_combine (f : V →ₗ[ℝ] W) (v : Event) (A : Label → V) :
    f (combine v A) = combine v (fun i => f (A i)) := by
  simp only [combine,map_add,map_smul,map_sum]

lemma combine_add (v : Event) (A B : Label → V) :
    combine v (fun i => A i + B i) = combine v A + combine v B := by
  simp only [combine,smul_add,Finset.sum_add_distrib]
  abel

lemma combine_apply (v : Event) (A : Label → Label → V) (B : Label) :
    combine v A B = combine v (fun i => A i B) := by
  simp only [combine,Pi.add_apply,Pi.smul_apply,Finset.sum_apply]

def upper (X : Fields) (r : ℝ) (x : Sph) : (Label → ℝ) →ₗ[ℝ] Event where
  toFun f := (-f .inward,-f .out,(product X).liftForm r x (fun i => f (.axis i)))
  map_add' := by
    intro f g
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [add_comm]
    · simp [add_comm]
    funext i
    simp only [Pi.add_apply,Prod.snd_add,Sachs.Metric.liftForm,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp
    funext i
    simp only [Pi.smul_apply,Prod.smul_snd,RingHom.id_apply,Sachs.Metric.liftForm,
      smul_eq_mul,mul_left_comm _ c,Finset.mul_sum]

lemma upper_combine (X : Fields) (r : ℝ) (x : Sph) (v : Event) (A : Label → Label → ℝ) :
    upper X r x (fun i => combine v (fun j => A j i)) =
      combine v (fun j => upper X r x (A j)) := by
  simp only [← combine_apply]
  exact map_combine _ _ _

lemma raised_eq (L : D.Foliation a) (X : Fields) (r : ℝ) (x : Sph) (f : Event → ℝ) :
    L.raised X r x f = upper X r x (fun j => f (L.frame j (r,pt x))) := rfl

lemma evaluate_eq (L : D.Foliation a) (r : ℝ) (x : Sph) (v : Event) :
    L.evaluate r x v = combine v (fun i => L.frame i (r,pt x)) := rfl

lemma map_evaluate (L : D.Foliation a) (r : ℝ) (x : Sph) (v : Event)
    {f : Event → ℝ} (hf : IsLinearMap ℝ f) :
    f (L.evaluate r x v) = combine v (fun i => f (L.frame i (r,pt x))) :=
  map_combine (⟨⟨f,hf.map_add⟩,hf.map_smul⟩ : Event →ₗ[ℝ] ℝ) v (fun i => L.frame i (r,pt x))

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
