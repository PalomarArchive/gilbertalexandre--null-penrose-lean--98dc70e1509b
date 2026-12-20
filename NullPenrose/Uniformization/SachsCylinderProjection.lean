module

public import NullPenrose.Uniformization.SachsCylinderLower

/-!
# Angular correction to a componentwise frame derivative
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

open Sachs.Metric (delta correction)

def diffFrame (A : Dir) (f : ℝ → Sph → Event) (r : ℝ) (x : Sph) : Event :=
  (Sachs.Metric.delta A (fun t y => (f t y).1) r x,
   Sachs.Metric.delta A (fun t y => (f t y).2.1) r x,
   fun i => Sachs.Metric.delta A (fun t y => (f t y).2.2 i) r x + correction A x (f r x).2.2 i)

lemma projection_rate (A : Dir) (hr : a < r) (x : Sph) {V : Vector}
    (hv : DifferentiableAt ℝ V (r,pt x))
    (ht : ∀ t > a, ∀ y : Sph, pt y ⬝ᵥ (V (t,pt y)).2.2 = 0) :
    projectEvent x (d (dir A) V (r,pt x)) = diffFrame A (fun t y => V (t,pt y)) r x := by
  let z := (r,pt x)
  have hg : DifferentiableAt ℝ (fun y : Base => y.2 ⬝ᵥ (V y).2.2) z := by
    unfold dotProduct
    exact DifferentiableAt.fun_sum fun i _ =>
      ((CK.coord i).differentiableAt.comp z differentiableAt_snd).mul
        ((CK.coord i).differentiableAt.comp z hv.snd.snd)
  have he := Jet.congr A hr x hg (differentiableAt_const (0:ℝ)) ht
  have hp := (hasDerivAt_dot (line_deriv (dir A) z).snd
    (Jet.diff (dir A) z hv).snd.snd).unique (Jet.diff (dir A) z hg)
  rw [he] at hp
  simp only [Function.comp_apply,line_zero] at hp
  have h₀ : pt x ⬝ᵥ (d (dir A) V z).2.2 = -((dir A z).2 ⬝ᵥ (V z).2.2) :=
    eq_neg_of_add_eq_zero_right (hp.trans (by simp [d]))
  have hf := Jet.diff (dir A) z hv
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (HasDerivAt.unique hf.fst (Jet.diff _ _ hv.fst)).trans (Jet.delta A r x hv.fst)
  · exact (HasDerivAt.unique hf.snd.fst (Jet.diff _ _ hv.snd.fst)).trans
      (Jet.delta A r x hv.snd.fst)
  funext i
  have hi : DifferentiableAt ℝ (fun t => (V t).2.2 i) z :=
    (CK.coord i).differentiableAt.comp z hv.snd.snd
  have hc := ((hasDerivAt_pi.mp hf.snd.snd i).unique (Jet.diff _ _ hi)).trans
    (Jet.delta A r x hi)
  change project (pt x) (d (dir A) V z).2.2 i = _ + _
  rw [project_apply,h₀,neg_smul,sub_neg_eq_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc]
  cases A with
  | none => simp [dir,correction]
  | some j =>
    have hm : (dir (some j) z).2 ⬝ᵥ (V z).2.2 = (V z).2.2 j := by
      change project (pt x) (basis j) ⬝ᵥ (V z).2.2 = _
      rw [project_symm,project_eq (ht r hr x),Sobolev.ContinuousGradient.coordinate_dot]
    rw [hm,mul_comm]
    rfl

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma move_rate (x : Sph) (A B : Dir) (C : Label) :
    projectEvent x (d (dir A) (L.extension X B C) (r,pt x)) =
      diffFrame A (L.move X B C) r x :=
  projection_rate A hr x
    ((H.joint.extension_cont X B C (z := (r,pt x))
      (H.radius hr).ne').differentiableAt one_ne_zero)
    (fun _ hs y => H.screen.lift_tangent hs y (fun i => L.lowerFrame B C (.axis i) _))

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
