module

public import NullPenrose.Uniformization.SachsCylinderRate

/-!
# The differentiated lower-frame symbols

The inner product of covariant derivatives cancels the term that
differentiates the last frame vector.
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

variable {x : Sph} {T : Tetrad} (ht : T.Valid D.M (L.chart (r,pt x)))

omit hr in
lemma gram_rate (A : Dir) (B C : Label) (z : Base) :
    d (dir A) (L.gram B C) z = L.lowerFrame A B C z + L.lowerFrame A C B z :=
  Jet.compatible D.M _ z (H.joint.chart_two.of_le (by norm_num))
    (H.joint.frame_one B) (H.joint.frame_one C)

lemma lower_eval (x : Sph) (B : Dir) (C E : Label) :
    L.lowerFrame B C E (r,pt x) =
      combine (L.move X B C r x) (fun i => L.row r x i E) := by
  obtain ⟨u,v,h⟩ := L.pair_exists hr x
  have hv := h.valid (L.split hr x)
  let g := D.M.g (L.chart (r,pt x)) (L.frame E (r,pt x))
  let p := form D.M L.chart (dir B) (L.frame C) (r,pt x)
  have hp : IsLinearMap ℝ p := form_linear ..
  have hg : IsLinearMap ℝ g := (D.M.g _ _).toLinearMap.isLinear
  have he := H.contract hr hv hp hg
  rw [Tetrad.contract_symm,hv.contract (H.joint.tangent hr x E) hp,
    map_evaluate _ _ _ _ hg] at he
  simp only [g,D.M.symm _ (L.frame E _)] at he
  exact he

include ht in
lemma lower_rate (A B : Dir) (C E : Label) :
    d (dir A) (L.lowerFrame B C E) (r,pt x) -
      T.contract (form D.M L.chart (dir B) (L.frame C) (r,pt x))
        (form D.M L.chart (dir A) (L.frame E) (r,pt x)) =
      combine (d (dir A) (L.extension X B C) (r,pt x)) (fun i => L.row r x i E) +
      combine (L.move X B C r x) (fun i => L.lowerFrame A i E (r,pt x)) := by
  have hf := (H.joint.extension_cont X B C (z := (r,pt x))
    (H.radius hr).ne').differentiableAt one_ne_zero
  have hg (i : Label) := (H.joint.gram_cont i E).differentiable one_ne_zero (r,pt x)
  have hp := form_linear D.M L.chart (dir B) (L.frame C) (r,pt x)
  have hq := form_linear D.M L.chart (dir A) (L.frame E) (r,pt x)
  rw [Jet.congr A hr x ((H.joint.lower_cont B C E).differentiable one_ne_zero _)
        (combine_diff _ hf hg) (fun _ hs y => H.lower_eval hs y B C E),
      combine_rate _ _ hf hg,H.contract hr ht hp hq,map_evaluate _ _ _ _ hq]
  simp only [H.gram_rate,combine_add,extension_eq]
  rw [← add_assoc]
  exact add_sub_cancel_right ..

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
