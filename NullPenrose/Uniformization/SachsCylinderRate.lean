module

public import NullPenrose.Uniformization.SachsCylinderDual

/-!
# The product rule in lower-frame components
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

variable (A : Direction) (z : Base) {f : Vector} {g : Label → Base → ℝ}

lemma combine_diff (hf : DifferentiableAt ℝ f z)
    (hg : ∀ C, DifferentiableAt ℝ (g C) z) :
    DifferentiableAt ℝ (fun y => combine (f y) (fun i => g i y)) z :=
  ((hf.fst.mul (hg .out)).add (hf.snd.fst.mul (hg .inward))).add
    (DifferentiableAt.fun_sum (u := Finset.univ) fun i _ => (((CK.coord i).differentiableAt.comp z hf.snd.snd).mul
      (hg (.axis i))))

lemma combine_rate (hf : DifferentiableAt ℝ f z) (hg : ∀ C, DifferentiableAt ℝ (g C) z) :
    d A (fun y => combine (f y) (fun i => g i y)) z =
      combine (d A f z) (fun i => g i z) + combine (f z) (fun i => d A (g i) z) := by
  have hv := Jet.diff A z hf
  have hw (C : Label) := Jet.diff A z (hg C)
  have ht := ((HasDerivAt.mul hv.fst (hw .out)).add (HasDerivAt.mul hv.snd.fst (hw .inward))).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.mp hv.snd.snd i).mul (hw (.axis i)))
  refine (Jet.diff A z (combine_diff z hf hg)).unique (ht.congr_deriv ?_)
  simp only [Function.comp_apply,line_zero,combine,smul_eq_mul,Finset.sum_add_distrib]
  ring

def lowerFrame (L : D.Foliation a) (A : Dir) (B C : Label) :=
  symbol D.M L.chart (dir A) (L.frame B) (L.frame C)

def move (L : D.Foliation a) (X : Fields) (A : Dir) (B : Label) (r : ℝ) (x : Sph) :=
  upper X r x (fun i => L.lowerFrame A B i (r,pt x))

def extension (L : D.Foliation a) (X : Fields) (A : Dir) (B : Label) (z : Base) : Event :=
  (-L.lowerFrame A B .inward z,-L.lowerFrame A B .out z,
    fun i => ∑ j, (product X).qFull (z.1,0,z.2) i j * L.lowerFrame A B (.axis j) z)

lemma extension_eq (L : D.Foliation a) (X : Fields) (A : Dir) (B : Label) (r : ℝ) (x : Sph) :
    L.extension X A B (r,pt x) = L.move X A B r x := rfl

namespace Joint

variable (J : L.Joint)
include J

lemma gram_cont (B C : Label) : ContDiff ℝ 1 (L.gram B C) :=
  metric_cont _ (J.chart_two.of_le (by norm_num)) (J.frame_one B) (J.frame_one C)

lemma lower_cont (A : Dir) (B C : Label) : ContDiff ℝ 1 (L.lowerFrame A B C) :=
  symbol_cont _ (dir_cont A (by simp)) J.chart_two (J.frame_cont B) (J.frame_one C)

lemma extension_cont (X : Fields) (A : Dir) (B : Label) {z : Base} (hr : z.1 ≠ 0) :
    ContDiffAt ℝ 1 (L.extension X A B) z := by
  refine (J.lower_cont A B .inward).neg.contDiffAt.prodMk
    ((J.lower_cont A B .out).neg.contDiffAt.prodMk (contDiffAt_pi.mpr fun i =>
      ContDiffAt.sum fun j _ => ContDiffAt.mul ?_ (J.lower_cont A B (.axis j)).contDiffAt))
  exact (((product X).qFull_smooth (z := (z.1,0,z.2)) hr i j).of_le (m := 1) (by simp)).comp z
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))

end Joint

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
