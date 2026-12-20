module

public import NullPenrose.Uniformization.SachsTrace
public import NullPenrose.Uniformization.SobolevFrameCalculus

/-!
# Regularity of the full induced connection

Every covariant derivative entering the curvature calculation is
computed on a smooth function. We establish this on the product
collar before restricting the coefficients to the null sheet.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


namespace Sachs


namespace Metric


variable (M : Metric) {z : Event}

lemma total_smooth (a b : Event) (hr : z.1 ≠ 0) :
    ContDiffAt ℝ ∞ M.total (z,a,b) := by
  have hp (w : Event × Event × Event → Event) (hw : ContDiff ℝ ∞ w) (i : Idx) :
      ContDiff ℝ ∞ (fun y => M.screenPart y.1 (w y) i) := by
    have hu : ContDiff ℝ ∞ (M.U i).val := (M.U i).smooth
    change ContDiff ℝ ∞ (fun y => (w y).2.2 i - (w y).2.1 * (M.U i).val y.1)
    fun_prop
  have h₁ := hp (fun y => y.2.1) (by fun_prop)
  have h₂ := hp (fun y => y.2.2) (by fun_prop)
  have hh (i j : Idx) : ContDiff ℝ ∞ (M.h i j).val :=
    (M.h i j).smooth
  have hq : ContDiff ℝ ∞ M.Q.val := M.Q.smooth
  have hv : ContDiff ℝ ∞ M.V.val := M.V.smooth
  unfold total g hForm
  fun_prop (disch := exact hr)

lemma frame_smooth {M : Metric} {z : Event} (h : M.Valid z) (A : Label) :
    ContDiffAt ℝ ∞ (M.frame A) z := by
  cases A with
  | out => exact contDiffAt_const
  | inward =>
    have hq : ContDiff ℝ ∞ M.Q.val := M.Q.smooth
    have hu (i : Idx) : ContDiff ℝ ∞ (M.U i).val := (M.U i).smooth
    have hv : ContDiff ℝ ∞ M.V.val := M.V.smooth
    change ContDiffAt ℝ ∞ M.n z
    unfold n N shift
    fun_prop (disch := first | exact h.lapse.ne' | exact mul_ne_zero two_ne_zero h.radius.ne')
  | axis i =>
    simp only [frame,angular,project_apply,Sobolev.ContinuousGradient.coordinate_dot]
    fun_prop


lemma dg_smooth (hr : z.1 ≠ 0) {A B C : Event → Event}
    (ha : ContDiffAt ℝ ∞ A z) (hb : ContDiffAt ℝ ∞ B z) (hc : ContDiffAt ℝ ∞ C z) :
    ContDiffAt ℝ ∞ (fun y => M.dg y (A y) (B y) (C y)) z := by
  have hd := ((M.total_smooth (B z) (C z) hr).fderiv_right
    (m := ∞) (by simp)).comp z (contDiffAt_id.prodMk (hb.prodMk hc))
  have hh := hd.clm_apply (ha.prodMk (contDiffAt_const (c := ((0:Event),(0:Event)))))
  apply hh.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually_ne hr] with y hy
  exact (M.total_arg _ _ _ hy).symm

lemma K_smooth (hr : z.1 ≠ 0) {A B C : Event → Event}
    (ha : ContDiffAt ℝ ∞ A z) (hb : ContDiffAt ℝ ∞ B z) (hc : ContDiffAt ℝ ∞ C z) :
    ContDiffAt ℝ ∞ (fun y => M.K y (A y) (B y) (C y)) z :=
  (((M.dg_smooth hr ha hb hc).add (M.dg_smooth hr hb ha hc)).sub
    (M.dg_smooth hr hc ha hb)).div_const _

lemma lowered_smooth {M : Metric} (h : M.Valid z) (A B C : Label) :
    ContDiffAt ℝ ∞ (fun y => M.lowered y (M.frame A y) B C) z := by
  have ha := frame_smooth h A
  have hb := frame_smooth h B
  have hc := frame_smooth h C
  have hd := (hb.fderiv_right (m := ∞) (by simp)).clm_apply ha
  have hg := (M.total_smooth (fderiv ℝ (M.frame B) z (M.frame A z)) (M.frame C z) h.radius.ne').comp z
      (contDiffAt_id.prodMk (hd.prodMk hc))
  exact (M.K_smooth h.radius.ne' ha hb hc).add hg

def location : Dir → Label
  | none => .out
  | some i => .axis i

def qFull (z : Event) (i j : Idx) :=
  ((∑ k, (M.h k k).val z) * sphere i j z.2.2 - (M.h i j).val z) / z.1 ^ 2

def ambientMove (A : Dir) (B : Label) (z : Event) : Event :=
  let L := M.lowered z (M.frame (location A) z) B
  (-L .inward,-L .out,fun i => ∑ j, M.qFull z i j * L (.axis j))

lemma ambientMove_eq (A : Dir) (B : Label) (r : ℝ) (x : Sph) :
    M.ambientMove A B (point r x) = M.move A B r x := by
  cases A <;> rfl

lemma qFull_smooth (hr : z.1 ≠ 0) (i j : Idx) :
    ContDiffAt ℝ ∞ (fun y => M.qFull y i j) z := by
  have hh (k l : Idx) := (M.h k l).smooth
  unfold qFull sphere
  fun_prop (disch := exact pow_ne_zero 2 hr)

lemma ambientMove_smooth {M : Metric} (h : M.Valid z) (A : Dir) (B : Label) :
    ContDiffAt ℝ ∞ (M.ambientMove A B) z := by
  have hl := lowered_smooth h (location A) B
  exact (hl .inward).neg.prodMk ((hl .out).neg.prodMk (contDiffAt_pi.mpr fun i =>
    ContDiffAt.sum fun j _ => (M.qFull_smooth h.radius.ne' i j).mul (hl (.axis j))))

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

theorem move_radial (A : Dir) (B : Label) (x : Sph) :
    ContDiffAt ℝ ∞ (fun t => M.move A B t x) r := by
  simp only [← ambientMove_eq]
  exact (ambientMove_smooth (h.cut hr x) A B).comp r (contDiffAt_id.prodMk contDiffAt_const)

theorem move_angular (A : Dir) (B : Label) : AngularFrame.Smooth 1 (M.move A B r) := by
  intro x
  have hd := ((ambientMove_smooth (h.cut hr x) A B).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ∞))
  have ha : ContDiffAt ℝ 1 (fun y => point r (pole y)) (pt x) :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk (AngularFrame.smooth_pt 1 x))
  have he : M.move A B r ∘ pole = M.ambientMove A B ∘ (fun y => point r (pole y)) :=
    funext fun y => (M.ambientMove_eq A B r (pole y)).symm
  rw [he]
  have hh : ContDiffAt ℝ 1 (M.ambientMove A B) (point r (pole (pt x))) := by
    rw [pole_pt]; exact hd
  have hcomp := hh.comp (pt x) (f := fun y => point r (pole y)) ha
  exact hcomp

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
