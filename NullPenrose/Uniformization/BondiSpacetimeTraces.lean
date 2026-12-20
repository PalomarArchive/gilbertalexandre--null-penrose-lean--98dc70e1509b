module

public import NullPenrose.Uniformization.SachsBondi

/-!
# Smooth representatives of the curvature contractions

Extend the null-frame traces to functions of the ambient event.
Differentiate before restriction, using the projected angular axes.
Only values and jets on the embedded sphere enter the result.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff

namespace Sachs
namespace Metric
namespace Canonical


open AngularFrame (D D_trace)
variable {M : Metric} {a r : ℝ} {z : Event}


def axis (A : Dir) (z : Event) : Event :=
  match A with
  | none => ell
  | some i => angular (project z.2.2 (basis i))

lemma axis_smooth (A : Dir) : ContDiff ℝ ∞ (axis A) := by
  cases A with
  | none => exact contDiff_const
  | some i =>
    change ContDiff ℝ ∞ (fun z : Event => angular (project z.2.2 (basis i)))
    simp only [angular,project_apply,Sobolev.ContinuousGradient.coordinate_dot]
    fun_prop

def directional (A : Dir) (F : Event → ℝ) (z : Event) := fderiv ℝ F z (axis A z)

lemma directional_smooth (A : Dir) {F : Event → ℝ} (hF : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (directional A F) z :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply (axis_smooth A).contDiffAt

lemma directional_eq (A : Dir) (x : Sph) {F : Event → ℝ}
    (hF : ContDiffAt ℝ ∞ F (point r x)) :
    directional A F (point r x) = delta A (fun t y => F (point t y)) r x := by
  have hd := hF.differentiableAt (by simp)
  cases A with
  | none =>
    have hg : HasDerivAt (fun t => point t x) ell r :=
      (hasDerivAt_id' r).prodMk (hasDerivAt_const _ _)
    exact (hd.hasFDerivAt.comp_hasDerivAt r hg).deriv.symm
  | some i =>
    let g (v : V3) : Event := (r,0,v)
    have hg : HasFDerivAt g
        ((0 : V3 →L[ℝ] ℝ).prod ((0 : V3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V3))) (pt x) :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    have ht := hd.hasFDerivAt.comp (pt x) hg
    change _ = D i (fun y => (F ∘ g) (pt y)) x
    rw [D_trace i x ht.differentiableAt,ht.fderiv]
    rfl


def rotation (A : Dir) (z : Event) (v : V3) (l : Idx) : ℝ :=
  match A with
  | none => 0
  | some i => z.2.2 l * v i

def nabla (M : Metric) (A : Dir) (F : Event → Event) (z : Event) : Event :=
  let v := F z
  let L := M.ambientMove A .out z
  let N := M.ambientMove A .inward z
  let T := fun i => M.ambientMove A (.axis i) z
  (directional A (fun q => (F q).1) z + v.1 * L.1 + v.2.1 * N.1 + ∑ i, v.2.2 i * (T i).1,
   directional A (fun q => (F q).2.1) z + v.1 * L.2.1 + v.2.1 * N.2.1 + ∑ i, v.2.2 i * (T i).2.1,
   fun l => directional A (fun q => (F q).2.2 l) z + rotation A z v.2.2 l +
      v.1 * L.2.2 l + v.2.1 * N.2.2 l + ∑ i, v.2.2 i * (T i).2.2 l)

def bracket (M : Metric) (A B : Dir) (C : Label) (z : Event) : Event :=
  match A, B with
  | some i, some j =>
    z.2.2 i • M.ambientMove (some j) C z - z.2.2 j • M.ambientMove (some i) C z
  | _, _ => 0

def riemann (M : Metric) (A B : Dir) (C : Label) (z : Event) :=
  nabla M A (M.ambientMove B C) z - nabla M B (M.ambientMove A C) z - bracket M A B C z


lemma correction_smooth (A : Dir) {F : Event → Event} (hF : ContDiffAt ℝ ∞ F z) (l : Idx) :
    ContDiffAt ℝ ∞ (fun y => rotation A y (F y).2.2 l) z := by
  cases A with
  | none => exact contDiffAt_const
  | some i => exact (contDiffAt_pi.mp contDiffAt_snd.snd l).mul (contDiffAt_pi.mp hF.snd.snd i)

lemma nabla_smooth (h : M.Valid z) (A : Dir) {F : Event → Event} (hF : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (nabla M A F) z := by
  have hv := ambientMove_smooth h A
  have hw (i : Idx) := contDiffAt_pi.mp hF.snd.snd i
  apply ContDiffAt.prodMk
  · exact (((directional_smooth A hF.fst).add (hF.fst.mul (hv .out).fst)).add
      (hF.snd.fst.mul (hv .inward).fst)).add (ContDiffAt.sum fun i _ =>
        (hw i).mul (hv (.axis i)).fst)
  apply ContDiffAt.prodMk
  · exact (((directional_smooth A hF.snd.fst).add (hF.fst.mul (hv .out).snd.fst)).add
      (hF.snd.fst.mul (hv .inward).snd.fst)).add (ContDiffAt.sum fun i _ =>
        (hw i).mul (hv (.axis i)).snd.fst)
  apply contDiffAt_pi.mpr
  intro l
  have ht (B) := contDiffAt_pi.mp (hv B).snd.snd l
  exact ((((directional_smooth A (hw l)).add (correction_smooth A hF l)).add
    (hF.fst.mul (ht .out))).add (hF.snd.fst.mul (ht .inward))).add
      (ContDiffAt.sum fun i _ => (hw i).mul (ht (.axis i)))

lemma bracket_smooth (h : M.Valid z) (A B : Dir) (C : Label) :
    ContDiffAt ℝ ∞ (bracket M A B C) z := by
  cases A with
  | none => exact contDiffAt_const
  | some i =>
    cases B with
    | none => exact contDiffAt_const
    | some j =>
      have hh (k) := contDiffAt_pi.mp (show ContDiffAt ℝ ∞ (fun y : Event => y.2.2) z from
        contDiffAt_snd.snd) k
      exact ((hh i).smul (ambientMove_smooth h (some j) C)).sub
        ((hh j).smul (ambientMove_smooth h (some i) C))

lemma riemann_smooth (h : M.Valid z) (A B : Dir) (C : Label) :
    ContDiffAt ℝ ∞ (riemann M A B C) z :=
  ((nabla_smooth h A (ambientMove_smooth h B C)).sub
    (nabla_smooth h B (ambientMove_smooth h A C))).sub (bracket_smooth h A B C)


variable {x : Sph}

lemma nabla_eq (h : M.Valid (point r x)) (A B : Dir) (C : Label) :
    nabla M A (M.ambientMove B C) (point r x) = M.nabla A (M.move B C) r x := by
  have hv := ambientMove_smooth h B C
  have hw (l : Idx) := directional_eq A x (contDiffAt_pi.mp hv.snd.snd l)
  have ht (v : V3) (i : Idx) :
      rotation A (point r x) v i = correction A x v i := by cases A <;> rfl
  simp only [nabla,Metric.nabla,directional_eq A x hv.fst,directional_eq A x hv.snd.fst,
    hw,ht,ambientMove_eq]

lemma riemann_eq (h : M.Valid (point r x)) (A B : Dir) (C : Label) :
    riemann M A B C (point r x) = M.R A B C r x := by
  have hb : bracket M A B C (point r x) = M.bracket A B C r x := by
    cases A <;> cases B <;> simp only [bracket,Metric.bracket,ambientMove_eq]
    rfl
  rw [riemann,R,nabla_eq h,nabla_eq h,hb]

def ricciLL (M : Metric) (z : Event) :=
  ∑ i, (riemann M (some i) none .out z).2.2 i

def ricciLA (M : Metric) (i : Idx) (z : Event) :=
  (∑ j, (riemann M (some j) (some i) .out z).2.2 j) + (riemann M none (some i) .out z).1

def einsteinLN (M : Metric) (z : Event) :=
  (∑ i, (riemann M none (some i) .inward z).2.2 i) +
    (∑ j, ∑ k, M.qFull z j k * ∑ i, (riemann M (some i) (some j) (.axis k) z).2.2 i) / 2

def connection (M : Metric) (i : Idx) (z : Event) :=
  -M.K z (M.frame (.axis i) z) ell (M.n z)

def pressure (M : Metric) (z : Event) :=
  ∑ i, ∑ j, M.qFull z i j *
    (-M.K z (M.frame (.axis i) z) (M.frame (.axis j) z) (M.n z))

lemma ricciLL_smooth (h : M.Valid z) : ContDiffAt ℝ ∞ (ricciLL M) z :=
  ContDiffAt.sum fun i _ => contDiffAt_pi.mp (riemann_smooth h (some i) none .out).snd.snd i

lemma ricciLA_smooth (h : M.Valid z) (i : Idx) : ContDiffAt ℝ ∞ (ricciLA M i) z :=
  (ContDiffAt.sum fun j _ => contDiffAt_pi.mp
    (riemann_smooth h (some j) (some i) .out).snd.snd j).add (riemann_smooth h none (some i) .out).fst

lemma einsteinLN_smooth (h : M.Valid z) : ContDiffAt ℝ ∞ (einsteinLN M) z :=
  (ContDiffAt.sum fun i _ => contDiffAt_pi.mp (riemann_smooth h none (some i) .inward).snd.snd i).add
    ((ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
      (M.qFull_smooth h.radius.ne' j k).mul (ContDiffAt.sum fun i _ =>
        contDiffAt_pi.mp (riemann_smooth h (some i) (some j) (.axis k)).snd.snd i)).div_const _)

lemma connection_smooth (h : M.Valid z) (i : Idx) : ContDiffAt ℝ ∞ (connection M i) z :=
  (M.K_smooth h.radius.ne' (frame_smooth h (.axis i)) (frame_smooth h .out)
    (frame_smooth h .inward)).neg

lemma pressure_smooth (h : M.Valid z) : ContDiffAt ℝ ∞ (pressure M) z :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (M.qFull_smooth h.radius.ne' i j).mul
      (M.K_smooth h.radius.ne' (frame_smooth h (.axis i)) (frame_smooth h (.axis j))
        (frame_smooth h .inward)).neg

lemma ricciLL_eq (h : M.Valid (point r x)) :
    ricciLL M (point r x) = M.ricciLL r x := by
  simp only [ricciLL,riemann_eq h,Metric.ricciLL]

lemma ricciLA_eq (h : M.Valid (point r x)) (i : Idx) :
    ricciLA M i (point r x) = M.ricciLA r x i := by
  simp only [ricciLA,riemann_eq h,Metric.ricciLA]

lemma einsteinLN_eq (h : M.Valid (point r x)) :
    einsteinLN M (point r x) = M.einsteinLN r x := by
  simp only [einsteinLN,riemann_eq h]
  rfl

lemma pressure_eq (M : Metric) (r : ℝ) (x : Sph) :
    pressure M (point r x) = M.pressure r x := by
  simp only [pressure,qFull,div_mul_eq_mul_div,←Finset.sum_div]
  rfl

end Canonical
end Metric
end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
