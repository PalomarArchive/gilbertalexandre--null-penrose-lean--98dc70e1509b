module

public import NullPenrose.Uniformization.SachsPressure

/-!
# The product rule for the spacetime metric

The two vector arguments can vary along a curve in the sheet.
Differentiating all three arguments gives the metric compatibility
identity for the lower Christoffel symbol in the moving null frame.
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

def total (y : Event × Event × Event) := M.g y.1 y.2.1 y.2.2

lemma total_diff (a b : Event) (hr : z.1 ≠ 0) :
    DifferentiableAt ℝ M.total (z,a,b) := by
  have hp (w : Event × Event × Event → Event) (hw : Differentiable ℝ w) (i : Idx) :
      Differentiable ℝ (fun y => M.screenPart y.1 (w y) i) := by
    have hu : Differentiable ℝ (M.U i).val := (M.U i).smooth.differentiable (by simp)
    change Differentiable ℝ (fun y => (w y).2.2 i - (w y).2.1 * (M.U i).val y.1)
    fun_prop
  have h₁ := hp (fun y => y.2.1) (by fun_prop)
  have h₂ := hp (fun y => y.2.2) (by fun_prop)
  have hh (i j : Idx) : Differentiable ℝ (M.h i j).val :=
    (M.h i j).smooth.differentiable (by simp)
  have hq : Differentiable ℝ M.Q.val := M.Q.smooth.differentiable (by simp)
  have hv : Differentiable ℝ M.V.val := M.V.smooth.differentiable (by simp)
  unfold total g hForm
  fun_prop (disch := exact hr)

lemma total_arg (a b v : Event) (hr : z.1 ≠ 0) :
    fderiv ℝ M.total (z,a,b) (v,0,0) = M.dg z v a b := by
  have h : HasDerivAt (fun t => (line z v t,a,b)) (v,0,0) 0 :=
    (line_deriv z v).prodMk ((hasDerivAt_const (0:ℝ) a).prodMk (hasDerivAt_const _ b))
  exact (((M.total_diff a b hr).hasFDerivAt.comp_hasDerivAt_of_eq 0 h
    (by rw [line_zero])).unique (M.dg_deriv hr v a b))

lemma total_left (a b v : Event) (hr : z.1 ≠ 0) :
    fderiv ℝ M.total (z,a,b) (0,v,0) = M.g z v b := by
  have h : HasDerivAt (fun t => (z,line a v t,b)) (0,v,0) 0 :=
    (hasDerivAt_const (0:ℝ) z).prodMk ((line_deriv a v).prodMk (hasDerivAt_const _ b))
  apply ((M.total_diff a b hr).hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by rw [line_zero])).unique
  simp only [Function.comp_def,total,line,g_add,g_smul]
  exact (((hasDerivAt_id' (0:ℝ)).mul_const (M.g z v b)).const_add _).congr_deriv (one_mul _)

lemma total_right (a b v : Event) (hr : z.1 ≠ 0) :
    fderiv ℝ M.total (z,a,b) (0,0,v) = M.g z a v := by
  have h : HasDerivAt (fun t => (z,a,line b v t)) (0,0,v) 0 :=
    (hasDerivAt_const (0:ℝ) z).prodMk ((hasDerivAt_const _ a).prodMk (line_deriv b v))
  apply ((M.total_diff a b hr).hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by rw [line_zero])).unique
  simp only [Function.comp_def,total,line,g_add',g_smul']
  exact (((hasDerivAt_id' (0:ℝ)).mul_const (M.g z a v)).const_add _).congr_deriv (one_mul _)

lemma total_derivative (a b v u w : Event) (hr : z.1 ≠ 0) :
    fderiv ℝ M.total (z,a,b) (v,u,w) = M.dg z v a b + M.g z u b + M.g z a w := by
  rw [show (v,u,w) = (v,0,0) + (0,u,0) + (0,0,w) by simp,
    map_add,map_add,total_arg _ _ _ _ hr,total_left _ _ _ _ hr,total_right _ _ _ _ hr]

def lowerD (z v : Event) (A B : Event → Event) :=
  M.K z v (A z) (B z) + M.g z (fderiv ℝ A z v) (B z)

namespace Regular

variable {M : Metric} {a r : ℝ} {x : Sph} {v : Event} {A B : Event → Event}
  (h : M.Regular a) (hr : a < r) (hv : tangent (point r x) v)
include h hr hv

theorem metric_deriv (ha : DifferentiableAt ℝ A (point r x))
    (hb : DifferentiableAt ℝ B (point r x)) :
    HasDerivAt (fun t => M.g (curve (point r x) v t)
        (A (curve (point r x) v t)) (B (curve (point r x) v t)))
      (M.lowerD (point r x) v A B + M.lowerD (point r x) v B A) 0 := by
  let z := point r x
  have hh := (h.cut hr x).radius.ne'
  have hd := (curve_deriv hv).prodMk
    ((ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 (curve_deriv hv) (curve_zero r x v).symm).prodMk
     (hb.hasFDerivAt.comp_hasDerivAt_of_eq 0 (curve_deriv hv) (curve_zero r x v).symm))
  have h₁ := (M.total_diff (A z) (B z) hh).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (by simp only [z,curve_zero,Function.comp_apply])
  refine h₁.congr_deriv ?_
  rw [M.total_derivative _ _ _ _ _ hh,← h.K_metric hr hv,
    (h.cut hr x).symm (A z) (fderiv ℝ B _ v)]
  unfold lowerD z
  ring

theorem lowerD_const {c : ℝ} (ha : DifferentiableAt ℝ A (point r x))
    (hb : DifferentiableAt ℝ B (point r x))
    (he : ∀ z, M.Valid z → M.g z (A z) (B z) = c) :
    M.lowerD (point r x) v A B + M.lowerD (point r x) v B A = 0 :=
  (h.metric_deriv hr hv ha hb).unique ((hasDerivAt_const _ c).congr_of_eventuallyEq
    ((h.curve_valid hr hv).mono fun _ ht => he _ ht))

end Regular

inductive Label where
  | out
  | inward
  | axis (i : Idx)

def frame : Label → Event → Event
  | .out => fun _ => ell
  | .inward => M.n
  | .axis i => fun y => angular (project y.2.2 (basis i))

lemma frame_screen (r : ℝ) (x : Sph) (i : Idx) :
    M.frame (.axis i) (point r x) = screen x i := rfl

lemma frame_diff {M : Metric} {z : Event} (h : M.Valid z) (A : Label) :
    DifferentiableAt ℝ (M.frame A) z := by
  cases A with
  | out => exact differentiableAt_const _
  | inward =>
    have hq : Differentiable ℝ M.Q.val := M.Q.smooth.differentiable (by simp)
    have hu (i : Idx) : Differentiable ℝ (M.U i).val := (M.U i).smooth.differentiable (by simp)
    have hv : Differentiable ℝ M.V.val := M.V.smooth.differentiable (by simp)
    change DifferentiableAt ℝ M.n z
    unfold n N shift
    fun_prop (disch := first | exact h.lapse.ne' | exact mul_ne_zero two_ne_zero h.radius.ne')
  | axis i =>
    simp only [frame,angular,project_apply,Sobolev.ContinuousGradient.coordinate_dot]
    fun_prop

lemma frame_axis_deriv {M : Metric} {z : Event} (h : M.Valid z) (i : Idx) (v : Event) :
    fderiv ℝ (M.frame (.axis i)) z v =
      (-(v.2.2 i)) • angular z.2.2 + (-(z.2.2 i)) • angular v.2.2 := by
  have hd := (frame_diff h (.axis i)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv z v)
    (line_zero z v).symm
  have ha : HasDerivAt (fun t => (line z v t).2.2) v.2.2 0 := (line_deriv z v).snd.snd
  have hb := ((hasDerivAt_pi.mp ha i).smul ha).const_sub (basis i)
  simp only [line_zero] at hb
  apply hd.unique
  simp only [Function.comp_def,frame,angular,project_apply,Sobolev.ContinuousGradient.coordinate_dot]
  exact ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk hb)).congr_deriv (by
      simp [add_comm])

def lowered (z v : Event) (A B : Label) := M.lowerD z v (M.frame A) (M.frame B)

lemma lowered_out (z v : Event) (B : Label) :
    M.lowered z v .out B = M.K z v ell (M.frame B z) := by
  rw [lowered,lowerD,frame,(hasFDerivAt_const ell z (𝕜 := ℝ)).fderiv,zero_apply]
  have h₀ : M.g z 0 (M.frame B z) = 0 := by
    simpa using M.g_smul z 0 (M.frame B z) 0
  rw [h₀,add_zero]

lemma lowered_axis {M : Metric} {z : Event} (h : M.Valid z) (v : Event) (i : Idx) (B : Label) :
    M.lowered z v (.axis i) B =
      M.K z v (M.frame (.axis i) z) (M.frame B z) -
        z.2.2 i * M.g z (angular v.2.2) (M.frame B z) := by
  rw [lowered,lowerD,frame_axis_deriv h,g_add,g_smul,g_smul,h.kernel,mul_zero,zero_add]
  ring

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
