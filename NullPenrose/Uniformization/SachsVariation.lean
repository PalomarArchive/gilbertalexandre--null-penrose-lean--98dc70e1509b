module

public import NullPenrose.Uniformization.SachsLorentz

/-!
# First variation of the luminosity area

The derivative is taken along a curve lying in the product of the
two coordinate lines and the sphere. Both the transverse and the
outgoing null directions are included. The normal-normal derivative
of the degenerate angular extension drops out of the inverse trace.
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


def curve (z v : Event) (t : ℝ) : Event :=
  (z.1 + t * v.1, z.2.1 + t * v.2.1, CK.radial (z.2.2 + t • v.2.2))

lemma curve_zero (r : ℝ) (x : Sph) (v : Event) :
    curve (point r x) v 0 = point r x := by simp [curve,point]

lemma curve_deriv {r : ℝ} {x : Sph} {v : Event} (hv : tangent (point r x) v) :
    HasDerivAt (curve (point r x) v) v 0 := by
  have he : HasDerivAt (fun t : ℝ => pt x + t • v.2.2) v.2.2 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const v.2.2).const_add _).congr_deriv (one_smul ℝ _)
  have hd := ((CK.radial_smooth (v := pt x) (sph_ne_zero x)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 he (by simp)
  rw [CK.fderiv_radial_pt,project_eq (show pt x ⬝ᵥ v.2.2 = 0 from hv)] at hd
  exact ((((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add r).congr_deriv (one_mul _)).prodMk
    (((((hasDerivAt_id' (0:ℝ)).mul_const v.2.1).const_add 0).congr_deriv
      (one_mul _)).prodMk hd)

lemma coeff_deriv {r : ℝ} {x : Sph} {v : Event} (hv : tangent (point r x) v) (f : Field) :
    HasDerivAt (fun t => f.val (curve (point r x) v t)) (f.d (point r x) v) 0 :=
  (f.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (curve_deriv hv) (curve_zero r x v).symm

lemma event_angular {r : ℝ} {x : Sph} {v : Event} (hv : tangent (point r x) v) (i : Idx) :
    HasDerivAt (fun t => (curve (point r x) v t).2.2 i) (v.2.2 i) 0 := by
  have h : HasDerivAt (fun t => (curve (point r x) v t).2.2) v.2.2 0 :=
    (curve_deriv hv).snd.snd
  exact hasDerivAt_pi.mp h i

namespace Regular

variable {M : Metric} {a r : ℝ} {x : Sph} {v : Event}
  (h : M.Regular a) (hr : a < r) (hv : tangent (point r x) v)
include h hr hv

lemma curve_valid : ∀ᶠ t in 𝓝 0, M.Valid (curve (point r x) v t) := by
  have hd := (curve_deriv hv).continuousAt
  rw [ContinuousAt,curve_zero] at hd
  filter_upwards [hd.eventually (h.collar r hr x)] with t ht
  exact ht (radial_unit _)

lemma dg_symm (a b : Event) :
    M.dg (point r x) v a b = M.dg (point r x) v b a := by
  have hd (a b : Event) : HasDerivAt (fun t => M.g (curve (point r x) v t) a b)
      (M.dg (point r x) v a b) 0 :=
    ((M.g_smooth _ a b (h.cut hr x).radius.ne').differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 (curve_deriv hv) (curve_zero r x v).symm
  exact (hd a b).unique ((hd b a).congr_of_eventuallyEq
    ((h.curve_valid hr hv).mono fun t ht => ht.symm a b))

lemma dh_normal (j : Idx) :
    ∑ i, pt x i * (M.h i j).d (point r x) v =
      -(∑ i, v.2.2 i * (M.h i j).val (point r x)) := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (event_angular hv i).mul (coeff_deriv hv (M.h i j))
  have he := hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    ((h.curve_valid hr hv).mono fun _ ht => ht.normal j))
  simp only [curve_zero,Finset.sum_add_distrib] at he
  exact eq_neg_of_add_eq_zero_right he

lemma dh_double_normal :
    ∑ i, ∑ j, pt x i * pt x j * (M.h i j).d (point r x) v = 0 := by
  have he (i j : Idx) : pt x i * pt x j * (M.h i j).d (point r x) v =
      pt x j * (pt x i * (M.h i j).d (point r x) v) := by ring
  rw [Finset.sum_comm]
  simp only [he,← Finset.mul_sum,h.dh_normal hr hv,mul_neg,Finset.sum_neg_distrib,neg_eq_zero]
  simp only [Finset.mul_sum,mul_left_comm (pt x _) (v.2.2 _)]
  rw [Finset.sum_comm]
  have hh (i : Idx) : ∑ j, pt x j * (M.h i j).val (point r x) = 0 :=
    h.metric.normal_last hr x i
  simp only [← Finset.mul_sum,hh,mul_zero,Finset.sum_const_zero]

lemma dh_contraction :
    ∑ i, ∑ j, (M.h i j).val (point r x) * (M.h i j).d (point r x) v =
      (∑ i, (M.h i i).val (point r x)) * (∑ j, (M.h j j).d (point r x) v) := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((coeff_deriv hv (M.h i i)).mul (coeff_deriv hv (M.h j j))).sub
        ((coeff_deriv hv (M.h i j)).mul (coeff_deriv hv (M.h i j)))
  have he := hd.unique ((hasDerivAt_const (0:ℝ) (2:ℝ)).congr_of_eventuallyEq
    ((h.curve_valid hr hv).mono fun _ ht => ht.area))
  simp only [curve_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,mul_comm ((M.h _ _).d _ _) ((M.h _ _).val _)] at he
  linarith only [he]

theorem dh_trace :
    ∑ i, ∑ j, co M.slice r x i j * (M.h i j).d (point r x) v = 0 := by
  have he (i j : Idx) : co M.slice r x i j =
      (∑ k, (M.h k k).val (point r x)) *
        ((if i = j then (1:ℝ) else 0) - pt x i * pt x j) - (M.h i j).val (point r x) := rfl
  simp only [he,sub_mul,mul_assoc,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.mul_sum,h.dh_contraction hr hv]
  have hn := h.dh_double_normal hr hv
  simp only [mul_assoc,← Finset.mul_sum] at hn
  rw [hn,sub_zero,sub_self]

omit hv in
lemma K_symm (b : Event) {c : Event} (hc : tangent (point r x) c) :
    M.K (point r x) v b c = M.K (point r x) b v c := by
  rw [K,K,h.dg_symm hr hc v b,add_comm]

lemma K_metric (b c : Event) :
    M.K (point r x) v b c + M.K (point r x) v c b = M.dg (point r x) v b c := by
  rw [K,K,h.dg_symm hr hv b c]
  ring

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
