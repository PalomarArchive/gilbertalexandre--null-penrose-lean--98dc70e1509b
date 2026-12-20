module

public import NullPenrose.Uniformization.SachsUpper

/-!
# Traces of the null second forms

The luminosity condition differentiates to zero trace for the
mixed shear. The outgoing shape splits into that shear and the
radial expansion. Its trace and square are computed before taking
any curvature contraction.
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


variable (M : Metric)

def S (r : ℝ) (x : Sph) (i : Idx) : V3 := fun j =>
  Ambient.raise (M.slice.atRadius r - sphere) (M.slice.dot.atRadius r) j i (pt x) / 2

lemma screen_normal (x : Sph) : ∑ i, pt x i • screen x i = 0 := by
  have ht : (∑ i, pt x i • angular (basis i)) = angular (pt x) := by
    ext j
    · simp [angular,Prod.fst_sum]
    · simp [angular,Prod.snd_sum,Prod.fst_sum]
    simp [angular,Prod.snd_sum,Finset.sum_apply,basis,Pi.single_apply,mul_ite]
  have hu : ∑ l, pt x l * pt x l = 1 := pt_dot_self x
  simp only [screen_eq,smul_add,Finset.sum_add_distrib,ht,smul_neg,smul_smul,
    ← Finset.sum_smul,Finset.sum_neg_distrib,hu,neg_smul,one_smul,add_neg_cancel]

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

lemma dot_symm (x : Sph) (i j : Idx) :
    (M.slice.dot i j).atPoint r x = (M.slice.dot j i).atPoint r x := by
  have hd := h.dh_symm hr (ell_tangent r x) i j
  rw [Field.radial,Field.radial] at hd
  exact hd

lemma dot_normal (x : Sph) (j : Idx) : ∑ i, pt x i * (M.slice.dot i j).atPoint r x = 0 := by
  have hd := h.dh_normal hr (ell_tangent r x) j
  simp only [Field.radial] at hd
  simp only [ell,Pi.zero_apply,zero_mul,Finset.sum_const_zero,neg_zero] at hd
  exact hd

lemma dot_normal_last (x : Sph) (i : Idx) : ∑ j, pt x j * (M.slice.dot i j).atPoint r x = 0 := by
  simp only [h.dot_symm hr x i]
  exact h.dot_normal hr x i

lemma outgoing_symm (x : Sph) (i j : Idx) :
    M.outgoing r x i j = M.outgoing r x j i := by
  rw [outgoing,outgoing,h.dot_symm hr x i j,h.metric.symm r hr x i j]

lemma outgoing_normal (x : Sph) (i : Idx) : ∑ j, pt x j * M.outgoing r x i j = 0 := by
  simp only [outgoing,mul_add,mul_left_comm (pt x _) r,mul_left_comm (pt x _) (r ^ 2 / 2),
    Finset.sum_add_distrib,← Finset.mul_sum,h.dot_normal_last hr,h.metric.normal_last hr,
    mul_zero,add_zero]

lemma second_normal (x : Sph) (i : Idx) : ∑ j, pt x j * M.second r x i j = 0 := by
  have hh := (h.cut hr x).radius.ne'
  have hz : M.K (point r x) (screen x i) 0 (M.n (point r x)) = 0 := by
    simpa using M.K_smul_middle hh (screen x i) 0 (M.n (point r x)) 0
  have hn := congrArg (fun v => M.K (point r x) (screen x i) v (M.n (point r x)))
    (screen_normal x)
  simp only [Fin.sum_univ_three,M.K_add_middle hh,M.K_smul_middle hh,hz] at hn
  simp only [second,mul_neg,Finset.sum_neg_distrib,Fin.sum_univ_three,hn,neg_zero]

lemma W_normal (x : Sph) : ∑ i, pt x i * M.connection r x i = 0 := by
  have hh := (h.cut hr x).radius.ne'
  have hz : M.K (point r x) 0 ell (M.n (point r x)) = 0 := by
    simpa using M.K_smul_left hh 0 ell (M.n (point r x)) 0
  have hn := congrArg (fun v => M.K (point r x) v ell (M.n (point r x))) (screen_normal x)
  simp only [Fin.sum_univ_three,M.K_add_left hh,M.K_smul_left hh,hz] at hn
  simp only [connection,mul_neg,Finset.sum_neg_distrib,Fin.sum_univ_three,hn,neg_zero]

lemma shear_eq (x : Sph) (i j : Idx) :
    M.S r x i j = (∑ l, co M.slice r x j l * (M.slice.dot i l).atPoint r x) / 2 := by
  have hd (k : Idx) : M.slice.dot.atRadius r i k (pt x) = (M.slice.dot i k).atPoint r x := rfl
  have hc (l : Idx) : co M.slice r x l j = co M.slice r x j l := h.metric.co_symm hr _ _ _
  simp only [S,Ambient.raise,RegularMetric.inverse_eq,hd,hc,add_mul,mul_comm (pt x _) (pt x j),
    mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,h.dot_normal_last hr,mul_zero,add_zero]

lemma B_eq (x : Sph) (i j : Idx) :
    M.B r x i j = sphere i j (pt x) / r + M.S r x i j := by
  have he (a b c : ℝ) : a / r ^ 2 * (r * b + r ^ 2 / 2 * c) =
      a * b / r + a * c / 2 := by
    have hr' := h.start.trans hr
    field_simp
  simp only [B,liftForm,qInv,outgoing,he,Finset.sum_add_distrib,← Finset.sum_div,
    h.metric.co_metric hr,h.shear_eq hr]

lemma S_trace (x : Sph) : ∑ i, M.S r x i i = 0 := by
  have hd := h.dh_trace hr (ell_tangent r x)
  simp only [Field.radial] at hd
  simp only [h.shear_eq hr,← Finset.sum_div]
  exact (congrArg (·/2) hd).trans (zero_div _)

lemma B_trace (x : Sph) : ∑ i, M.B r x i i = 2 / r := by
  have hu : ∑ l, pt x l * pt x l = 1 := pt_dot_self x
  have ht : ∑ i, sphere i i (pt x) = 2 := by
    simp [sphere,Finset.sum_sub_distrib,hu,Idx]
    norm_num
  simp only [h.B_eq hr,Finset.sum_add_distrib,← Finset.sum_div,ht,h.S_trace hr,add_zero]

omit h hr in
lemma C_trace (M : Metric) (r : ℝ) (x : Sph) : ∑ i, M.C r x i i = M.pressure r x := by
  simp only [C,liftForm,qInv,div_mul_eq_mul_div,← Finset.sum_div,pressure]

lemma B_tangent (x : Sph) (i : Idx) : ∑ j, pt x j * M.B r x i j = 0 :=
  h.lift_tangent hr _ _

lemma C_tangent (x : Sph) (i : Idx) : ∑ j, pt x j * M.C r x i j = 0 :=
  h.lift_tangent hr _ _

lemma B_normal (x : Sph) (j : Idx) : ∑ i, pt x i * M.B r x i j = 0 := by
  have hn (l : Idx) : ∑ i, pt x i * M.outgoing r x i l = 0 := by
    simp only [h.outgoing_symm hr x _ l]
    exact h.outgoing_normal hr x l
  simp only [B,liftForm,Finset.mul_sum,mul_left_comm (pt x _) (M.qInv _ _ _ _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hn,mul_zero,Finset.sum_const_zero]

lemma C_normal (x : Sph) (j : Idx) : ∑ i, pt x i * M.C r x i j = 0 := by
  have hn (l : Idx) : ∑ i, pt x i * M.second r x i l = 0 := by
    simp only [h.second_symmetric hr x _ l]
    exact h.second_normal hr x l
  simp only [C,liftForm,Finset.mul_sum,mul_left_comm (pt x _) (M.qInv _ _ _ _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hn,mul_zero,Finset.sum_const_zero]

omit h hr in
lemma trace_sphere {f : Idx → Idx → ℝ} {x : Sph}
    (hf : ∀ i, ∑ j, pt x j * f i j = 0) :
    ∑ i, ∑ j, f i j * sphere j i (pt x) = ∑ i, f i i := by
  have he (i j : Idx) : f i j * (pt x j * pt x i) = pt x i * (pt x j * f i j) := by ring
  simp only [sphere,mul_sub,mul_ite,mul_one,mul_zero,he,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.mul_sum,hf,mul_zero,sub_zero]

theorem B_square (x : Sph) :
    ∑ i, ∑ j, M.B r x i j * M.B r x j i =
      2 / r ^ 2 + traceSq (M.slice.atRadius r) (M.slice.dot.atRadius r) (pt x) := by
  have hu : ∑ l, pt x l * pt x l = 1 := pt_dot_self x
  have hs (i : Idx) : ∑ j, pt x j * sphere i j (pt x) = 0 := by
    simp only [sphere,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,mul_left_comm (pt x _) (pt x i),← Finset.mul_sum,hu,sub_self]
  have ht : ∑ i, sphere i i (pt x) = 2 := by
    simp [sphere,Finset.sum_sub_distrib,hu,Idx]
    norm_num
  have he (i j : Idx) : M.B r x i j * M.B r x j i =
      (M.B r x i j * sphere j i (pt x)) / r + (M.B r x j i * sphere i j (pt x)) / r -
      (sphere i j (pt x) * sphere j i (pt x)) / r ^ 2 + M.S r x j i * M.S r x i j := by
    rw [h.B_eq hr x i j,h.B_eq hr x j i]
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,
    trace_sphere (h.B_tangent hr x),trace_sphere hs,ht,h.B_trace hr]
  rw [Finset.sum_comm (f := fun i j => M.B r x j i * sphere i j (pt x)),
    trace_sphere (h.B_tangent hr x),h.B_trace hr]
  unfold traceSq S
  ring

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
