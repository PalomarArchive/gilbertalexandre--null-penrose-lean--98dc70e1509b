module

public import NullPenrose.Uniformization.SobolevTests
public import NullPenrose.Uniformization.SobolevNorm

/-!
# The angular connection in projected ambient coordinates

A smooth ambient extension of the perturbation determines the inverse
on the tangent planes through the cofactor. We differentiate along the
projected coordinate fields and include the normal correction in each
tensor slot. No atlas or choice of local frame is needed.
-/

@[expose] public section

set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Ambient

noncomputable section

open MeasureTheory Filter Topology
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Sobolev

abbrev Idx := Fin 3
abbrev Two := Idx → Idx → V3 → ℝ
abbrev Three := Idx → Idx → Idx → V3 → ℝ

variable {α : Exponent} [S : FunctionScale α]

/-- Every component is an ambient trace with the prescribed regularity. -/
structure Extends (n : WithTop ℕ∞) (T : M) (H : Two) : Prop where
  smooth : ∀ i j, ContDiff ℝ n (H i j)
  eq : ∀ i j x, H i j (pt x) = T (i,j) x

def sphere (i j : Idx) (v : V3) := (if i = j then (1:ℝ) else 0) - v i * v j

def adj (H : Two) (i j : Idx) (v : V3) :=
  (∑ k, H k k v) * sphere i j v - H i j v

def inverse (H : Two) (i j : Idx) (v : V3) :=
  (if i = j then (1:ℝ) else 0) + adj H i j v

/-- Projected round derivative of a covariant two-tensor. -/
def deriv (H : Two) (k i j : Idx) (v : V3) :=
  tangentD k (H i j) v + v i * H k j v + v j * H i k v

/-- Difference of the two Levi-Civita connections with first index lowered. -/
def lower (H : Two) (l i j : Idx) (v : V3) :=
  (deriv H i j l v + deriv H j i l v - deriv H l i j v) / 2

def gamma (H : Two) (l i j : Idx) (v : V3) :=
  ∑ b, inverse H l b v * lower H b i j v

variable {n : WithTop ℕ∞} {A T : M} {H : Two}

lemma extends_sphere : Extends n round sphere := by
  refine ⟨fun i j => ?_, fun i j x => (round_entry x i j).symm⟩
  unfold sphere
  fun_prop

lemma Extends.sub {U : M} {L : Two} (h : Extends n T H) (h' : Extends n U L) :
    Extends n (T-U) (H-L) :=
  ⟨fun i j => (h.smooth i j).sub (h'.smooth i j), fun i j x => by
    simp only [Pi.sub_apply, Scalar.sub_apply, h.eq, h'.eq]⟩

lemma Extends.adjugate (h : Extends n T H) : Extends n (cofactor T) (adj H) := by
  constructor
  · intro i j
    exact ((ContDiff.sum (fun k _ => h.smooth k k)).mul (extends_sphere.smooth i j)).sub
      (h.smooth i j)
  · intro i j x
    simp only [adj, h.eq, cofactor, Scalar.sub_apply, Scalar.mul_apply, Sky.tr, Fin.sum_univ_three,
      Scalar.add_apply, round_entry, sphere]

lemma Extends.inverse_eq (h : Extends n T H) (i j : Idx) (x : Sph) :
    inverse H i j (pt x) = inverseEntry T x i j := by rw [inverse, h.adjugate.eq]; rfl

lemma Extends.inverse_cont (h : Extends n T H) (i j : Idx) :
    ContDiff ℝ n (inverse H i j) := contDiff_const.add (h.adjugate.smooth i j)

lemma Extends.lower_order {m : WithTop ℕ∞} (h : Extends n T H) (hm : m ≤ n) : Extends m T H :=
  ⟨fun i j => (h.smooth i j).of_le hm, h.eq⟩

lemma Extends.deriv_cont (h : Extends 2 T H) (k i j : Idx) :
    ContDiff ℝ 1 (deriv H k i j) := by
  have h₁ := h.lower_order (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have h₂ : ContDiff ℝ (1+1) (H i j) := by rw [one_add_one_eq_two]; exact h.smooth i j
  exact ((tangentD_cont k h₂).add ((CK.coord i).contDiff.mul (h₁.smooth k j))).add
    ((CK.coord j).contDiff.mul (h₁.smooth i k))

lemma Extends.lower_cont (h : Extends 2 T H) (l i j : Idx) :
    ContDiff ℝ 1 (lower H l i j) :=
  (((h.deriv_cont i j l).add (h.deriv_cont j i l)).sub (h.deriv_cont l i j)).div_const _

lemma Extends.gamma_cont (h : Extends 2 T H) (l i j : Idx) :
    ContDiff ℝ 1 (gamma H l i j) :=
  ContDiff.sum (fun b _ => ((h.inverse_cont l b).of_le (by norm_num)).mul (h.lower_cont b i j))

variable {D : Gradient}

lemma Extends.deriv_eq (h : Extends 1 T H) (hD : ClassicalGradient D) :
    ∀ᵐ x ∂skyMeasure, ∀ k i j, D.covD T x k i j = deriv H k i j (pt x) := by
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [hD.trace (T (i,j)) k _ (h.smooth i j) (fun x => (h.eq i j x).symm)]
    with x hx
  rw [Gradient.covD, deriv, hx, h.eq, h.eq]

lemma Extends.gamma_eq (h : Extends 1 T H) (hD : ClassicalGradient D) :
    ∀ᵐ x ∂skyMeasure, ∀ l i j, D.christoffel T x l i j = gamma H l i j (pt x) := by
  filter_upwards [h.deriv_eq hD] with x hx
  intro l i j
  simp only [Gradient.christoffel, Gradient.lowered, gamma, lower, hx, h.inverse_eq]

lemma Extends.at_one (h : Extends 2 T H) : Extends 1 T H := h.lower_order (by norm_num)

lemma Extends.adj_normal (h : Extends n T H) (ht : Covariant T)
    (x : Sph) (j : Idx) : ∑ i, pt x i * adj H i j (pt x) = 0 := by
  simp only [h.adjugate.eq]
  exact entry_tangent (cofactor_covariant ht) x j

lemma Extends.inverse_normal (h : Extends n T H) (ht : Covariant T)
    (x : Sph) (j : Idx) : ∑ i, pt x i * inverse H i j (pt x) = pt x j := by
  unfold inverse
  simp only [mul_add, Finset.sum_add_distrib, h.adj_normal ht, add_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable (hD : ClassicalGradient D) (h : Extends 2 T H) (ht : Covariant T)

include h hD ht

lemma deriv_symm (x : Sph) (k i j : Idx) :
    deriv H k i j (pt x) = deriv H k j i (pt x) := by
  let _ := sky_full
  have hc (i j : Idx) : Continuous (fun x => deriv H k i j (pt x)) :=
    (h.deriv_cont k i j).continuous.comp continuous_pt
  have he : (fun x => deriv H k i j (pt x)) =ᵐ[skyMeasure]
      fun x => deriv H k j i (pt x) := by
    filter_upwards [h.at_one.deriv_eq hD] with y hy
    rw [← hy, ← hy, D.covD_symm ht]
  exact congrFun (Measure.eq_of_ae_eq he (hc i j) (hc j i)) x

lemma deriv_normal_first (x : Sph) (i j : Idx) :
    ∑ k, pt x k * deriv H k i j (pt x) = 0 := by
  let _ := sky_full
  have hc : Continuous (fun x => ∑ k, pt x k * deriv H k i j (pt x)) :=
    continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_pt).mul ((h.deriv_cont k i j).continuous.comp continuous_pt)
  have he : (fun x => ∑ k, pt x k * deriv H k i j (pt x)) =ᵐ[skyMeasure] fun _ => 0 := by
    filter_upwards [h.at_one.deriv_eq hD, D.covD_gradient_tangent ht i j] with y hy hv
    simp only [← hy, hv]
  exact congrFun (Measure.eq_of_ae_eq he hc continuous_const) x

lemma deriv_normal_second (x : Sph) (k j : Idx) :
    ∑ i, pt x i * deriv H k i j (pt x) = 0 := by
  let _ := sky_full
  have hc : Continuous (fun x => ∑ i, pt x i * deriv H k i j (pt x)) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_pt).mul ((h.deriv_cont k i j).continuous.comp continuous_pt)
  have he : (fun x => ∑ i, pt x i * deriv H k i j (pt x)) =ᵐ[skyMeasure] fun _ => 0 := by
    filter_upwards [h.at_one.deriv_eq hD, D.covD_tangent ht k j] with y hy hv
    simp only [← hy, hv]
  exact congrFun (Measure.eq_of_ae_eq he hc continuous_const) x

lemma deriv_normal_last (x : Sph) (k i : Idx) :
    ∑ j, pt x j * deriv H k i j (pt x) = 0 := by
  simp_rw [deriv_symm hD h ht x k i]
  exact deriv_normal_second hD h ht x k i

lemma lower_normal_first (x : Sph) (i j : Idx) :
    ∑ l, pt x l * lower H l i j (pt x) = 0 := by
  simp only [lower, ← mul_div_assoc, mul_sub, mul_add, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, deriv_normal_last hD h ht, deriv_normal_first hD h ht]
  ring

lemma lower_normal_second (x : Sph) (l j : Idx) :
    ∑ i, pt x i * lower H l i j (pt x) = 0 := by
  simp only [lower, ← mul_div_assoc, mul_sub, mul_add, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, deriv_normal_first hD h ht, deriv_normal_second hD h ht]
  ring

lemma gamma_normal_first (x : Sph) (i j : Idx) :
    ∑ l, pt x l * gamma H l i j (pt x) = 0 := by
  simp only [gamma, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h.inverse_normal ht, lower_normal_first hD h ht]

lemma gamma_normal_second (x : Sph) (l j : Idx) :
    ∑ i, pt x i * gamma H l i j (pt x) = 0 := by
  have he (i b : Idx) : pt x i * (inverse H l b (pt x) * lower H b i j (pt x)) =
      inverse H l b (pt x) * (pt x i * lower H b i j (pt x)) := by ring
  simp only [gamma, Finset.mul_sum, he]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, lower_normal_second hD h ht, mul_zero, Finset.sum_const_zero]

lemma gamma_symm (x : Sph) (l i j : Idx) :
    gamma H l i j (pt x) = gamma H l j i (pt x) := by
  unfold gamma
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lower, lower, deriv_symm hD h ht x b i j, add_comm (deriv H i j b _)]

lemma gamma_normal_last (x : Sph) (l i : Idx) :
    ∑ j, pt x j * gamma H l i j (pt x) = 0 := by
  simp_rw [gamma_symm hD h ht x l i]
  exact gamma_normal_second hD h ht x l i

end

end NullPenrose.Uniformization.Bondi.Ambient