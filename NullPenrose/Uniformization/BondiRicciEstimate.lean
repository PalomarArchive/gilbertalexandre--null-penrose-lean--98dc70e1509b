module

public import NullPenrose.Uniformization.BondiChristoffel

/-!
# Weak angular Ricci expansion

After integration by parts the difference of the two Ricci tensors
has a part paired with the gradient of the test and a part paired
with the test itself. The differentiated co-metric and both
Christoffel products are controlled by one integrable square.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

variable {α : Exponent} [S : FunctionScale α]

namespace Gradient

variable (D : Gradient) {T : M}

/-- Contraction of the two divergence terms after integration by parts. -/
def drift (T : M) (x : Sph) (l : Fin 3) :=
  ∑ i, ∑ j, (inverseEntry T x i j * D.christoffel T x l i j -
    inverseEntry T x i l * D.christoffel T x j i j)

/-- The two Christoffel products in the Ricci tensor. -/
def ricciProduct (T : M) (x : Sph) (l i j : Fin 3) :=
  ∑ m, (D.christoffel T x l l m * D.christoffel T x m i j -
    D.christoffel T x l j m * D.christoffel T x m i l)

/-- Zeroth order terms after integrating the differentiated
Christoffel symbols against the inverse and the scalar test. -/
def quadratic (T : M) (x : Sph) :=
  ∑ l, ∑ i, ∑ j, (inverseEntry T x i j * D.ricciProduct T x l i j -
    D.covD (cofactor T) x l i j * D.christoffel T x l i j +
    D.covD (cofactor T) x j i j * D.christoffel T x l i l)

lemma weighted_christoffel_error (h : ‖T‖ ≤ 1/24) (x : Sph) (a b l i j : Fin 3) :
    |inverseEntry T x a b * D.christoffel T x l i j -
      (if a = b then 1 else 0) * D.lowered T x l i j| ≤
      315 * ‖T‖ * D.size T x := by
  have hδ : |if a = b then (1:ℝ) else 0| ≤ 1 := by split <;> norm_num
  have he : inverseEntry T x a b * D.christoffel T x l i j -
      (if a = b then 1 else 0) * D.lowered T x l i j =
      cofactor T (a,b) x * D.christoffel T x l i j +
      (if a = b then 1 else 0) * (D.christoffel T x l i j - D.lowered T x l i j) := by
    unfold inverseEntry
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul (cofactor_entry_le _ _ _ _) (D.christoffel_bound h x _ _ _)
    (abs_nonneg _) (by positivity))
    ((mul_le_of_le_one_left (abs_nonneg _) hδ).trans (D.christoffel_error _ _ _ _ _))).trans_eq
      (by ring)

lemma drift_principal (h : Covariant T) (x : Sph) (l : Fin 3) :
    ∑ i, ∑ j, ((if i = j then (1:ℝ) else 0) * D.lowered T x l i j -
      (if i = l then (1:ℝ) else 0) * D.lowered T x j i j) = D.contracted T x l := by
  rw [← D.lowered_trace h x l]
  simp only [Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  congr 1
  · simp
  rw [Finset.sum_comm]
  simp

lemma drift_error (h : Covariant T) (ht : ‖T‖ ≤ 1/24) (x : Sph) (l : Fin 3) :
    |D.drift T x l - D.contracted T x l| ≤ 5670 * ‖T‖ * D.size T x := by
  let B := 315 * ‖T‖ * D.size T x
  rw [drift, ← D.drift_principal h x l, ← Finset.sum_sub_distrib]
  refine (abs_sum3_le (c := 3 * (B + B)) fun i => ?_).trans_eq (by unfold B; ring)
  rw [← Finset.sum_sub_distrib]
  refine abs_sum3_le fun j => ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (D.weighted_christoffel_error ht x i j l i j)
    (D.weighted_christoffel_error ht x i l j i j))

lemma size_le_variation (T : M) (x : Sph) : D.size T x ≤ D.variationSize T x :=
  le_add_of_nonneg_right ((D.size_bound _).nonneg _)

lemma cofactor_size_le_variation (T : M) (x : Sph) :
    D.size (cofactor T) x ≤ D.variationSize T x :=
  le_add_of_nonneg_left ((D.size_bound _).nonneg _)

lemma ricciProduct_bound (ht : ‖T‖ ≤ 1/24) (x : Sph) (l i j : Fin 3) :
    |D.ricciProduct T x l i j| ≤ 5400 * D.variationSize T x ^ 2 := by
  let b := 30 * D.variationSize T x
  have he (i j k : Fin 3) : |D.christoffel T x i j k| ≤ b :=
    (D.christoffel_bound ht x i j k).trans
      (mul_le_mul_of_nonneg_left (D.size_le_variation _ _) (by norm_num))
  have hn : 0 ≤ b := (abs_nonneg _).trans (he l i j)
  refine (abs_sum3_le (c := b*b + b*b) fun m => ?_).trans_eq (by unfold b; ring)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (he _ _ _) (he _ _ _) (abs_nonneg _) hn)
    (mul_le_mul (he _ _ _) (he _ _ _) (abs_nonneg _) hn)

lemma quadratic_bound (ht : ‖T‖ ≤ 1/24) (x : Sph) :
    |D.quadratic T x| ≤ 296460 * D.variationSize T x ^ 2 := by
  let b := D.variationSize T x
  have hn : 0 ≤ b := (D.variation_bound T).nonneg _
  have he (i j k u v w : Fin 3) :
      |D.covD (cofactor T) x i j k * D.christoffel T x u v w| ≤ 90 * b ^ 2 := by
    rw [abs_mul]
    have hh := (D.covD_bound (cofactor T) x i j k).trans
      (mul_le_mul_of_nonneg_left (D.cofactor_size_le_variation _ _) (by norm_num))
    have hh' := (D.christoffel_bound ht x u v w).trans
      (mul_le_mul_of_nonneg_left (D.size_le_variation _ _) (by norm_num))
    exact (mul_le_mul hh hh' (abs_nonneg _) (by change 0 ≤ 3 * b; positivity)).trans_eq
      (by unfold b; ring)
  refine (abs_sum3_le (c := 3 * (3 * (10980 * b ^ 2))) fun l => ?_).trans_eq
    (by unfold b; ring)
  refine abs_sum3_le fun i => abs_sum3_le fun j => ?_
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (b := 2 * (5400 * b ^ 2)) ?_ (he l i j l i j))) (he j i j l i l)).trans_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul (inverseEntry_le ht _ _ _) (D.ricciProduct_bound ht _ _ _ _)
      (abs_nonneg _) (by norm_num)
  unfold b
  ring

/-- Weak right hand side for twice the curvature defect. The trace
term contracts the round Ricci tensor. -/
def curvatureTest (T : M) (f : Scalar) (x : Sph) :=
  f x * (Sky.tr (cofactor T) x + D.quadratic T x) -
    ∑ l, D.op f x l * D.drift T x l

def principalTest (T : M) (f : Scalar) (x : Sph) :=
  ∑ l, D.op f x l * D.contracted T x l

lemma principal_pointwise (T : M) (f : Scalar) (x : Sph) :
    |D.principalTest T f x| ≤ 54 * (‖D.op f x‖ * D.size T x) := by
  refine (abs_sum3_le (c := ‖D.op f x‖ * (18 * D.size T x)) fun l => ?_).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul (PiLp.norm_apply_le (D.op f x) l) (D.contracted_bound _ _ _) (abs_nonneg _)
    (norm_nonneg _)

lemma principal_integrable (T : M) (f : Scalar) :
    Integrable (D.principalTest T f) skyMeasure := by
  have hm (l : Fin 3) : Integrable (fun x => D.op f x l) skyMeasure :=
    (EuclideanSpace.proj l : Fit.E3 →L[ℝ] ℝ).integrable_comp (form_integrable _)
  have hs (l : Fin 3) := (hm l).aestronglyMeasurable.mul
    (D.contracted_integrable T l).aestronglyMeasurable
  refine Integrable.mono' (((Majorant.form (D.op f)).product
    (D.size_bound T)).const_mul (54:ℝ)) ?_
    (Eventually.of_forall fun x => D.principal_pointwise T f x)
  unfold principalTest
  simp only [Fin.sum_univ_three]
  exact ((hs 0).add (hs 1)).add (hs 2)

lemma principal_bound (T : M) (f : Scalar) :
    ‖∫ x, D.principalTest T f x ∂skyMeasure‖ ≤
      (54 * ‖D.op‖ * D.cost) * ‖f‖ * ‖T‖ := by
  have hf := (Majorant.form (D.op f)).mono (D.op.le_opNorm f)
  refine (norm_integral_le_of_norm_le ((hf.product (D.size_bound T)).const_mul (54:ℝ))
    (Eventually.of_forall fun x => D.principal_pointwise T f x)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hf.product_le (D.size_bound T)) (by norm_num : 0 ≤ (54:ℝ)))
    |>.trans_eq (by ring)

lemma error_pointwise {A : M} (hA : Covariant A) (h : UnitArea A) (ht : T = A - round)
    (hs : ‖T‖ ≤ 1/24) (f : Scalar) (x : Sph) :
    |D.curvatureTest T f x + D.principalTest T f x| ≤
      ‖f‖ * (9 * ‖T‖ ^ 2 + 296460 * (D.variationSize T x * D.variationSize T x)) +
        (17010 * ‖T‖) * (‖D.op f x‖ * D.size T x) := by
  have hc : Covariant T := ht.symm ▸ perturbation hA
  have he : |Sky.tr (cofactor T) x| ≤ 9 * ‖T‖ ^ 2 := by
    rw [cofactor_trace, ht]
    exact ((Sky.tr (A - round)).norm_value x).trans (area_trace_norm hA h)
  rw [curvatureTest, principalTest, sub_add, ← Finset.sum_sub_distrib]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, ← sq]
    exact mul_le_mul (f.norm_value x)
      ((abs_add_le _ _).trans (add_le_add he (D.quadratic_bound hs x)))
      (abs_nonneg _) (norm_nonneg _)
  refine (abs_sum3_le (c := ‖D.op f x‖ * (5670 * ‖T‖ * D.size T x))
    fun l => ?_).trans_eq (by ring)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (PiLp.norm_apply_le (D.op f x) l) (D.drift_error hc hs x l) (abs_nonneg _)
    (norm_nonneg _)

end Gradient


end NullPenrose.Uniformization.Bondi
