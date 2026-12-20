module

public import NullPenrose.Uniformization.BondiTensorBounds

/-!
# Angular covariant derivatives

Using the three projected coordinate fields, the round connection
adds two explicit normal terms to the entrywise weak gradient.
Tangency follows by differentiating the radial annihilation identity.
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

open NullPenrose.Potential.Schauder

variable {A : M}

lemma entry_symm (h : Covariant A) (i j : Fin 3) : A (i,j) = A (j,i) := by
  ext x
  rw [← mat_basis, ← mat_basis, single_dot j (mat A x (basis i)),
    single_dot i (mat A x (basis j))]
  exact h.symm x _ _

lemma entry_tangent (h : Covariant A) (x : Sph) (j : Fin 3) :
    ∑ i, pt x i * A (i,j) x = 0 := by
  simpa only [mat_apply, Pi.zero_apply, mul_comm] using congrFun (h.normal x) j

lemma entry_identity (h : Covariant A) (j : Fin 3) :
    ∑ i, Sky.direction i * A (i,j) = 0 := by
  ext x
  simpa only [Fin.sum_univ_three, Scalar.mul_apply, Scalar.add_apply, Scalar.zero_apply,
    Sky.direction_apply] using entry_tangent h x j

namespace Gradient

variable (D : Gradient)

/-- Round covariant derivative of a two-tensor. The last two indices
are the tensor slots. -/
def covD (A : M) (x : Sph) (k i j : Fin 3) : ℝ :=
  D.op (A (i,j)) x k + pt x i * A (k,j) x + pt x j * A (i,k) x

lemma covD_symm (h : Covariant A) (x : Sph) (k i j : Fin 3) :
    D.covD A x k i j = D.covD A x k j i := by
  unfold covD
  rw [entry_symm h i j, entry_symm h k j, entry_symm h i k]
  ring

lemma covD_bound (A : M) (x : Sph) (k i j : Fin 3) :
    |D.covD A x k i j| ≤ 3 * D.size A x := by
  have hb (i j k : Fin 3) : |pt x i * A (j,k) x| ≤ D.size A x := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_coord_le x i)).trans
      ((entry_abs A x j k).trans (D.norm_le_size _ _))
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((PiLp.norm_apply_le (D.op (A (i,j)) x) k).trans (D.size_grad _ _ _))
      (hb i k j))) (hb j i k))).trans_eq (by ring)

lemma covD_measurable (A : M) (k i j : Fin 3) :
    AEStronglyMeasurable (fun x => D.covD A x k i j) skyMeasure := by
  have h (i j k : Fin 3) : Continuous (fun x => pt x i * A (j,k) x) :=
    (Sky.direction i).sf.continuous.mul (A (j,k)).sf.continuous
  have hg : Integrable (fun x => D.op (A (i,j)) x k) skyMeasure :=
    (EuclideanSpace.proj k : Fit.E3 →L[ℝ] ℝ).integrable_comp (form_integrable _)
  exact (hg.aestronglyMeasurable.add (h i k j).aestronglyMeasurable).add
    (h j i k).aestronglyMeasurable

lemma covD_integrable (A : M) (k i j : Fin 3) :
    Integrable (fun x => D.covD A x k i j) skyMeasure :=
  Integrable.mono' ((D.size_bound A).integrable.const_mul (3 : ℝ))
    (D.covD_measurable _ _ _ _) (Eventually.of_forall fun x => D.covD_bound A x k i j)

lemma product_coord (f : Scalar) (i k : Fin 3) :
    ∀ᵐ x ∂skyMeasure, D.op (Sky.direction i * f) x k =
      pt x i * D.op f x k + f x * ((if i = k then 1 else 0) - pt x i * pt x k) := by
  filter_upwards [D.product (Sky.direction i) f, D.direction i] with x hx hd
  rw [hx, hd]
  simp [coordGradient, pt, eq_comm]

lemma sum_coord (f : Fin 3 → Scalar) (k : Fin 3) :
    ∀ᵐ x ∂skyMeasure, D.op (∑ i, f i) x k = ∑ i, D.op (f i) x k := by
  rw [map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => D.op (f i))] with x hx
  rw [hx]
  simp only [Fin.sum_univ_three, PiLp.add_apply]

lemma derivative_contraction (h : Covariant A) (k j : Fin 3) :
    ∀ᵐ x ∂skyMeasure, (∑ i, pt x i * D.op (A (i,j)) x k) = -A (k,j) x := by
  have hsum := D.sum_coord (fun i => Sky.direction i * A (i,j)) k
  rw [entry_identity h, map_zero] at hsum
  have hp : ∀ᵐ x ∂skyMeasure, ∀ i, D.op (Sky.direction i * A (i,j)) x k =
      pt x i * D.op (A (i,j)) x k +
        A (i,j) x * ((if i = k then 1 else 0) - pt x i * pt x k) :=
    ae_all_iff.mpr fun i => D.product_coord _ _ _
  filter_upwards [hsum, hp, Lp.coeFn_zero Fit.E3 2 skyMeasure] with x hx hh hz
  have he : ∑ i, D.op (Sky.direction i * A (i,j)) x k =
      (∑ i, pt x i * D.op (A (i,j)) x k) + A (k,j) x -
        (∑ i, pt x i * A (i,j) x) * pt x k := by
    have hite : A (k,j) x = ∑ i, if i = k then A (i,j) x else 0 := by simp
    rw [Finset.sum_mul, hite]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hh i]
    by_cases hi : i = k <;> simp [hi] <;> ring
  rw [hz, he, entry_tangent h x j] at hx
  simp only [Pi.zero_apply, PiLp.zero_apply, zero_mul, sub_zero] at hx
  linarith only [hx]

lemma covD_tangent (h : Covariant A) (k j : Fin 3) :
    ∀ᵐ x ∂skyMeasure, ∑ i, pt x i * D.covD A x k i j = 0 := by
  filter_upwards [D.derivative_contraction h k j] with x hx
  have he : ∑ i, pt x i * D.covD A x k i j =
      (∑ i, pt x i * D.op (A (i,j)) x k) + (pt x ⬝ᵥ pt x) * A (k,j) x +
        (∑ i, pt x i * A (i,k) x) * pt x j := by
    unfold dotProduct
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold covD
    ring
  rw [he, hx, pt_dot_self, entry_tangent h x k]
  ring

lemma covD_gradient_tangent (h : Covariant A) (i j : Fin 3) :
    ∀ᵐ x ∂skyMeasure, ∑ k, pt x k * D.covD A x k i j = 0 := by
  filter_upwards [D.tangent (A (i,j))] with x hx
  have he : ∑ k, pt x k * D.covD A x k i j =
      inner ℝ (x:Fit.E3) (D.op (A (i,j)) x) + (∑ k, pt x k * A (k,j) x) * pt x i +
        (∑ k, pt x k * A (k,i) x) * pt x j := by
    rw [inner_eq_coordinates, Finset.sum_mul, Finset.sum_mul]
    unfold dotProduct
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [covD, entry_symm h i k]
    unfold pt
    ring
  rw [he, hx, entry_tangent h x j, entry_tangent h x i]
  ring

/-- Coordinate integration by parts with the round connection. -/
def boundary (A : M) (x : Sph) (k i j : Fin 3) :=
  2 * pt x k * A (i,j) x + pt x i * A (k,j) x + pt x j * A (i,k) x

lemma boundary_integrable (A : M) (k i j : Fin 3) :
    Integrable (fun x => boundary A x k i j) skyMeasure := by
  have hc (i : Fin 3) : Continuous (fun x => pt x i) := (Sky.direction i).sf.continuous
  exact integrable_of_continuous
    ((((continuous_const.mul (hc k)).mul (A (i,j)).sf.continuous).add
      ((hc i).mul (A (k,j)).sf.continuous)).add ((hc j).mul (A (i,k)).sf.continuous))

lemma covD_integral (A : M) (k i j : Fin 3) :
    (∫ x, D.covD A x k i j ∂skyMeasure) = ∫ x, boundary A x k i j ∂skyMeasure := by
  have hg : Integrable (fun x => D.op (A (i,j)) x k) skyMeasure :=
    (EuclideanSpace.proj k : Fit.E3 →L[ℝ] ℝ).integrable_comp (form_integrable _)
  have hb : Integrable (fun x => 2 * pt x k * A (i,j) x) skyMeasure :=
    integrable_of_continuous ((continuous_const.mul (Sky.direction k).sf.continuous).mul
      (A (i,j)).sf.continuous)
  have hi (i j k : Fin 3) : Integrable (fun x => pt x i * A (j,k) x) skyMeasure :=
    integrable_of_continuous ((Sky.direction i).sf.continuous.mul (A (j,k)).sf.continuous)
  have h₁ : Integrable (fun x => D.op (A (i,j)) x k + pt x i * A (k,j) x) skyMeasure :=
    hg.add (hi i k j)
  have h₂ : Integrable (fun x => 2 * pt x k * A (i,j) x + pt x i * A (k,j) x) skyMeasure :=
    hb.add (hi i k j)
  unfold covD boundary
  rw [integral_add h₁ (hi j i k), integral_add h₂ (hi j i k),
    integral_add hg (hi i k j), integral_add hb (hi i k j), D.parts]

def divTensor (A : M) (x : Sph) (j : Fin 3) := ∑ i, D.covD A x i i j

def gradTrace (A : M) (x : Sph) (j : Fin 3) := ∑ i, D.covD A x j i i

lemma divTensor_integrable (A : M) (j : Fin 3) :
    Integrable (fun x => D.divTensor A x j) skyMeasure :=
  integrable_finsetSum _ fun _ _ => D.covD_integrable _ _ _ _

lemma gradTrace_integrable (A : M) (j : Fin 3) :
    Integrable (fun x => D.gradTrace A x j) skyMeasure :=
  integrable_finsetSum _ fun _ _ => D.covD_integrable _ _ _ _

theorem divTensor_integral (h : Covariant A) (j : Fin 3) :
    (∫ x, D.divTensor A x j ∂skyMeasure) = ∫ x, pt x j * Sky.tr A x ∂skyMeasure := by
  unfold divTensor
  rw [integral_finsetSum _ (fun _ _ => D.covD_integrable _ _ _ _)]
  simp_rw [D.covD_integral]
  rw [← integral_finsetSum _ (fun _ _ => boundary_integrable _ _ _ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have ht := entry_tangent h x j
  simp only [Fin.sum_univ_three, boundary, Sky.tr, Scalar.add_apply] at *
  linarith only [ht]

theorem gradTrace_integral (h : Covariant A) (j : Fin 3) :
    (∫ x, D.gradTrace A x j ∂skyMeasure) = 2 * ∫ x, pt x j * Sky.tr A x ∂skyMeasure := by
  unfold gradTrace
  rw [integral_finsetSum _ (fun _ _ => D.covD_integrable _ _ _ _)]
  simp_rw [D.covD_integral]
  rw [← integral_finsetSum _ (fun _ _ => boundary_integrable _ _ _ _),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have ht := entry_tangent h x j
  simp only [Fin.sum_univ_three, boundary, Sky.tr, Scalar.add_apply] at *
  rw [entry_symm h j 0, entry_symm h j 1, entry_symm h j 2]
  linarith only [ht]

lemma divTensor_tangent (h : Covariant A) :
    ∀ᵐ x ∂skyMeasure, ∑ j, pt x j * D.divTensor A x j = 0 := by
  have he : ∀ᵐ x ∂skyMeasure, ∀ i, ∑ j, pt x j * D.covD A x i j i = 0 :=
    ae_all_iff.mpr fun i => D.covD_tangent h i i
  filter_upwards [he] with x hx
  unfold divTensor
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp_rw [D.covD_symm h x i i]
  exact hx i

lemma gradTrace_tangent (h : Covariant A) :
    ∀ᵐ x ∂skyMeasure, ∑ j, pt x j * D.gradTrace A x j = 0 := by
  have he : ∀ᵐ x ∂skyMeasure, ∀ i, ∑ j, pt x j * D.covD A x j i i = 0 :=
    ae_all_iff.mpr fun i => D.covD_gradient_tangent h i i
  filter_upwards [he] with x hx
  unfold gradTrace
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => hx i

lemma divTensor_bound (A : M) (x : Sph) (j : Fin 3) :
    |D.divTensor A x j| ≤ 9 * D.size A x := by
  unfold divTensor
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    D.covD_bound A x i i j).trans_eq ?_)
  simp
  ring

lemma gradTrace_bound (A : M) (x : Sph) (j : Fin 3) :
    |D.gradTrace A x j| ≤ 9 * D.size A x := by
  unfold gradTrace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    D.covD_bound A x j i i).trans_eq ?_)
  simp
  ring

end Gradient


end NullPenrose.Uniformization.Bondi
