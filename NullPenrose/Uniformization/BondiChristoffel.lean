module

public import NullPenrose.Uniformization.BondiCovariant

/-!
# The angular connection difference

Set `T = h − γ`. In the fixed ambient coordinates the inverse metric
on tangential tensors is represented by the identity plus the
two-dimensional cofactor of `T`. The lowered connection difference is
linear in `T`. Raising its first index costs a quadratic error.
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

variable {A T : M}

/-- The inverse of the normalized metric, extended by the identity on
the normal line. The argument is the perturbation from the round metric. -/
def inverseEntry (T : M) (x : Sph) (i j : Fin 3) : ℝ :=
  (if i = j then 1 else 0) + cofactor T (i,j) x

lemma round_entry (x : Sph) (i j : Fin 3) :
    round (i,j) x = (if i = j then 1 else 0) - pt x i * pt x j := by
  rw [← mat_basis, mat_round, project_apply]
  simp [basis, Pi.single_apply, dotProduct, Finset.sum_ite_eq, eq_comm]

lemma inverseEntry_eq (A : M) (x : Sph) (i j : Fin 3) :
    inverseEntry (A - Sky.round) x i j = cofactor A (i,j) x + pt x i * pt x j := by
  simp only [inverseEntry, cofactor_sub_round, Pi.sub_apply, Scalar.sub_apply, round_entry]
  ring

lemma inverseEntry_applied (A : M) (x : Sph) (u : V3) (hu : u ⬝ᵥ pt x = 0) (j : Fin 3) :
    ∑ i, inverseEntry (A - Sky.round) x i j * u i = mat (cofactor A) x u j := by
  simp only [inverseEntry_eq, add_mul, Finset.sum_add_distrib, mat_apply]
  have he : ∑ i, pt x i * pt x j * u i = (u ⬝ᵥ pt x) * pt x j := by
    unfold dotProduct
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, hu, zero_mul, add_zero]

lemma entry_round_le (x : Sph) (i j : Fin 3) : |round (i,j) x| ≤ 2 := by
  rw [round_entry]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h : |if i = j then (1:ℝ) else 0| ≤ 1 := by split <;> norm_num
  linarith only [h, mul_le_mul (abs_coord_le x i) (abs_coord_le x j) (abs_nonneg _) zero_le_one]

lemma cofactor_entry_le (T : M) (x : Sph) (i j : Fin 3) :
    |cofactor T (i,j) x| ≤ 7 * ‖T‖ := by
  rw [cofactor, Scalar.sub_apply, Scalar.mul_apply]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul (((Sky.tr T).norm_value x).trans (trace_norm T))
    (entry_round_le x i j) (abs_nonneg _) (by positivity)) (entry_abs T x i j)).trans_eq (by ring)

lemma inverseEntry_le (h : ‖T‖ ≤ 1/24) (x : Sph) (i j : Fin 3) :
    |inverseEntry T x i j| ≤ 2 := by
  unfold inverseEntry
  refine (abs_add_le _ _).trans ?_
  have hi : |if i = j then (1:ℝ) else 0| ≤ 1 := by split <;> norm_num
  linarith only [hi, cofactor_entry_le T x i j, h]

lemma cofactor_trace (T : M) : Sky.tr (cofactor T) = Sky.tr T := by
  ext x
  have he : Sky.tr (cofactor T) x = Sky.tr T x * Sky.tr round x - Sky.tr T x := by
    simp only [cofactor, Sky.tr, Fin.sum_univ_three, Scalar.add_apply, Scalar.sub_apply,
      Scalar.mul_apply]
    ring
  rw [he, round_trace]
  ring

lemma inverseEntry_measurable (T : M) (i j : Fin 3) :
    AEStronglyMeasurable (fun x => inverseEntry T x i j) skyMeasure :=
  aestronglyMeasurable_const.add (cofactor T (i,j)).sf.continuous.aestronglyMeasurable

lemma abs_sum3_le {f : Fin 3 → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ 3 * c :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq
    (by simp))

namespace Gradient

variable (D : Gradient)

/-- The Christoffel difference with the first index lowered. -/
def lowered (T : M) (x : Sph) (l i j : Fin 3) :=
  (D.covD T x i j l + D.covD T x j i l - D.covD T x l i j) / 2

/-- The difference of the Levi-Civita connections of `h` and `γ`. -/
def christoffel (T : M) (x : Sph) (l i j : Fin 3) :=
  ∑ b, inverseEntry T x l b * D.lowered T x b i j

lemma lowered_bound (T : M) (x : Sph) (l i j : Fin 3) :
    |D.lowered T x l i j| ≤ 5 * D.size T x := by
  rw [lowered, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (D.covD_bound T x i j l) (D.covD_bound T x j i l)))
    (D.covD_bound T x l i j))
  linarith only [he, (D.size_bound T).nonneg x]

lemma christoffel_bound (h : ‖T‖ ≤ 1/24) (x : Sph) (l i j : Fin 3) :
    |D.christoffel T x l i j| ≤ 30 * D.size T x := by
  refine (abs_sum3_le (c := 2 * (5 * D.size T x)) fun b => ?_).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul (inverseEntry_le h x l b) (D.lowered_bound T x b i j)
    (abs_nonneg _) (by norm_num)

lemma christoffel_delta (T : M) (x : Sph) (l i j : Fin 3) :
    D.christoffel T x l i j - D.lowered T x l i j =
      ∑ b, cofactor T (l,b) x * D.lowered T x b i j := by
  simp [christoffel, inverseEntry, add_mul, Finset.sum_add_distrib, ite_mul]

lemma christoffel_error (T : M) (x : Sph) (l i j : Fin 3) :
    |D.christoffel T x l i j - D.lowered T x l i j| ≤ 105 * ‖T‖ * D.size T x := by
  rw [D.christoffel_delta]
  refine (abs_sum3_le (c := 7 * ‖T‖ * (5 * D.size T x)) fun b => ?_).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul (cofactor_entry_le T x l b) (D.lowered_bound T x b i j)
    (abs_nonneg _) (by positivity)

lemma lowered_measurable (T : M) (l i j : Fin 3) :
    AEStronglyMeasurable (fun x => D.lowered T x l i j) skyMeasure := by
  simp only [lowered, div_eq_mul_inv]
  exact (((D.covD_measurable T i j l).add (D.covD_measurable T j i l)).sub
    (D.covD_measurable T l i j)).mul aestronglyMeasurable_const

lemma christoffel_measurable (T : M) (l i j : Fin 3) :
    AEStronglyMeasurable (fun x => D.christoffel T x l i j) skyMeasure := by
  have h (b : Fin 3) := (inverseEntry_measurable T l b).mul (D.lowered_measurable T b i j)
  simp only [christoffel, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

/-- The contracted linear part of the connection difference. -/
def contracted (T : M) (x : Sph) (l : Fin 3) :=
  D.divTensor T x l - D.gradTrace T x l

lemma lowered_trace (h : Covariant T) (x : Sph) (l : Fin 3) :
    ∑ i, (D.lowered T x l i i - D.lowered T x i l i) = D.contracted T x l := by
  unfold contracted divTensor gradTrace
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold lowered
  rw [D.covD_symm h x i l i]
  ring

lemma contracted_tangent (h : Covariant T) :
    ∀ᵐ x ∂skyMeasure, ∑ l, pt x l * D.contracted T x l = 0 := by
  filter_upwards [D.divTensor_tangent h, D.gradTrace_tangent h] with x hx hy
  simp only [contracted, mul_sub, Finset.sum_sub_distrib, hx, hy, sub_zero]

lemma contracted_bound (T : M) (x : Sph) (l : Fin 3) :
    |D.contracted T x l| ≤ 18 * D.size T x :=
  ((abs_sub _ _).trans (add_le_add (D.divTensor_bound _ _ _) (D.gradTrace_bound _ _ _))).trans_eq
    (by ring)

lemma contracted_integrable (T : M) (l : Fin 3) :
    Integrable (fun x => D.contracted T x l) skyMeasure :=
  (D.divTensor_integrable T l).sub (D.gradTrace_integrable T l)

lemma contracted_integral (h : Covariant T) (l : Fin 3) :
    (∫ x, D.contracted T x l ∂skyMeasure) = -(∫ x, pt x l * Sky.tr T x ∂skyMeasure) := by
  unfold contracted
  rw [integral_sub (D.divTensor_integrable _ _) (D.gradTrace_integrable _ _),
    D.divTensor_integral h, D.gradTrace_integral h]
  ring

lemma contracted_constant (T : M) :
    (∫ x, ∑ l, D.op 1 x l * D.contracted T x l ∂skyMeasure) = 0 := by
  rw [D.constant]
  simp

lemma contracted_direction (h : Covariant T) (i : Fin 3) :
    (∫ x, ∑ l, D.op (Sky.direction i) x l * D.contracted T x l ∂skyMeasure) =
      -(∫ x, pt x i * Sky.tr T x ∂skyMeasure) := by
  rw [← D.contracted_integral h]
  refine integral_congr_ae ?_
  filter_upwards [D.contracted_tangent h, D.direction i] with x hx hy
  simp only [hy, coordGradient, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  change (∑ l, EuclideanSpace.single i (1:ℝ) l * D.contracted T x l) -
    pt x i * (∑ l, pt x l * D.contracted T x l) = _
  rw [hx, mul_zero, sub_zero]
  simp

end Gradient


end NullPenrose.Uniformization.Bondi
