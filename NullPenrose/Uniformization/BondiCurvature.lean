module

public import NullPenrose.Uniformization.BondiRicciEstimate

/-!
# The curvature estimates in the angular dual

We estimate the tested Ricci identity in the full dual and on the
four fixed translation modes. In the latter case the first variation
only contributes the trace of the metric perturbation. Its integral
is quadratic by the luminosity determinant.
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

variable {A : M} {D : Gradient} {q : Dual}

/-- The integrated Ricci identity against all angular tests. -/
def WeakCurvature (D : Gradient) (A : M) (q : Dual) : Prop :=
  ∀ f, Avg (D.curvatureTest (A - round) f) (2 * q f)

namespace Gradient

variable (D : Gradient)

def remainderCost :=
  9 + 296460 * D.variationCost ^ 2 + 17010 * ‖D.op‖ * D.cost

lemma remainderCost_pos : 0 < D.remainderCost := by
  unfold remainderCost
  have := D.cost_pos
  positivity

def curvatureCost :=
  D.remainderCost * (1 + ‖(1:Scalar)‖ + ‖Sky.direction‖) + 54 * ‖D.op‖ * D.cost + 9

lemma curvatureCost_pos : 0 < D.curvatureCost := by
  unfold curvatureCost
  have := D.cost_pos
  have := D.remainderCost_pos
  positivity

end Gradient

namespace WeakCurvature

theorem expansion (h : WeakCurvature D A q) (ha : Covariant A) (hu : UnitArea A)
    (hs : ‖A - round‖ ≤ 1/24) (f : Scalar) :
    ‖2 * q f + ∫ x, D.principalTest (A - round) f x ∂skyMeasure‖ ≤
      D.remainderCost * ‖f‖ * ‖A - round‖ ^ 2 := by
  let T := A - round
  let M (x : Sph) := D.variationSize T x
  let N (x : Sph) := ‖D.op f x‖ * D.size T x
  have hm := D.variation_bound T
  have hn := (Majorant.form (D.op f)).mono (D.op.le_opNorm f)
  have hM : Integrable (fun x => M x * M x) skyMeasure := hm.product hm
  have hN : Integrable N skyMeasure := hn.product (D.size_bound T)
  have hi : Integrable (fun x => 9 * ‖T‖ ^ 2 + 296460 * (M x * M x)) skyMeasure :=
    (integrable_const _).add (hM.const_mul _)
  have hh := (h f)
  rw [← hh.eq, ← integral_add hh.int (D.principal_integrable _ _)]
  refine (norm_integral_le_of_norm_le
    ((hi.const_mul ‖f‖).add (hN.const_mul (17010 * ‖T‖)))
    (Eventually.of_forall fun x => D.error_pointwise ha hu rfl hs f x)).trans ?_
  rw [integral_add' (hi.const_mul _) (hN.const_mul _), integral_const_mul,
    integral_add (integrable_const _) (hM.const_mul _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_const_mul]
  have h₁ : (∫ x, M x * M x ∂skyMeasure) ≤
      (D.variationCost * ‖T‖) * (D.variationCost * ‖T‖) := hm.product_le hm
  have h₂ : (∫ x, N x ∂skyMeasure) ≤ (‖D.op‖ * ‖f‖) * (D.cost * ‖T‖) :=
    hn.product_le (D.size_bound T)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left h₁ (by norm_num : 0 ≤ (296460:ℝ))) _)
      (norm_nonneg f)) (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 17010 * ‖T‖))).trans_eq ?_
  unfold T Gradient.remainderCost
  ring

lemma half_estimate (h : WeakCurvature D A q) (ha : Covariant A) (hu : UnitArea A)
    (hs : ‖A - round‖ ≤ 1/24) (f : Scalar) :
    2 * ‖q f‖ ≤ D.remainderCost * ‖f‖ * ‖A - round‖ ^ 2 +
      ‖∫ x, D.principalTest (A - round) f x ∂skyMeasure‖ := by
  have hx := norm_sub_le
    (2 * q f + ∫ x, D.principalTest (A - round) f x ∂skyMeasure)
    (∫ x, D.principalTest (A - round) f x ∂skyMeasure)
  rw [add_sub_cancel_right, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hx
  exact hx.trans (add_le_add_left (h.expansion ha hu hs f) _)

theorem norm (h : WeakCurvature D A q) (ha : Covariant A) (hu : UnitArea A)
    (hs : ‖A - round‖ ≤ 1/24) :
    ‖q‖ ≤ D.curvatureCost * ‖A - round‖ := by
  have h₁ := D.remainderCost_pos
  have h₂ := D.cost_pos
  refine q.opNorm_le_bound (mul_nonneg D.curvatureCost_pos.le (norm_nonneg _)) fun f => ?_
  have hb := (h.half_estimate ha hu hs f).trans
    (add_le_add_right (D.principal_bound _ _) _)
  refine (show ‖q f‖ ≤ 2 * ‖q f‖ by linarith [norm_nonneg (q f)]).trans
    (hb.trans ?_)
  have ht := mul_le_mul_of_nonneg_left
    (show ‖A - round‖ ^ 2 ≤ ‖A - round‖ from pow_le_of_le_one (norm_nonneg _)
      (by linarith) (by norm_num)) (show 0 ≤ D.remainderCost * ‖f‖ by positivity)
  refine (add_le_add_left ht _).trans ?_
  unfold Gradient.curvatureCost
  linarith only [mul_nonneg
    (mul_nonneg (mul_nonneg h₁.le (add_nonneg (norm_nonneg (1:Scalar))
      (norm_nonneg Sky.direction))) (norm_nonneg (A - round))) (norm_nonneg f),
      mul_nonneg (norm_nonneg (A - round)) (norm_nonneg f)]

theorem low (h : WeakCurvature D A q) (ha : Covariant A) (hu : UnitArea A)
    (hs : ‖A - round‖ ≤ 1/24) : LowModes q (D.curvatureCost * ‖A - round‖ ^ 2) := by
  have h₁ := D.remainderCost_pos
  have h₂ := D.cost_pos
  have bound (f : Scalar) (hf : ‖f‖ ≤ 1 + ‖(1:Scalar)‖ + ‖Sky.direction‖)
      (hp : ‖∫ x, D.principalTest (A - round) f x ∂skyMeasure‖ ≤ 9 * ‖A - round‖ ^ 2) :
      ‖q f‖ ≤ D.curvatureCost * ‖A - round‖ ^ 2 := by
    have hb := (h.half_estimate ha hu hs f).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf h₁.le) (sq_nonneg _)) hp)
    unfold Gradient.curvatureCost
    linarith only [hb, norm_nonneg (q f), mul_nonneg (mul_nonneg (norm_nonneg D.op)
      h₂.le) (sq_nonneg ‖A - round‖)]
  constructor
  · refine bound 1 (by linarith [norm_nonneg Sky.direction]) ?_
    unfold Gradient.principalTest
    rw [D.contracted_constant, norm_zero]
    positivity
  intro i
  refine bound (Sky.direction i) ((norm_le_pi_norm Sky.direction _).trans
    (le_add_of_nonneg_left (by positivity))) ?_
  unfold Gradient.principalTest
  rw [D.contracted_direction (perturbation ha), norm_neg]
  refine (norm_integral_le_of_norm_le (integrable_const (‖Sky.tr (A - round)‖))
    (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_coord_le x i)).trans
      ((Sky.tr (A - round)).norm_value x)
  rw [integral_const, probReal_univ, one_smul]
  exact area_trace_norm ha hu

end WeakCurvature


end NullPenrose.Uniformization.Bondi
