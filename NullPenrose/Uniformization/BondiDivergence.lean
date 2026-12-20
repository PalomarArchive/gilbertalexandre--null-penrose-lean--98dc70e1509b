module

public import NullPenrose.Uniformization.BondiGradient

/-!
# Weak divergence tests in the inverse angular metric

The L² form of the change-of-metric error gains one full angular
deviation. Fixed-gradient testing recovers the actual translation
projection of the connection.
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

variable {A : M} {w : OneForm}


lemma pairNorm_integrable (w y : OneForm) :
    Integrable (fun x => ‖w x‖ * ‖y x‖) skyMeasure :=
  (Lp.memLp w).norm.integrable_mul (Lp.memLp y).norm

lemma pairNorm_le (w y : OneForm) :
    (∫ x, ‖w x‖ * ‖y x‖ ∂skyMeasure) ≤ ‖w‖ * ‖y‖ := by
  have hp : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_norm_le_Lp_mul_Lq hp (by simpa using Lp.memLp w :
    MemLp (fun x => w x) (ENNReal.ofReal 2) skyMeasure)
    (by simpa using Lp.memLp y : MemLp (fun x => y x) (ENNReal.ofReal 2) skyMeasure)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← norm_sq_form,
    Real.sqrt_sq (norm_nonneg _)] using h

lemma dualPair_continuous (A : M) :
    Continuous (fun z : Sph × Fit.E3 × Fit.E3 => dualPair A z.1 z.2.1 z.2.2) := by
  have h : Continuous (fun z : Sph × Fit.E3 × Fit.E3 =>
      mat (cofactor A) z.1 (ofLpL z.2.1)) :=
    ((mat_cont _).comp continuous_fst).clm_apply
      (ofLpL.continuous.comp (continuous_fst.comp continuous_snd))
  change Continuous (fun z : Sph × Fit.E3 × Fit.E3 =>
    mat (cofactor A) z.1 (ofLpL z.2.1) ⬝ᵥ ofLpL z.2.2)
  unfold dotProduct
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h).mul
    ((continuous_apply i).comp (ofLpL.continuous.comp (continuous_snd.comp continuous_snd)))

lemma dualPair_integrable (A : M) (w y : OneForm) :
    Integrable (fun x => dualPair A x (w x) (y x)) skyMeasure := by
  have hm := (dualPair_continuous A).comp_aestronglyMeasurable
    (measurable_id.aestronglyMeasurable.prodMk ((form_integrable w).aestronglyMeasurable.prodMk (form_integrable y).aestronglyMeasurable))
  refine Integrable.mono' ((pairNorm_integrable w y).const_mul (9 * ‖cofactor A‖))
    hm (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact (metric_pair_bound _ _ _ _).trans_eq (mul_assoc _ _ _)

lemma dualPair_integral_error (A : M) {y : OneForm} (hy : Tangent y) (w : OneForm) :
    ‖(∫ x, dualPair A x (y x) (w x) ∂skyMeasure) - inner ℝ y w‖ ≤
      12 * ‖A - round‖ * (‖y‖ * ‖w‖) := by
  rw [L2.inner_def, ← integral_sub (dualPair_integrable _ _ _) (L2.integrable_inner _ _)]
  refine (norm_integral_le_of_norm_le
    ((pairNorm_integrable y w).const_mul (12 * ‖A - round‖)) ?_).trans ?_
  · filter_upwards [hy] with x hx
    exact dualPair_error A hx _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (pairNorm_le _ _) (by positivity)

lemma coordGradient_norm (x : Sph) (i : Fin 3) : ‖coordGradient x i‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [coordGradient, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, EuclideanSpace.inner_single_left, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left,
    mem_sphere_zero_iff_norm.mp x.property]
  simp
  nlinarith [sq_nonneg ((x:Fit.E3) i)]

lemma Gradient.direction_norm (D : Gradient) (i : Fin 3) :
    ‖D.op (Sky.direction i)‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [norm_sq_form]
  refine (integral_mono_ae (form_square_integrable _) (integrable_const 1) ?_).trans_eq (by simp)
  filter_upwards [D.direction i] with x hx
  rw [hx]
  exact pow_le_one₀ (norm_nonneg _) (coordGradient_norm x i)

lemma Gradient.direction_inner (D : Gradient) (hw : Tangent w) (i : Fin 3) :
    inner ℝ (D.op (Sky.direction i)) w = P w i := by
  rw [L2.inner_def, (P_gradient hw i).2]
  exact integral_congr_ae ((D.direction i).mono fun _ hx => by simp only [hx])

/-- Divergence against every regular angular test. The area form is
fixed along a luminosity end. -/
def WeakDivergence (D : Gradient) (A : M) (w : OneForm) (q : Dual) : Prop :=
  ∀ f, q f = -(∫ x, dualPair A x (D.op f x) (w x) ∂skyMeasure)

variable {D : Gradient} {q : Dual}

theorem WeakDivergence.norm (h : WeakDivergence D A w q) (ha : ‖A - round‖ ≤ 1/24) :
    ‖q‖ ≤ 2 * ‖D.op‖ * ‖w‖ := by
  refine q.opNorm_le_bound (by positivity) fun f => ?_
  rw [h f, norm_neg]
  have he := dualPair_integral_error A (D.tangent f) w
  have hb := mul_le_mul_of_nonneg_right ha (mul_nonneg (norm_nonneg (D.op f)) (norm_nonneg w))
  have hi := norm_inner_le_norm (D.op f) w (𝕜 := ℝ)
  have hd := mul_le_mul_of_nonneg_right (D.op.le_opNorm f) (norm_nonneg w)
  linarith only [norm_le_norm_sub_add (∫ x, dualPair A x (D.op f x) (w x) ∂skyMeasure)
    (inner ℝ (D.op f) w), he, hb, hi, hd, mul_nonneg (norm_nonneg (D.op f)) (norm_nonneg w)]

lemma WeakDivergence.constant (h : WeakDivergence D A w q) : q 1 = 0 := by
  rw [h, D.constant]
  have he : (fun x => dualPair A x ((0 : OneForm) x) (w x)) =ᵐ[skyMeasure] fun _ => 0 := by
    exact Eventually.of_forall fun _ => by simp [dualPair]
  rw [integral_congr_ae he, integral_zero, neg_zero]

lemma WeakDivergence.direction (h : WeakDivergence D A w q) (hw : Tangent w) (i : Fin 3) :
    ‖q (Sky.direction i) + P w i‖ ≤ 12 * ‖A - round‖ * ‖w‖ := by
  have he := dualPair_integral_error A (D.tangent (Sky.direction i)) w
  rw [D.direction_inner hw] at he
  rw [h, neg_add_eq_sub, norm_sub_rev]
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg w) (D.direction_norm i)) (by positivity))

theorem WeakDivergence.low (h : WeakDivergence D A w q) (hw : Tangent w) :
    LowModes q (12 * (‖P w‖ + ‖A - round‖ * ‖w‖)) := by
  refine ⟨by rw [h.constant, norm_zero]; positivity, fun i => ?_⟩
  have hi := PiLp.norm_apply_le (P w) i
  have hn := norm_sub_le (q (Sky.direction i) + P w i) (P w i)
  rw [add_sub_cancel_right] at hn
  linarith only [hi, hn, h.direction hw i, norm_nonneg (P w)]

end NullPenrose.Uniformization.Bondi
