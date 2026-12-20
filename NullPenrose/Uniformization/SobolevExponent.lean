module

public import NullPenrose.Uniformization.CZGreen

/-!
# Finite Sobolev exponents on the sky

The scalar exponent is an arbitrary real `p > 2`, with conjugate
`q` and Morrey exponent `1 - 2/p`. Continuous functions are mapped
into genuine `Lp` spaces on the normalized sky.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon
open scoped ENNReal

abbrev Index := Ioi (2 : ℝ)

variable (p : Index)

lemma gt_two : 2 < p.val := p.property
lemma gt_one : 1 < p.val := by linarith [gt_two p]
lemma pos : 0 < p.val := by linarith [gt_two p]

def order : ℝ≥0∞ := ENNReal.ofReal p.val

instance : Fact (1 ≤ order p) := ⟨ENNReal.one_le_ofReal.mpr (gt_one p).le⟩

lemma order_ne_zero : order p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pos p)
lemma order_ne_top : order p ≠ ∞ := ENNReal.ofReal_ne_top
@[simp] lemma order_real : (order p).toReal = p.val := ENNReal.toReal_ofReal (pos p).le

lemma order_ge_two : 2 ≤ order p :=
  (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (pos p).le).mpr (by simpa using (gt_two p).le)

def q : ℝ := p.val / (p.val - 1)

lemma q_gt_one : 1 < q p := by
  have := gt_two p
  rw [q, lt_div_iff₀ (by linarith)]
  linarith

lemma q_pos : 0 < q p := by linarith [q_gt_one p]

lemma q_lt_two : q p < 2 := by
  have := gt_two p
  rw [q, div_lt_iff₀ (by linarith)]
  linarith

lemma conjugate : Real.HolderConjugate p.val (q p) := by
  refine Real.holderConjugate_iff.mpr ⟨gt_one p, ?_⟩
  have := pos p
  rw [q, inv_div]
  field_simp
  ring

/-- Morrey exponent for a two-dimensional angular cut. -/
def alpha : Exponent := ⟨1 - 2/p.val, by
  have hp := pos p
  constructor
  · exact sub_pos.mpr ((div_lt_one hp).mpr (gt_two p))
  · exact sub_lt_self _ (by positivity)⟩

/-- Exponent left over after integrating the singularity in the conjugate power. -/
def beta : Exponent := ⟨2 - q p, by constructor <;> linarith [q_gt_one p, q_lt_two p]⟩

lemma alpha_eq : (beta p).val * (1/q p) = (alpha p).val := by
  have h := (Real.holderConjugate_iff.mp (conjugate p)).2
  have hq := q_pos p
  change (2 - q p) * (1/q p) = 1 - 2/p.val
  rw [one_div, sub_mul, mul_inv_cancel₀ hq.ne', div_eq_mul_inv]
  linarith

abbrev Space (E : Type*) [NormedAddCommGroup E] := Lp E (order p) skyMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ambient continuous functions viewed in the fixed `Lᵖ` space. -/
def includeC : C(Sph, E) →L[ℝ] Space p E := ContinuousMap.toLp (order p) skyMeasure ℝ

lemma includeC_ae (f : C(Sph, E)) : (includeC p f : Sph → E) =ᵐ[skyMeasure] f :=
  ContinuousMap.coeFn_toLp skyMeasure f

lemma norm_includeC (f : C(Sph, E)) :
    ‖includeC p f‖ = (∫ x, ‖f x‖ ^ p.val ∂skyMeasure) ^ (1/p.val) := by
  rw [Lp.norm_def, eLpNorm_congr_ae (includeC_ae p f), toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (order_ne_zero p) (order_ne_top p)
      f.continuous.aestronglyMeasurable, order_real, one_div]

lemma norm_includeC_le (f : C(Sph, E)) : ‖includeC p f‖ ≤ ‖f‖ := by
  have hp := pos p
  have hi : Integrable (fun x => ‖f x‖ ^ p.val) skyMeasure :=
    int_power f.continuous.norm hp.le
  have h := integral_mono hi (integrable_const (‖f‖ ^ p.val)) fun x =>
    Real.rpow_le_rpow (norm_nonneg _) (f.norm_coe_le_norm x) hp.le
  rw [integral_const, probReal_univ, one_smul] at h
  rw [norm_includeC]
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h
    (by positivity : 0 ≤ 1/p.val)).trans_eq ?_
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

lemma norm_includeC_real (f : SF) :
    ‖includeC p f‖ = (∫ x, |f x| ^ p.val ∂skyMeasure) ^ (1/p.val) := norm_includeC p f

lemma mem_conjugate {k : Sph → ℝ} (hk : AEStronglyMeasurable k skyMeasure)
    (hk₀ : ∀ y, 0 ≤ k y) (hi : Integrable (fun y => k y ^ q p) skyMeasure) :
    MemLp k (ENNReal.ofReal (q p)) skyMeasure := by
  rw [← integrable_norm_rpow_iff hk (ENNReal.ofReal_ne_zero_iff.mpr (q_pos p))
    ENNReal.ofReal_ne_top]
  simpa only [Real.norm_of_nonneg (hk₀ _), ENNReal.toReal_ofReal (q_pos p).le] using hi

/-- Hölder estimate against an integrable conjugate power. -/
lemma pairing (f : SF) {k : Sph → ℝ} (hk : AEStronglyMeasurable k skyMeasure)
    (hk₀ : ∀ y, 0 ≤ k y) (hi : Integrable (fun y => k y ^ q p) skyMeasure) :
    (∫ y, |f y| * k y ∂skyMeasure) ≤
      ‖includeC p f‖ * (∫ y, k y ^ q p ∂skyMeasure) ^ (1/q p) := by
  rw [norm_includeC_real]
  have hf : MemLp f (order p) skyMeasure := ContinuousMap.memLp skyMeasure ℝ f
  exact integral_mul_le_Lp_mul_Lq_of_nonneg (conjugate p)
    (.of_forall fun _ => abs_nonneg _) (.of_forall hk₀) hf.abs (mem_conjugate p hk hk₀ hi)

/-- The checked singular integral estimate in the norm used below. -/
theorem rise_bounded :
    ∃ K > 0, ∀ F : V3 → ℝ, ∀ hF : ContDiff ℝ 1 F, ∀ i : Fin 3,
      ‖includeC p (rise i hF)‖ ≤ K * ‖includeC p (trace F hF.continuous)‖ := by
  obtain ⟨K, hK, h⟩ := rise_lp (gt_two p)
  refine ⟨K ^ (1/p.val), by positivity, fun F hF i => ?_⟩
  have hp := pos p
  rw [norm_includeC, norm_includeC_real, ← Real.mul_rpow hK.le
    (integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (h F hF i) (by positivity)

end

end NullPenrose.Uniformization.Sobolev
