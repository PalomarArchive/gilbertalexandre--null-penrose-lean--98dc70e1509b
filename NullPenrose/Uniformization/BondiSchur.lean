module

public import NullPenrose.Uniformization.BondiAndAdSLimits

/-!
# Integral operators for the luminosity equations

We use the positive-kernel version of the Schur test. The row and
column estimates retain their constants and need no continuity of
the input. All norm integrals carry explicit integrability proofs.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

variable {μ : Measure ℝ}

/-- The scalar estimate behind the weighted Cauchy–Schwarz inequality. -/
private lemma cross_le {A B D P : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hP : 0 < P)
    (h : P * B ^ 2 ≤ A * D) (z : ℝ) : 2 * z * B ≤ z ^ 2 / P * A + D := by
  rcases hA.eq_or_lt with he|ha
  · rw [← he, zero_mul] at h
    have h0 : B = 0 := by
      by_contra hn; exact h.not_gt (mul_pos hP (sq_pos_of_ne_zero hn))
    rw [h0, ← he, mul_zero, mul_zero, zero_add]
    exact hD
  apply le_of_mul_le_mul_left _ (mul_pos hP ha)
  have hd := mul_le_mul_of_nonneg_left h hP.le
  calc
    _ ≤ z ^ 2 * A ^ 2 + P * (A * D) := by nlinarith [sq_nonneg (z*A - P*B)]
    _ = _ := by field_simp

/-- An integral estimate with a prescribed positive upper bound on
the mass of the first factor. Integrability of the mixed term follows. -/
theorem square_integral_le {a b d : ℝ → ℝ} {P : ℝ} (hp : 0 < P)
    (ha : Integrable a μ) (hb : AEStronglyMeasurable b μ) (hd : Integrable d μ)
    (ha0 : ∀ᵐ y ∂μ, 0 ≤ a y) (hd0 : ∀ᵐ y ∂μ, 0 ≤ d y)
    (hm : (∫ y, a y ∂μ) ≤ P) (h : ∀ᵐ y ∂μ, P * b y ^ 2 ≤ a y * d y) :
    Integrable b μ ∧ (∫ y, b y ∂μ) ^ 2 ≤ ∫ y, d y ∂μ := by
  have hi : Integrable b μ := by
    refine ((ha.const_mul (1/P)).add hd).mono' hb ?_
    filter_upwards [ha0,hd0,h] with y h₁ h₂ h₃
    have hu := cross_le h₁ h₂ hp h₃ 1
    have hl := cross_le h₁ h₂ hp h₃ (-1)
    rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
    constructor <;> nlinarith
  let z := ∫ y, b y ∂μ
  have he : (∫ y, 2 * z * b y ∂μ) ≤ ∫ y, z ^ 2 / P * a y + d y ∂μ := by
    apply integral_mono_ae (hi.const_mul _) ((ha.const_mul _).add hd)
    filter_upwards [ha0,hd0,h] with y h₁ h₂ h₃
    exact cross_le h₁ h₂ hp h₃ z
  rw [integral_add (ha.const_mul _) hd, integral_const_mul, integral_const_mul] at he
  have hu := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ z ^ 2 / P)
  rw [div_mul_cancel₀ _ hp.ne'] at hu
  refine ⟨hi, ?_⟩
  change z ^ 2 ≤ _
  change 2 * z * z ≤ _ at he
  linarith

variable [SFinite μ]

/-- Fubini's theorem with a uniform column bound. The first conclusion
retains absolute convergence of the full double integral. -/
theorem kernel_one {K : ℝ → ℝ → ℝ} {C : ℝ}
    (hmeas : Measurable (Function.uncurry K))
    (hcol : ∀ᵐ y ∂μ, (∀ᵐ x ∂μ, 0 ≤ K x y) ∧ Integrable (fun x => K x y) μ ∧
      (∫ x, K x y ∂μ) ≤ C)
    {f : ℝ → ℝ} (hf : Integrable f μ) (hn : ∀ᵐ y ∂μ, 0 ≤ f y) :
    Integrable (fun z : ℝ × ℝ => K z.1 z.2 * f z.2) (μ.prod μ) ∧
    Integrable (fun x => ∫ y, K x y * f y ∂μ) μ ∧
    (∫ x, ∫ y, K x y * f y ∂μ ∂μ) ≤ C * ∫ y, f y ∂μ := by
  let F := fun z : ℝ × ℝ => K z.1 z.2 * f z.2
  have hm : AEStronglyMeasurable F (μ.prod μ) :=
    hmeas.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  have he : ∀ᵐ y ∂μ, (∫ x, F (x,y) ∂μ) ≤ C * f y := by
    filter_upwards [hcol,hn] with y hy hy'
    dsimp only [F]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hy.2.2 hy'
  have hi : Integrable F (μ.prod μ) := by
    refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
    · filter_upwards [hcol] with y hy
      exact hy.2.1.mul_const (f y)
    refine (hf.const_mul C).mono' hm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hcol,hn,he] with y hy hy' hle
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hle
    filter_upwards [hy.1] with x hx
    exact Real.norm_of_nonneg (mul_nonneg hx hy')
  refine ⟨hi, hi.integral_prod_left, ?_⟩
  rw [← integral_const_mul]
  exact (integral_integral_swap (f := fun x y => K x y * f y) hi).trans_le
    (integral_mono_ae hi.integral_prod_right (hf.const_mul _) he)

/-- Schur's weighted test on the real line. The same constant in both
bounds gives the squared constant in the energy estimate. -/
theorem kernel_two {K : ℝ → ℝ → ℝ} {w f : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C) (hk : Measurable (Function.uncurry K)) (hw : Measurable w)
    (hw0 : ∀ᵐ x ∂μ, 0 < w x)
    (hrow : ∀ᵐ x ∂μ, (∀ᵐ y ∂μ, 0 ≤ K x y) ∧ Integrable (fun y => K x y * w y) μ ∧
      (∫ y, K x y * w y ∂μ) ≤ C * w x)
    (hcol : ∀ᵐ y ∂μ, (∀ᵐ x ∂μ, 0 ≤ K x y) ∧ Integrable (fun x => K x y * w x) μ ∧
      (∫ x, K x y * w x ∂μ) ≤ C * w y)
    (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun y => f y ^ 2) μ) :
    (∀ᵐ x ∂μ, Integrable (fun y => K x y * f y) μ) ∧
    Integrable (fun x => (∫ y, K x y * f y ∂μ) ^ 2) μ ∧
    (∫ x, (∫ y, K x y * f y ∂μ) ^ 2 ∂μ) ≤ C ^ 2 * ∫ y, f y ^ 2 ∂μ := by
  let L := fun x y => C / w y * (K x y * w x)
  have hm : Measurable (Function.uncurry L) := (measurable_const.div
    (hw.comp measurable_snd)).mul (hk.mul (hw.comp measurable_fst))
  have hc : ∀ᵐ y ∂μ, (∀ᵐ x ∂μ, 0 ≤ L x y) ∧ Integrable (fun x => L x y) μ ∧
      (∫ x, L x y ∂μ) ≤ C ^ 2 := by
    filter_upwards [hw0,hcol] with y hy h
    refine ⟨?_, h.2.1.const_mul _, ?_⟩
    · filter_upwards [hw0,h.1] with x hx hxy
      unfold L
      positivity
    unfold L
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h.2.2 (by positivity : 0 ≤ C / w y)).trans_eq
      (by field_simp)
  obtain ⟨hF, hL, hL'⟩ := kernel_one hm hc hi (Eventually.of_forall fun _ => sq_nonneg _)
  have he : ∀ᵐ x ∂μ, Integrable (fun y => K x y * f y) μ ∧
      (∫ y, K x y * f y ∂μ) ^ 2 ≤ ∫ y, L x y * f y ^ 2 ∂μ := by
    filter_upwards [hw0,hrow,hF.prod_right_ae] with x hx h hix
    have hb : Measurable (K x) := hk.comp (measurable_const.prodMk measurable_id)
    refine square_integral_le (mul_pos hC hx) h.2.1 (hb.aestronglyMeasurable.mul hf)
      hix ?_ ?_ h.2.2 ?_
    · filter_upwards [hw0,h.1] with y hy hxy
      exact mul_nonneg hxy hy.le
    · filter_upwards [hw0,h.1] with y hy hxy
      unfold L
      positivity
    · filter_upwards [hw0] with y hy
      change C * w x * (K x y * f y) ^ 2 ≤ K x y * w y * (L x y * f y ^ 2)
      unfold L
      exact le_of_eq (by field_simp)
  have hm' : AEStronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2 * f z.2) (μ.prod μ) :=
    hk.aestronglyMeasurable.mul hf.comp_snd
  have hs : Integrable (fun x => (∫ y, K x y * f y ∂μ) ^ 2) μ := by
    refine hL.mono' (hm'.integral_prod_right'.pow 2) ?_
    filter_upwards [he] with x h
    exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le h.2
  exact ⟨he.mono fun _ h => h.1, hs,
    (integral_mono_ae hs hL (he.mono fun _ h => h.2)).trans hL'⟩

end NullPenrose.Uniformization.Bondi
