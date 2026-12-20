module

public import NullPenrose.Potential.SphereSchauderBootstrap

/-!
# A half-Hölder estimate for the derivative of the sky Green operator

The derivative formula from `SphereSchauderKernel` gives continuity. To
preserve the exponent, compare derivatives cut off at the separation of
the base points. Subtract the *same* source value from the two integrands.
Outside twice the separation the second derivative bound gives an
integrable radial majorant. Inside, the area of the cap cancels the inverse
square of the cutoff. The integral of the subtracted constant is controlled
by rotation invariance.
-/

@[expose] public section

namespace NullPenrose.Potential.Schauder

noncomputable section

open Real MeasureTheory Set Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

/-- The radial integral for the far part of the difference of derivatives. -/
theorem integral_far_five_halves (x : Sph) {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    Integrable (fun y : Sph => indicator (Ioi R) (fun ρ => (ρ ^ 2 * Real.sqrt ρ)⁻¹)
      ‖(y : Fit.E3) - x‖) skyMeasure ∧
      ∫ y, indicator (Ioi R) (fun ρ => (ρ ^ 2 * Real.sqrt ρ)⁻¹) ‖(y : Fit.E3) - x‖
        ∂skyMeasure ≤ (Real.sqrt R)⁻¹ := by
  have hc : ContinuousOn (fun ρ : ℝ => ρ ^ (-(3 / 2 : ℝ))) (Icc R 2) := by
    intro ρ hρ
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (hR.trans_le hρ.1)))).continuousWithinAt
  obtain ⟨h₁, h₂⟩ := integral_far_le x hR.le hR2
    (k := fun ρ => (ρ ^ 2 * Real.sqrt ρ)⁻¹) (m := fun ρ => ρ ^ (-(3 / 2 : ℝ)))
    (by fun_prop) (fun ρ hρ => by positivity) (fun ρ hρ => by
      have h : 0 < ρ := hR.trans hρ.1
      rw [Real.rpow_neg h.le, show (3 / 2:ℝ) = 1 + 1/2 by norm_num,
        Real.rpow_add h, Real.rpow_one, ← Real.sqrt_eq_rpow]
      exact le_of_eq (by field_simp))
    ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  refine ⟨h₁, h₂.trans ?_⟩
  rw [integral_rpow (Or.inr ⟨by norm_num, by rw [uIcc_of_le hR2]; exact fun h => hR.not_ge h.1⟩),
    show -(3 / 2:ℝ) + 1 = -(1/2:ℝ) by norm_num, Real.rpow_neg hR.le,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  linarith [show 0 ≤ (Real.sqrt 2)⁻¹ by positivity]

lemma norm_rk1_sub (p q : Fit.E3) :
    ‖rk1 p - rk1 q‖ ≤ (‖p‖ + ‖q‖) * ‖p - q‖ := by
  have he : rk1 p - rk1 q = (innerSL ℝ p).smulRight (p - q) +
      (innerSL ℝ (p - q)).smulRight q := by
    ext1 v
    simp only [rk1_apply, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_sub_left]
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm, innerSL_apply_norm]
  exact le_of_eq (by ring)

def inverted (p : Fit.E3) := (‖p‖ ^ 2)⁻¹ • p

lemma norm_inverted (p : Fit.E3) : ‖inverted p‖ = ‖p‖⁻¹ := by
  by_cases hp : p = 0
  · simp [hp, inverted]
  rw [inverted, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := norm_pos_iff.mpr hp
  field_simp

lemma DK_inverted (p q : Fit.E3) :
    DK p q = (2 * ‖inverted (p - q)‖ ^ 2 - 1) • ContinuousLinearMap.id ℝ Fit.E3 -
      (4:ℝ) • rk1 (inverted (p - q)) := by
  rw [norm_inverted, inv_pow]
  ext1 v
  simp only [DK, inverted, rk1_apply, sub_apply, smul_apply, inner_smul_left,
    RCLike.conj_to_real, smul_smul, ← inv_pow]
  congr 2
  ring

lemma DK_diff_inverted (p p' q : Fit.E3) :
    ‖DK p q - DK p' q‖ ≤ 6 * (‖inverted (p - q)‖ + ‖inverted (p' - q)‖) *
      ‖inverted (p - q) - inverted (p' - q)‖ := by
  rw [DK_inverted, DK_inverted]
  set a := inverted (p - q)
  set b := inverted (p' - q)
  rw [sub_sub_sub_comm, ← sub_smul (2 * ‖a‖ ^ 2 - 1) (2 * ‖b‖ ^ 2 - 1) (ContinuousLinearMap.id ℝ Fit.E3),
    ← smul_sub (4:ℝ) (rk1 a) (rk1 b)]
  refine (norm_sub_le _ _).trans ?_
  have hs : |2 * ‖a‖ ^ 2 - 1 - (2 * ‖b‖ ^ 2 - 1)| ≤
      2 * (‖a‖ + ‖b‖) * ‖a - b‖ := by
    rw [show 2 * ‖a‖ ^ 2 - 1 - (2 * ‖b‖ ^ 2 - 1) =
      2 * (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) by ring, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ 2 * (‖a‖ + ‖b‖))]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b) (by positivity)
  rw [norm_smul (4:ℝ), Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine (add_le_add ((norm_smul_id_le _).trans hs)
    (mul_le_mul_of_nonneg_left (norm_rk1_sub _ _) (by norm_num : (0:ℝ) ≤ 4))).trans ?_
  exact le_of_eq (by ring)

theorem DK_diff_far {p p' q : Fit.E3} (h : 2 * ‖p - p'‖ < ‖q - p‖) :
    ‖DK p q - DK p' q‖ ≤ 36 * ‖p - p'‖ / ‖q - p‖ ^ 3 := by
  have hr : 0 < ‖q - p‖ := lt_of_le_of_lt (by positivity) h
  have hr' : ‖q - p‖ / 2 < ‖q - p'‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub q p' p, norm_sub_rev p p']
  have hr₁ : 0 < ‖p - q‖ := by rwa [norm_sub_rev]
  have hr₂ : 0 < ‖p' - q‖ := by rw [norm_sub_rev]; exact lt_trans (by positivity) hr'
  refine (DK_diff_inverted p p' q).trans ?_
  rw [norm_inverted, norm_inverted, inverted, inverted, norm_inv_sub_inv
    (norm_pos_iff.mp hr₁) (norm_pos_iff.mp hr₂), sub_sub_sub_cancel_right,
    norm_sub_rev p q, norm_sub_rev p' q]
  have hi : ‖q - p'‖⁻¹ ≤ (‖q - p‖ / 2)⁻¹ := by gcongr
  calc
    _ ≤ 6 * (‖q - p‖⁻¹ + (‖q - p‖ / 2)⁻¹) *
        (‖p - p'‖ / (‖q - p‖ * (‖q - p‖ / 2))) := by gcongr
    _ = _ := by field_simp; ring

/-- A uniform coefficient for the cut-off derivative near its pole. -/
def nearC := 5 + 8 * cutM

lemma nearC_pos : 0 < nearC := by unfold nearC; linarith [cutM_pos]

lemma DKc_near {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (p q : Fit.E3) :
    ‖DKc d p q‖ ≤ nearC / d ^ 2 := by
  refine (norm_DKc_le hd p q).trans ?_
  unfold nearC
  field_simp
  nlinarith

variable {f : SF} {H : ℝ} (hf : HolderHalf f H) (hH : 0 ≤ H)
include hf hH

lemma DKc_pair_majorant {x z : Sph} (y : Sph) {d : ℝ} (h : ‖(x : Fit.E3) - z‖ = d)
    (hd : 0 < d) (hd₁ : d ≤ 1) :
    ‖(f y - f x) • (DKc d x y - DKc d z y)‖ ≤
    4 * nearC * H * Real.sqrt d / d ^ 2 *
      indicator (Iic (2 * d)) (fun _ => (1:ℝ)) ‖(y : Fit.E3) - x‖ +
    36 * H * d * indicator (Ioi (2 * d)) (fun ρ => (ρ ^ 2 * Real.sqrt ρ)⁻¹)
      ‖(y : Fit.E3) - x‖ := by
  set ρ := ‖(y : Fit.E3) - x‖
  rw [norm_smul]
  rcases le_or_gt ρ (2*d) with hρ | hρ
  · rw [indicator_of_mem (show ρ ∈ Iic (2*d) from hρ), indicator_of_notMem
      (show ρ ∉ Ioi (2*d) from not_lt.mpr hρ), mul_zero, add_zero, mul_one]
    have hs : Real.sqrt ρ ≤ 2 * Real.sqrt d := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow, Real.sq_sqrt hd.le]
      exact ⟨by positivity, by linarith⟩
    have h₁ := (hf y x).trans (mul_le_mul_of_nonneg_left hs hH)
    have h₂ := (norm_sub_le _ _).trans
      (add_le_add (DKc_near hd hd₁ (x:Fit.E3) y) (DKc_near hd hd₁ (z:Fit.E3) y))
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  · rw [indicator_of_notMem (show ρ ∉ Iic (2*d) from not_le.mpr hρ), indicator_of_mem
      (show ρ ∈ Ioi (2*d) from hρ), mul_zero, zero_add]
    have hz : d < ‖(z : Fit.E3) - y‖ := by
      have ht := norm_sub_le_norm_sub_add_norm_sub (x:Fit.E3) z y
      rw [norm_sub_rev (x:Fit.E3) y, h] at ht
      change ρ ≤ _ at ht
      linarith
    have hx : d < ‖(x:Fit.E3) - y‖ := by rw [norm_sub_rev]; exact lt_trans (by linarith) hρ
    rw [DKc_eq_DK hd hx, DKc_eq_DK hd hz]
    have hh : 2 * ‖(x:Fit.E3) - z‖ < ρ := by rwa [h]
    have h₂ := DK_diff_far (p := (x:Fit.E3)) (p' := z) (q := y) hh
    rw [h] at h₂
    refine (mul_le_mul (hf y x) h₂ (norm_nonneg _) (by positivity)).trans ?_
    change H * Real.sqrt ρ * (36 * d / ρ ^ 3) ≤ _
    have hp : 0 < ρ := lt_trans (by positivity) hρ
    have hs := Real.sqrt_pos.mpr hp
    field_simp
    rw [Real.sq_sqrt hp.le]

theorem DKc_pair_integral {x z : Sph} {d : ℝ} (h : ‖(x : Fit.E3) - z‖ = d)
    (hd : 0 < d) (hd₁ : d ≤ 1) :
    ‖∫ y, (f y - f x) • (DKc d x y - DKc d z y) ∂skyMeasure‖ ≤
      (4 * nearC + 36) * H * Real.sqrt d := by
  obtain ⟨h₁, ha⟩ := integral_cap_one x (R := 2*d) (by positivity)
  obtain ⟨h₂, hb⟩ := integral_far_five_halves x (R := 2*d) (by positivity) (by linarith)
  let A := 4 * nearC * H * Real.sqrt d / d ^ 2
  let B := 36 * H * d
  have hn := nearC_pos
  refine (norm_integral_le_of_norm_le ((h₁.const_mul A).add (h₂.const_mul B))
    (Eventually.of_forall fun y => DKc_pair_majorant hf hH y h hd hd₁)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (h₁.const_mul A) (h₂.const_mul B), integral_const_mul, integral_const_mul]
  have hi : (Real.sqrt (2*d))⁻¹ ≤ (Real.sqrt d)⁻¹ := by
    have : d ≤ 2*d := by linarith
    gcongr
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (show 0 ≤ A by unfold A; positivity))
    (mul_le_mul_of_nonneg_left (hb.trans hi) (show 0 ≤ B by unfold B; positivity))).trans ?_
  have hs := Real.sqrt_pos.mpr hd
  unfold A B
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hd.le]
  ring

/-- The contribution with the same source value subtracted is uniformly
bounded as an ambient operator before projecting the argument. -/
theorem DKc_centered_bound {d : ℝ} (hd : 0 < d) (x : Sph) :
    ‖∫ y, (f y - f x) • DKc d x y ∂skyMeasure‖ ≤
      (6 + 4 * cutM) * H * Real.sqrt 2 := by
  obtain ⟨hi, he⟩ := integral_cap_pow x (R := 2) (by norm_num)
  have hm := cutM_pos
  refine (norm_integral_le_of_norm_le (hi.const_mul ((6 + 4 * cutM) * H))
    (Eventually.of_forall fun y => ?_)).trans ?_
  swap
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hr := norm_sub_le_two y x
  rw [indicator_of_mem (show ‖(y:Fit.E3) - x‖ ∈ Iic 2 from hr), norm_smul]
  rcases (norm_nonneg ((y:Fit.E3) - x)).eq_or_lt with h | h
  · have hxy := sph_eq_of_norm_sub h.symm
    simp [hxy]
  have hk := norm_DKc_le_inv hd (z := (x:Fit.E3)) (y := (y:Fit.E3)) (by rwa [norm_sub_rev])
  rw [norm_sub_rev (x:Fit.E3) y] at hk
  have ht : (2 + 4 * cutM) / ‖(y:Fit.E3) - x‖ ^ 2 + 1 ≤
      (6 + 4 * cutM) / ‖(y:Fit.E3) - x‖ ^ 2 := by
    field_simp
    nlinarith
  refine (mul_le_mul (hf y x) (hk.trans ht) (norm_nonneg _) (by positivity)).trans ?_
  rw [← sqrt_div_sq h]
  exact le_of_eq (by ring)

omit hf hH in
lemma fderiv_nrmE_sph (x : Sph) :
    fderiv ℝ nrmE x = ContinuousLinearMap.id ℝ Fit.E3 - rk1 x := by
  have hs : HasFDerivAt (fun p : Fit.E3 => ‖p‖) (innerSL ℝ (x:Fit.E3)) (x:Fit.E3) := by
    have h := (hasFDerivAt_id (x:Fit.E3)).norm_sq.sqrt (by simp)
    simp [Real.sqrt_sq (norm_nonneg _), two_smul, smul_add, ← add_smul] at h
    norm_num at h
    exact h
  have hi := (hasDerivAt_inv (by rw [norm_sph]; norm_num : ‖(x:Fit.E3)‖ ≠ 0)).comp_hasFDerivAt
    (x:Fit.E3) hs
  have hn := hi.smul (hasFDerivAt_id (x:Fit.E3))
  refine hn.fderiv.trans ?_
  ext1 v
  simp [rk1_apply, sub_eq_add_neg]

omit hf hH in
lemma norm_fderiv_nrmE (x : Sph) : ‖fderiv ℝ nrmE x‖ ≤ 2 := by
  rw [fderiv_nrmE_sph]
  refine (norm_sub_le _ _).trans ((add_le_add ContinuousLinearMap.norm_id_le (norm_rk1_le _)).trans ?_)
  rw [norm_sph]
  norm_num

omit hf hH in
lemma diff_fderiv_nrmE (x z : Sph) :
    ‖fderiv ℝ nrmE x - fderiv ℝ nrmE z‖ ≤ 2 * ‖(x:Fit.E3) - z‖ := by
  rw [fderiv_nrmE_sph, fderiv_nrmE_sph, sub_sub_sub_cancel_left, norm_sub_rev]
  simpa [one_add_one_eq_two] using norm_rk1_sub (x:Fit.E3) z

omit hf hH in
/-- Separation into a centered part and the exactly known integral of a
constant. The center `x` is independent of the evaluation point `z`. -/
lemma DphiC_centered (f : SF) {d : ℝ} (hd : 0 < d) (x z : Sph) :
    DphiC d f z =
      (∫ y, (f y - f x) • DKc d z y ∂skyMeasure).comp (fderiv ℝ nrmE z) +
      f x • (aC d • fderiv ℝ nrmE z) := by
  have h₁ : Integrable (fun y : Sph => (f y - f x) • DKc d z y) skyMeasure :=
    integrable_of_cont ((f.continuous.sub continuous_const).smul (continuous_DKc_right hd z))
  have h₂ : Integrable (fun y : Sph => (1:SF) y • DKc d z y) skyMeasure :=
    integrable_of_cont ((1 : SF).continuous.smul (continuous_DKc_right hd z))
  have he : (∫ y, f y • DKc d z y ∂skyMeasure) =
      (∫ y, (f y - f x) • DKc d z y ∂skyMeasure) +
        f x • ∫ y, (1:SF) y • DKc d z y ∂skyMeasure := by
    have h₂' : Integrable (fun y => f x • ((1:SF) y • DKc d z y)) skyMeasure := h₂.smul (f x)
    rw [← integral_smul, ← integral_add h₁ h₂']
    apply integral_congr_ae
    filter_upwards with y
    simp
    module
  have hm := integral_DKc_one_comp hd (sph_ne_zero z)
  rw [nrmE_sph] at hm
  rw [DphiC, nrmE_sph, he, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, hm]

/-- Variation of the regularized derivative at cutoff equal to separation. -/
theorem DphiC_pair {x z : Sph} {d : ℝ} (h : ‖(x : Fit.E3) - z‖ = d)
    (hd : 0 < d) (hd₁ : d ≤ 1) :
    ‖DphiC d f x - DphiC d f z‖ ≤
      (2 * (4 * nearC + 36) * H + 2 * (6 + 4 * cutM) * H * Real.sqrt 2 +
        2 * ‖f‖) * Real.sqrt d := by
  let Q (s : Sph) := ∫ y, (f y - f x) • DKc d s y ∂skyMeasure
  let P (s : Sph) := fderiv ℝ nrmE s
  have he : DphiC d f x - DphiC d f z =
      (Q x - Q z).comp (P z) + (Q x).comp (P x - P z) +
        f x • (aC d • (P x - P z)) := by
    rw [DphiC_centered f hd x x, DphiC_centered f hd x z]
    simp only [Q, P, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, smul_sub]
    abel
  have hi (s : Sph) : Integrable (fun y : Sph => (f y - f x) • DKc d s y) skyMeasure :=
    integrable_of_cont ((f.continuous.sub continuous_const).smul (continuous_DKc_right hd s))
  have hQ : ‖Q x - Q z‖ ≤ (4 * nearC + 36) * H * Real.sqrt d := by
    unfold Q
    rw [← integral_sub (hi x) (hi z)]
    have heq : (fun y : Sph => (f y - f x) • DKc d x y - (f y - f x) • DKc d z y) =
        (fun y : Sph => (f y - f x) • (DKc d x y - DKc d z y)) :=
      funext fun y => (smul_sub (f y - f x) (DKc d x y) (DKc d z y)).symm
    rw [heq]
    exact DKc_pair_integral hf hH h hd hd₁
  have hP : ‖P x - P z‖ ≤ 2 * Real.sqrt d := by
    refine (diff_fderiv_nrmE x z).trans ?_
    rw [h]
    gcongr
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have ha : ‖aC d‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (abs_aC_le hd).trans (by nlinarith)
  have hm := cutM_pos
  have hn := nearC_pos
  have h₁ := (ContinuousLinearMap.opNorm_comp_le (Q x - Q z) (P z)).trans
    (mul_le_mul hQ (norm_fderiv_nrmE z) (norm_nonneg _) (by positivity))
  have h₂ := (ContinuousLinearMap.opNorm_comp_le (Q x) (P x - P z)).trans
    (mul_le_mul (DKc_centered_bound hf hH hd x) hP (norm_nonneg _) (by positivity))
  have h₃ : ‖f x • (aC d • (P x - P z))‖ ≤ ‖f‖ * (1 * (2 * Real.sqrt d)) := by
    rw [norm_smul, norm_smul]
    exact mul_le_mul (f.norm_coe_le_norm x) (mul_le_mul ha hP (norm_nonneg _) zero_le_one)
      (by positivity) (norm_nonneg _)
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans ?_)
  exact le_of_eq (by ring)

lemma DphiC_to_green {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (x : Sph) :
    ‖DphiC d f x - greenE' f x‖ ≤ 2 * (CD * H + ‖f‖) * Real.sqrt d := by
  have hCD : 0 ≤ CD := by unfold CD; linarith [cutM_pos]
  have hs : d ^ 2 / 4 ≤ Real.sqrt d :=
    le_trans (show d ^ 2 / 4 ≤ d by nlinarith) (Real.le_sqrt_of_sq_le (by nlinarith))
  refine (norm_DphiC_sub_le hf hH hd (sph_ne_zero x)).trans ?_
  refine (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (norm_nonneg f)))
    (norm_fderiv_nrmE x) (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- The degree-zero Green field gains one derivative with no loss of the
half-Hölder exponent. -/
theorem isHolder_greenE' : IsHolder (fun x : Sph => greenE' f x) := by
  have hc : Continuous (fun x : Sph => greenE' f x) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_greenE hf hH (sph_ne_zero x)).2.comp continuous_subtype_val.continuousAt
  obtain ⟨M, hM⟩ := (isCompact_univ (X := Sph)).exists_bound_of_continuousOn hc.continuousOn
  let A := 2 * (4 * nearC + 36) * H + 2 * (6 + 4 * cutM) * H * Real.sqrt 2 + 2 * ‖f‖
  let B := 2 * (CD * H + ‖f‖)
  have hCD : 0 ≤ CD := by unfold CD; linarith [cutM_pos]
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM north (mem_univ _))
  have hm' := cutM_pos
  have hn := nearC_pos
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨max (A + 2 * B) (2 * M), by positivity, ?_⟩
  intro x z
  set d := ‖(x:Fit.E3) - z‖ with h
  rcases (norm_nonneg ((x:Fit.E3) - z)).eq_or_lt with h₀ | h₀
  · have hxz := sph_eq_of_norm_sub h₀.symm
    simp [hxz, d]
  rcases le_or_gt d 1 with hd | hd
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    have h₁ := DphiC_to_green hf hH h₀ hd x
    have h₂ := DphiC_to_green hf hH h₀ hd z
    have h₃ := DphiC_pair hf hH h.symm h₀ hd
    have he : greenE' f x - greenE' f z =
        (DphiC d f x - DphiC d f z) + (DphiC d f z - greenE' f z) -
          (DphiC d f x - greenE' f x) := by abel
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add h₃ h₂)) h₁).trans ?_)
    change A * Real.sqrt d + B * Real.sqrt d + B * Real.sqrt d ≤ _
    exact le_of_eq (by ring)
  · have hs : 1 ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by simpa using hd.le)
    refine (norm_sub_le _ _).trans ((add_le_add (hM x (mem_univ _))
      (hM z (mem_univ _))).trans ?_)
    rw [← two_mul]
    exact le_trans (le_max_right _ _) (le_mul_of_one_le_right (by positivity) hs)

end

end NullPenrose.Potential.Schauder
