module

public import NullPenrose.Uniformization.PowerKernel

/-!
# Sharp Hölder regularity for spherical Green potentials

Compare at cut-off radius equal to the separation of the two test
points, with both integrands centered at the first point. The cap and
its complement contribute at the same Hölder order.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Power

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereGreenOperator NullPenrose.Potential.Schauder

variable {a : Exponent} {f : SF} {H : ℝ} (hf : HolderPower a f H) (hH : 0 ≤ H)
include hf hH

lemma pair_majorant {x z : Sph} (y : Sph) {d : ℝ} (h : ‖(x : Fit.E3) - z‖ = d)
    (hd : 0 < d) (hd₁ : d ≤ 1) :
    ‖(f y - f x) • (DKc d x y - DKc d z y)‖ ≤
    4 * nearC * H * d ^ a.val / d ^ 2 *
      indicator (Iic (2 * d)) (fun _ => (1:ℝ)) ‖(y : Fit.E3) - x‖ +
    36 * H * d * indicator (Ioi (2 * d)) (fun ρ => ρ ^ a.val / ρ ^ 3)
      ‖(y : Fit.E3) - x‖ := by
  set ρ := ‖(y : Fit.E3) - x‖
  rw [norm_smul]
  rcases le_or_gt ρ (2*d) with hρ | hρ
  · rw [indicator_of_mem (show ρ ∈ Iic (2*d) from hρ), indicator_of_notMem
      (show ρ ∉ Ioi (2*d) from not_lt.mpr hρ), mul_zero, add_zero, mul_one]
    have hs : ρ ^ a.val ≤ 2 * d ^ a.val := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hρ (exponent_pos a).le).trans ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (exponent_lt a).le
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
    exact le_of_eq (by ring)

theorem pair_integral {x z : Sph} {d : ℝ} (h : ‖(x : Fit.E3) - z‖ = d)
    (hd : 0 < d) (hd₁ : d ≤ 1) :
    ‖∫ y, (f y - f x) • (DKc d x y - DKc d z y) ∂skyMeasure‖ ≤
      (4 * nearC + 36 / (2 * (1 - a.val))) * H * d ^ a.val := by
  obtain ⟨h₁, ha⟩ := integral_cap_one x (R := 2*d) (by positivity)
  obtain ⟨h₂, hb⟩ := far a x (R := 2*d) (by positivity) (by linarith)
  let A := 4 * nearC * H * d ^ a.val / d ^ 2
  let B := 36 * H * d
  have hn := nearC_pos
  refine (norm_integral_le_of_norm_le ((h₁.const_mul A).add (h₂.const_mul B))
    (Eventually.of_forall fun y => pair_majorant hf hH y h hd hd₁)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (h₁.const_mul A) (h₂.const_mul B), integral_const_mul, integral_const_mul]
  have ha₁ : 0 < 1 - a.val := sub_pos.mpr (exponent_lt a)
  have hi : (2*d) ^ (a.val - 1) / (2 * (1 - a.val)) ≤ d ^ (a.val - 1) / (2 * (1 - a.val)) :=
    div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hd (by linarith) (sub_nonpos.mpr (exponent_lt a).le))
      (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (show 0 ≤ A by unfold A; positivity))
    (mul_le_mul_of_nonneg_left (hb.trans hi) (show 0 ≤ B by unfold B; positivity))).trans ?_
  unfold A B
  rw [Real.rpow_sub hd, Real.rpow_one]
  exact le_of_eq (by field_simp; ring)

omit hf hH in
def pairBound (a : Exponent) (H F : ℝ) :=
  2 * (4 * nearC + 36 / (2 * (1 - a.val))) * H +
  2 * size * H * ((2 : ℝ) ^ a.val / (2 * a.val)) + 2 * F

/-- Variation of the regularized derivative at cutoff equal to separation. -/
theorem pair_diff {x z : Sph} {d : ℝ} (h : ‖(x : Fit.E3) - z‖ = d)
    (hd : 0 < d) (hd₁ : d ≤ 1) :
    ‖DphiC d f x - DphiC d f z‖ ≤
      pairBound a H ‖f‖ * d ^ a.val := by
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
  have hQ : ‖Q x - Q z‖ ≤ (4 * nearC + 36 / (2 * (1 - a.val))) * H * d ^ a.val := by
    unfold Q
    rw [← integral_sub (hi x) (hi z)]
    have heq : (fun y : Sph => (f y - f x) • DKc d x y - (f y - f x) • DKc d z y) =
        (fun y : Sph => (f y - f x) • (DKc d x y - DKc d z y)) :=
      funext fun y => (smul_sub (f y - f x) (DKc d x y) (DKc d z y)).symm
    rw [heq]
    exact pair_integral hf hH h hd hd₁
  have hP : ‖P x - P z‖ ≤ 2 * d ^ a.val := by
    refine (diff_fderiv_nrmE x z).trans ?_
    rw [h]
    gcongr
    exact pow_ge_self a hd.le hd₁
  have ha : ‖aC d‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (abs_aC_le hd).trans (by nlinarith)
  have hm := size_pos
  have hₐ := exponent_pos a
  have hₐ₁ := sub_pos.mpr (exponent_lt a)
  have hn := nearC_pos
  have h₁ := (ContinuousLinearMap.opNorm_comp_le (Q x - Q z) (P z)).trans
    (mul_le_mul hQ (norm_fderiv_nrmE z) (norm_nonneg _) (by positivity))
  have h₂ := (ContinuousLinearMap.opNorm_comp_le (Q x) (P x - P z)).trans
    (mul_le_mul (centered hf hH hd x) hP (norm_nonneg _) (by positivity))
  have h₃ : ‖f x • (aC d • (P x - P z))‖ ≤ ‖f‖ * (1 * (2 * d ^ a.val)) := by
    rw [norm_smul, norm_smul]
    exact mul_le_mul (f.norm_coe_le_norm x) (mul_le_mul ha hP (norm_nonneg _) zero_le_one)
      (by positivity) (norm_nonneg _)
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans ?_)
  exact le_of_eq (by unfold pairBound; ring)

lemma near_gradient {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (x : Sph) :
    ‖DphiC d f x - greenE' f x‖ ≤
      2 * (2 * size * H / (2 * a.val) + ‖f‖) * d ^ a.val := by
  have hs := size_pos
  have ha := exponent_pos a
  have h : d ^ 2 / 4 ≤ d ^ a.val :=
    le_trans (show d ^ 2 / 4 ≤ d by nlinarith) (pow_ge_self a hd.le hd₁)
  refine (derivative_error hf hH hd (sph_ne_zero x)).trans ?_
  refine (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (norm_nonneg f)))
    (norm_fderiv_nrmE x) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- The full derivative, including its radial direction, has the same
Hölder exponent as the source. -/
theorem gradient : HasPower a (fun x : Sph => greenE' f x) := by
  have hc : Continuous (fun x : Sph => greenE' f x) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((derivative hf hH).2.continuousAt (isOpen_ne_zero.mem_nhds (sph_ne_zero x))).comp
        continuous_subtype_val.continuousAt
  obtain ⟨M, hM⟩ := (isCompact_univ (X := Sph)).exists_bound_of_continuousOn hc.continuousOn
  let A := pairBound a H ‖f‖
  let B := 2 * (2 * size * H / (2 * a.val) + ‖f‖)
  have hn : 0 ≤ M := (norm_nonneg _).trans (hM north (mem_univ _))
  refine ⟨max (A + 2 * B) (2 * M), le_trans (by positivity) (le_max_right _ _), ?_⟩
  intro x z
  set d := ‖(x:Fit.E3) - z‖ with h
  rcases (norm_nonneg ((x:Fit.E3) - z)).eq_or_lt with h₀ | h₀
  · have hxz := sph_eq_of_norm_sub h₀.symm
    simp [hxz, d, Real.zero_rpow (exponent_pos a).ne']
  rcases le_or_gt d 1 with hd | hd
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h₁ := near_gradient hf hH h₀ hd x
    have h₂ := near_gradient hf hH h₀ hd z
    have h₃ := pair_diff hf hH h.symm h₀ hd
    have he : greenE' f x - greenE' f z =
        (DphiC d f x - DphiC d f z) + (DphiC d f z - greenE' f z) -
          (DphiC d f x - greenE' f x) := by abel
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add h₃ h₂)) h₁).trans ?_)
    change A * d ^ a.val + B * d ^ a.val + B * d ^ a.val ≤ _
    exact le_of_eq (by ring)
  · have hs : 1 ≤ d ^ a.val := Real.one_le_rpow hd.le (exponent_pos a).le
    refine (norm_sub_le _ _).trans ((add_le_add (hM x (mem_univ _))
      (hM z (mem_univ _))).trans ?_)
    rw [← two_mul]
    exact le_trans (le_max_right _ _) (le_mul_of_one_le_right
      (le_trans (by positivity) (le_max_right _ _)) hs)

theorem value : HasPower a (greenOp f) := by
  let F (x : Fit.E3) := chiE x • greenE f x
  have hc : ContDiff ℝ 1 F := by
    apply contDiff_of_contDiffOn_ne (contDiff_chiE.contDiffOn.smul (smooth hf hH))
    filter_upwards [chiE_eventually_zero] with x hx
    simp [hx]
  obtain ⟨L, hL, hb⟩ := exists_lipschitz_of_contDiff hc (isCompact_closedBall 0 1)
    convex_closedBall_one
  refine ⟨L * 2, by positivity, fun x y => ?_⟩
  have he (z : Sph) : F z = greenOp f z := by simp [F, chiE_sph, greenE_sph]
  rw [← he, ← he, mul_assoc]
  exact (hb _ (sph_mem_closedBall x) _ (sph_mem_closedBall y)).trans
    (mul_le_mul_of_nonneg_left (chord_le_power a x y) hL)

end

end NullPenrose.Uniformization.Power
