module

public import NullPenrose.PerRayDerivations
public import NullPenrose.BochnerFit
public import NullPenrose.SphereMaximum

/-!
# Photon-sphere delay, the round seed, and equality rigidity

* **`lem:delay` (Lemma 9), upper halves.** With `N_c = 1 + |log Δ_c|`:
  `L ≤ 78/(aΔ_c)` and `1/L ≤ 43 aΔ_c` (`Lker_le_crit`, `invL_le`),
  `s(2a) ≤ 8 a N_c` (`travel_two_le`), `1 + (a - c)/a ≤ 20 N_c` (`delay_ratio_le`), and both
  normalized-kernel bounds of `eq:crit2`: `∫(k + K) dR/(LD) ≤ 1400` (`crit2_first`) and
  `∫(k + K) s dR/(LD) ≤ 12000 a N_c` (`crit2_second`). The lower halves are in `Schwarzschild`.
* **`BochnerFit.FitData` discharged.** `fitData_of_sphereField` builds the record from a `C²`
  tangent sphere field, the Bochner record coming from
  `SphereMaximum.exists_bochnerMax_of_sphere_vectorField`; `kernel_moment_of_crit2` derives the
  moment bound from `eq:crit2` and a coframe bound `|E - s Id| ≤ C_E`; `roundFitData` is the
  concrete round instance.
* **`lem:degree` (Lemma 11).** At zero impact `𝒯₀⁺ = 1 + (ū - a)/(2a)`, `ζ = (ū - a)/(2a)`,
  `𝒮₀ = 0` for every `a`; a fixed point has `b ≡ 0` and `a = ū`; and the linearization in `a`
  and in the impact is the identity: `ε ↦ c(ū + εȧ, |εḋ|)` has derivative `ȧ`, `ε ↦ L(ū, |εḋ|)`
  has derivative `0`, and `𝒮₀` is identically zero in `a`.
* **Equality rigidity of `thm:abstract`** for the zero-impact shear-free class
  `PerRayDerivations.IsoCone`, with its converse: `2𝓔_* = a∘` (with `p₀ ≥ 0`) holds iff almost
  every ray is the round ray `r = s + a` with `j ≡ 0`, `r_i² p₀ = 0` and `𝒞 = 0`.
-/

@[expose] public section

namespace NullPenrose.DelayAndDegree

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild

/-! ## `lem:delay`: the upper bounds -/

/-- `N_c = 1 + |log Δ_c|`. -/
def Nc (a d : ℝ) : ℝ := 1 + |Real.log (Δc a d)|

lemma Nc_ge_one (a d : ℝ) : 1 ≤ Nc a d := by
  unfold Nc; linarith [abs_nonneg (Real.log (Δc a d))]

variable {a d : ℝ}

lemma abs_log_Δ (h : Subcrit a d) : |Real.log (Δc a d)| = Real.log (1 / Δc a d) := by
  rw [one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos h.Δpos.le (Δc_le_one a d))]

lemma log_inv_Δ_nonneg (h : Subcrit a d) : 0 ≤ Real.log (1 / Δc a d) :=
  Real.log_nonneg (by rw [le_div_iff₀ h.Δpos]; linarith [Δc_le_one a d])

/-- `Δ_c N_c ≤ 2`. -/
lemma Δ_mul_Nc_le (h : Subcrit a d) : Δc a d * Nc a d ≤ 2 := by
  have hΔ := h.Δpos
  unfold Nc; rw [abs_log_Δ h]
  have hl : Real.log (1 / Δc a d) ≤ 1 / Δc a d - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Δc a d * Real.log (1 / Δc a d) ≤ Δc a d * (1 / Δc a d - 1) :=
    mul_le_mul_of_nonneg_left hl hΔ.le
  have e : Δc a d * (1 / Δc a d - 1) = 1 - Δc a d := by field_simp
  nlinarith

/-- `Δ_c N_c² ≤ 2`. -/
lemma Δ_mul_Nc_sq_le (h : Subcrit a d) : Δc a d * Nc a d ^ 2 ≤ 2 := by
  have hΔ := h.Δpos
  unfold Nc; rw [abs_log_Δ h]
  have hL0 := log_inv_Δ_nonneg h
  set L := Real.log (1 / Δc a d)
  have hexp : Real.exp L = 1 / Δc a d := Real.exp_log (by positivity)
  have hq := Real.quadratic_le_exp_of_nonneg hL0
  rw [hexp, le_div_iff₀ hΔ] at hq
  nlinarith [mul_le_mul_of_nonneg_left (show (1 + L) ^ 2 ≤ 2 * (1 + L + L ^ 2 / 2) by nlinarith)
    hΔ.le]

/-- On `[a, 2a]`: `Q ≥ ((2R/a - 3)² + Δ_c)/16`, from `4R³ - 27a²(R-a) = (2R-3a)²(R+3a)`. -/
lemma Q_ge_quad (h : Subcrit a d) {R : ℝ} (hR : a ≤ R) (hR2 : R ≤ 2 * a) :
    ((2 * R / a - 3) ^ 2 + Δc a d) / 16 ≤ Q a d R := by
  have ha := h.ha
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have hΔ := Q_ge_Δc (d := d) ha hR
  have hq : (2 * R / a - 3) ^ 2 / 8 ≤ Q a d R := by
    rw [Q_eq_p ha hR0]
    have hΔ0 : 0 ≤ Δc a d := h.Δpos.le
    have hp0 : 0 ≤ 27 * a ^ 2 * (R - a) / (4 * R ^ 3) := by
      apply div_nonneg _ (by positivity); nlinarith
    have key : (2 * R / a - 3) ^ 2 / 8 ≤ 1 - 27 * a ^ 2 * (R - a) / (4 * R ^ 3) := by
      have e : 1 - 27 * a ^ 2 * (R - a) / (4 * R ^ 3) =
          (2 * R - 3 * a) ^ 2 * (R + 3 * a) / (4 * R ^ 3) := by
        field_simp; ring
      have e2 : (2 * R / a - 3) ^ 2 / 8 = (2 * R - 3 * a) ^ 2 / (8 * a ^ 2) := by
        field_simp
      rw [e, e2, div_le_div_iff₀ (by positivity) (by positivity)]
      have hR3 : R ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ hR0.le hR2 3
      have h4 : 4 * R ^ 3 ≤ (R + 3 * a) * (8 * a ^ 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (2 * R - 3 * a))]
    nlinarith [mul_nonneg hΔ0 hp0]
  linarith [h.Δpos]

lemma D_ge_quad (h : Subcrit a d) {R : ℝ} (hR : a ≤ R) (hR2 : R ≤ 2 * a) :
    Real.sqrt ((2 * R / a - 3) ^ 2 + Δc a d) / 4 ≤ D a d R := by
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold D
  calc Real.sqrt ((2 * R / a - 3) ^ 2 + Δc a d) / 4
      = Real.sqrt (((2 * R / a - 3) ^ 2 + Δc a d) / 16) := by
        rw [Real.sqrt_div' _ (by norm_num), h16]
    _ ≤ Real.sqrt (Q a d R) := Real.sqrt_le_sqrt (Q_ge_quad h hR hR2)

/-- `s(2a) ≤ 4a arsinh(1/√Δ_c)`. -/
theorem travel_two_le_arsinh (h : Subcrit a d) :
    travel a d (2 * a) ≤ 4 * a * arsinh (1 / Real.sqrt (Δc a d)) := by
  have ha := h.ha
  have hΔ := h.Δpos
  have h2a : a ≤ 2 * a := by linarith
  have hG := fun R => h.hasDerivAt_arsinh_prim hΔ R
  have hcont : Continuous (fun R => 1 / Real.sqrt ((2 * R / a - 3) ^ 2 + Δc a d)) := by
    apply continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
    intro R; exact (Real.sqrt_pos.2 (by positivity)).ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun R _ => hG R)
    (hcont.intervalIntegrable a (2 * a))
  have hmono : travel a d (2 * a) ≤
      ∫ R in a..(2 * a), 4 * (1 / Real.sqrt ((2 * R / a - 3) ^ 2 + Δc a d)) := by
    unfold travel
    apply intervalIntegral.integral_mono_on h2a
      (h.intervalIntegrable_of h.continuousOn_invD' le_rfl h2a)
      ((hcont.intervalIntegrable _ _).const_mul 4)
    intro R hR
    have hD := D_ge_quad h hR.1 hR.2
    have hs : 0 < Real.sqrt ((2 * R / a - 3) ^ 2 + Δc a d) := Real.sqrt_pos.2 (by positivity)
    calc 1 / D a d R ≤ 1 / (Real.sqrt ((2 * R / a - 3) ^ 2 + Δc a d) / 4) :=
          one_div_le_one_div_of_le (by positivity) hD
      _ = 4 * (1 / Real.sqrt ((2 * R / a - 3) ^ 2 + Δc a d)) := by field_simp
  rw [intervalIntegral.integral_const_mul, hFTC] at hmono
  have e1 : (2 * (2 * a) / a - 3) = 1 := by field_simp; ring
  have e2 : (2 * a / a - 3) = -1 := by field_simp; ring
  simp only [e1, e2, neg_div, arsinh_neg] at hmono
  linarith

lemma arsinh_inv_sqrt_le (h : Subcrit a d) : arsinh (1 / Real.sqrt (Δc a d)) ≤ 2 * Nc a d := by
  have hΔ := h.Δpos
  have hΔ1 := Δc_le_one a d
  have hs : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 hΔ
  have hs1 : Real.sqrt (Δc a d) ≤ 1 := by
    calc Real.sqrt (Δc a d) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hΔ1
      _ = 1 := Real.sqrt_one
  set x := 1 / Real.sqrt (Δc a d) with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hs]; linarith
  have hsq : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
    calc Real.sqrt (1 + x ^ 2) ≤ Real.sqrt ((1 + x) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + x := Real.sqrt_sq (by linarith)
  have hlog : arsinh x ≤ Real.log (3 * x) := by
    unfold arsinh
    exact Real.log_le_log (by positivity) (by linarith)
  have e : Real.log (3 * x) = Real.log 3 + Real.log (1 / Δc a d) / 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), hx, one_div, one_div, Real.log_inv,
      Real.log_inv, Real.log_sqrt hΔ.le]
    ring
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have hL0 := log_inv_Δ_nonneg h
  unfold Nc; rw [abs_log_Δ h]
  linarith

/-- **`eq:crit`, upper half for the travel time**: `s(2a) ≤ 8 a N_c`. -/
theorem travel_two_le (h : Subcrit a d) : travel a d (2 * a) ≤ 8 * a * Nc a d := by
  have := travel_two_le_arsinh h
  have := arsinh_inv_sqrt_le h
  have ha := h.ha
  nlinarith

/-- `l(2a) ≤ 64/(aΔ_c)`. -/
theorem lker_two_le (h : Subcrit a d) : lker a d (2 * a) ≤ 64 / (a * Δc a d) := by
  have ha := h.ha
  have hΔp := h.Δpos
  set Δ := Δc a d with hΔdef
  have h2a : a ≤ 2 * a := by linarith
  have hcont : Continuous (fun R => 1 / Real.sqrt ((2 * R / a - 3) ^ 2 + Δ) ^ 3) := by
    apply continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
    intro R; exact (pow_pos (Real.sqrt_pos.2 (by positivity)) 3).ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun R _ => h.hasDerivAt_cube_prim hΔp R) (hcont.intervalIntegrable a (2 * a))
  have hle : lker a d (2 * a) ≤
      ∫ R in a..(2 * a), 64 / a ^ 2 * (1 / Real.sqrt ((2 * R / a - 3) ^ 2 + Δ) ^ 3) := by
    unfold lker
    apply intervalIntegral.integral_mono_on h2a
      (h.intervalIntegrable_of h.continuousOn_lDens' le_rfl h2a)
      ((hcont.intervalIntegrable _ _).const_mul _)
    intro R hR
    have hRa := hR.1
    have hR0 : 0 < R := lt_of_lt_of_le ha hRa
    have hD := D_ge_quad h hRa hR.2
    have hDp := h.Dpos hRa
    have hf0 := f_nonneg ha hRa
    have hf1 := (f_lt_one ha hRa).le
    have hR2 : a ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ ha.le hRa 2
    have hSp : 0 < Real.sqrt ((2 * R / a - 3) ^ 2 + Δ) := Real.sqrt_pos.2 (by positivity)
    unfold lDens
    generalize Real.sqrt ((2 * R / a - 3) ^ 2 + Δ) = S at hD hSp ⊢
    generalize D a d R = DD at hD hDp ⊢
    have hD3 : (S / 4) ^ 3 ≤ DD ^ 3 := pow_le_pow_left₀ (by positivity) hD 3
    rw [div_le_iff₀ (by positivity)]
    have key : 1 ≤ 64 / a ^ 2 * (1 / S ^ 3) * (R ^ 2 * DD ^ 3) := by
      rw [show 64 / a ^ 2 * (1 / S ^ 3) * (R ^ 2 * DD ^ 3) =
          (R ^ 2 / a ^ 2) * (DD ^ 3 / (S / 4) ^ 3) by field_simp; ring]
      have h1 : 1 ≤ R ^ 2 / a ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
      have h2 : 1 ≤ DD ^ 3 / (S / 4) ^ 3 := by rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith
    linarith
  rw [intervalIntegral.integral_const_mul, hFTC] at hle
  have e1 : 2 * (2 * a) / a - 3 = 1 := by field_simp; ring
  have e2 : 2 * a / a - 3 = -1 := by field_simp; ring
  rw [e1, e2] at hle
  have hS0 : Real.sqrt ((-1:ℝ) ^ 2 + Δ) = Real.sqrt ((1:ℝ) ^ 2 + Δ) := by congr 1; ring
  rw [hS0] at hle
  set S := Real.sqrt ((1:ℝ) ^ 2 + Δ) with hSdef
  have hS1 : 1 ≤ S := by
    calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ S := Real.sqrt_le_sqrt (by nlinarith)
  have hval : 64 / a ^ 2 * (a / (2 * Δ) * (1 / S) - a / (2 * Δ) * (-1 / S)) =
      64 / (a * Δ) / S := by
    field_simp; ring
  rw [hval] at hle
  have : 64 / (a * Δ) / S ≤ 64 / (a * Δ) := div_le_self (by positivity) hS1
  linarith

/-- **`eq:crit`, upper half for the kernel**: `L ≤ 78/(aΔ_c)`. -/
theorem Lker_le_crit (h : Subcrit a d) : Lker a d ≤ 78 / (a * Δc a d) := by
  have ha := h.ha
  have hΔp := h.Δpos
  have hΔ1 := Δc_le_one a d
  have hsplit := intervalIntegral.integral_interval_add_Ioi h.integrableOn_lDens
    (h.integrableOn_lDens.mono_set (Ioi_subset_Ioi (by linarith : a ≤ 2 * a)))
  have htail := h.tail_le
  have hl := lker_two_le h
  have : 27 / (2 * a) ≤ 14 / (a * Δc a d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e : 64 / (a * Δc a d) + 14 / (a * Δc a d) = 78 / (a * Δc a d) := by ring
  unfold Lker lker at *
  linarith

/-- `eq:crit`, the other side read as an upper bound: `1/L ≤ 43 aΔ_c`. -/
theorem invL_le (h : Subcrit a d) : 1 / Lker a d ≤ 43 * a * Δc a d := by
  have ha := h.ha
  have hΔp := h.Δpos
  have hL := h.Lker_pos
  rw [div_le_iff₀ hL]
  rcases le_or_gt (Δc a d) (3 / 4) with hΔ | hΔ
  · have h1 := h.Lker_ge_crit hΔ
    have h2 : 43 * a * Δc a d * (8 / (343 * a * Δc a d)) ≤ 43 * a * Δc a d * Lker a d :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 43 * a * Δc a d * (8 / (343 * a * Δc a d)) = 344 / 343 := by field_simp; ring
    linarith
  · have h1 := h.Lker_ge
    have h2 : 43 * a * Δc a d * (1 / (2 * a)) ≤ 43 * a * Δc a d * Lker a d :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 43 * a * Δc a d * (1 / (2 * a)) = 43 * Δc a d / 2 := by field_simp
    linarith

/-- Beyond `2a`: `D⁻¹ - 1 ≤ 3d²/R²`. -/
lemma delay_far (h : Subcrit a d) {R : ℝ} (hR : 2 * a ≤ R) :
    1 / D a d R - 1 ≤ 3 * d ^ 2 * (1 / R ^ 2) := by
  have ha := h.ha
  have hRa : a ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hD := h.Dpos hRa
  have hD3 := h.D_ge_third hR
  have hD1 := D_le_one (d := d) ha hRa
  have hD2 := D_sq ha h.hd0 h.hd hRa
  have hf0 := f_nonneg ha hRa
  have hf1 := (f_lt_one ha hRa).le
  have h1 : 1 - D a d R ≤ d ^ 2 / R ^ 2 := by
    have : 1 - D a d R ≤ 1 - D a d R ^ 2 := by nlinarith
    have e : 1 - D a d R ^ 2 = f a R * d ^ 2 / R ^ 2 := by rw [hD2]; unfold Q; ring
    have : f a R * d ^ 2 / R ^ 2 ≤ d ^ 2 / R ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith [sq_nonneg d]
    linarith
  have e : 1 / D a d R - 1 = (1 - D a d R) / D a d R := by field_simp
  rw [e, div_le_iff₀ hD]
  have : d ^ 2 / R ^ 2 ≤ 3 * d ^ 2 * (1 / R ^ 2) * D a d R := by
    rw [show 3 * d ^ 2 * (1 / R ^ 2) * D a d R = d ^ 2 / R ^ 2 * (3 * D a d R) by ring]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  linarith

lemma d_sq_le (h : Subcrit a d) : d ^ 2 ≤ 27 * a ^ 2 / 4 := by
  have := dc_sq a
  nlinarith [mul_pos (sub_pos.2 h.hd) (add_pos_of_pos_of_nonneg (dc_pos h.ha) h.hd0)]

/-- `∫_{Ioi b} φ ≤ C/((m+1) b^(m+1))` under `φ ≤ C/R^(m+2)`. -/
lemma setIntegral_le_pow {b : ℝ} (hb : 0 < b) {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioi b)) (m : ℕ)
    (C : ℝ) (hle : ∀ R, b < R → φ R ≤ C * (1 / R ^ (m + 2))) :
    ∫ R in Ioi b, φ R ≤ C * (1 / ((m + 1) * b ^ (m + 1))) := by
  have hi := integral_Ioi_inv_pow m hb
  calc ∫ R in Ioi b, φ R ≤ ∫ R in Ioi b, C * (1 / R ^ (m + 2)) :=
        setIntegral_mono_on hφ (hi.1.const_mul C) measurableSet_Ioi (fun R hR => hle R hR)
    _ = C * (1 / ((m + 1) * b ^ (m + 1))) := by
        rw [MeasureTheory.integral_const_mul, hi.2]

/-- Domination by `C/R^(m+2)` on `Ioi b` gives integrability. -/
lemma integrableOn_of_le_pow {b : ℝ} (hb : 0 < b) {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ioi b))
    (m : ℕ) (C : ℝ) (h0 : ∀ R, b < R → 0 ≤ φ R)
    (hle : ∀ R, b < R → φ R ≤ C * (1 / R ^ (m + 2))) : IntegrableOn φ (Ioi b) := by
  refine ((integral_Ioi_inv_pow m hb).1.const_mul C).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun R hR => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 R hR)]; exact hle R hR

/-- **`eq:crit`, upper half for the delay**: `a - c ≤ 8aN_c - a + 81a/8`. -/
theorem delay_le_crit (h : Subcrit a d) : a - intercept a d ≤ 8 * a * Nc a d - a + 81 * a / 8 := by
  have ha := h.ha
  have h2a : a ≤ 2 * a := by linarith
  unfold intercept
  have hsplit := intervalIntegral.integral_interval_add_Ioi h.integrableOn_delay
    (h.integrableOn_delay.mono_set (Ioi_subset_Ioi h2a))
  have hint : ∫ R in a..(2 * a), (1 / D a d R - 1) = travel a d (2 * a) - a := by
    unfold travel
    rw [intervalIntegral.integral_sub (h.intervalIntegrable_of h.continuousOn_invD' le_rfl h2a)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp; ring
  have htail : ∫ R in Ioi (2 * a), (1 / D a d R - 1) ≤ 81 * a / 8 := by
    have h2 : 0 < 2 * a := by linarith
    have hle := setIntegral_le_pow h2 (h.integrableOn_delay.mono_set (Ioi_subset_Ioi h2a)) 0
      (3 * d ^ 2) (fun R hR => by simpa using delay_far h (le_of_lt hR))
    have hd2 := d_sq_le h
    have e : 3 * d ^ 2 * (1 / (((0:ℕ) + 1 : ℝ) * (2 * a) ^ (0 + 1))) = 3 * d ^ 2 / (2 * a) := by
      push_cast; field_simp; ring
    rw [e] at hle
    have : 3 * d ^ 2 / (2 * a) ≤ 81 * a / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have ht := travel_two_le h
  linarith

/-- **`eq:crit`, upper half for the delay ratio**: `1 + (a - c)/a ≤ 20 N_c`. -/
theorem delay_ratio_le (h : Subcrit a d) : 1 + (a - intercept a d) / a ≤ 20 * Nc a d := by
  have ha := h.ha
  have h1 := delay_le_crit h
  have hN := Nc_ge_one a d
  have : (a - intercept a d) / a ≤ 8 * Nc a d - 1 + 81 / 8 := by
    rw [div_le_iff₀ ha]; nlinarith
  linarith

/-- The travel time grows at most linearly: `s(R) ≤ 8aN_c + 3R`. -/
theorem travel_le_lin (h : Subcrit a d) {R : ℝ} (hR : a ≤ R) :
    travel a d R ≤ 8 * a * Nc a d + 3 * R := by
  have ha := h.ha
  have ht := travel_two_le h
  rcases le_total R (2 * a) with hR2 | hR2
  · have := h.travel_mono hR hR2
    linarith
  · have hsplit : travel a d R = travel a d (2 * a) + ∫ t in (2 * a)..R, 1 / D a d t := by
      unfold travel
      rw [intervalIntegral.integral_add_adjacent_intervals
        (h.intervalIntegrable_of h.continuousOn_invD' le_rfl (by linarith))
        (h.intervalIntegrable_of h.continuousOn_invD' (by linarith) hR)]
    have hle : ∫ t in (2 * a)..R, 1 / D a d t ≤ ∫ _t in (2 * a)..R, (3:ℝ) :=
      intervalIntegral.integral_mono_on hR2
        (h.intervalIntegrable_of h.continuousOn_invD' (by linarith) hR) intervalIntegrable_const
        (fun t ht => by
          have := h.D_ge_third ht.1
          rw [div_le_iff₀ (h.Dpos (by linarith [ht.1]))]; linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith

/-! ### `eq:crit2`: the normalized kernels -/

/-- The normalized kernel density `(k + K)/(L D)` of `eq:crit2`, in the areal variable. -/
def critDens (a d R : ℝ) : ℝ := (k a R + Kker a d R) / (Lker a d * D a d R)

/-- Its `k` part `2k/(LD)`. -/
def kD (a d R : ℝ) : ℝ := 2 * k a R / (Lker a d * D a d R)

lemma kD_nonneg (h : Subcrit a d) {R : ℝ} (hR : a ≤ R) : 0 ≤ kD a d R := by
  unfold kD k
  have := h.Dpos hR; have := h.Lker_pos; have := h.ha
  have : 0 < R := lt_of_lt_of_le h.ha hR
  positivity

lemma critDens_nonneg (h : Subcrit a d) {R : ℝ} (hR : a ≤ R) : 0 ≤ critDens a d R := by
  unfold critDens
  have := h.Kker_nonneg hR; have := h.Dpos hR; have := h.Lker_pos
  have : 0 ≤ k a R := by unfold k; have : 0 < R := lt_of_lt_of_le h.ha hR; have := h.ha; positivity
  positivity

/-- `(k + K)/(LD) ≤ 2k/(LD) + 3ad²/R⁴`, from `K = k + 3ad²Dl/R⁴` and `l ≤ L`. -/
lemma critDens_le (h : Subcrit a d) {R : ℝ} (hR : a ≤ R) :
    critDens a d R ≤ kD a d R + 3 * a * d ^ 2 * (1 / R ^ (2 + 2)) := by
  have ha := h.ha
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have hD := h.Dpos hR
  have hL := h.Lker_pos
  have hl0 := h.lker_nonneg hR
  have hlL := h.lker_le_Lker hR
  unfold critDens kD Kker
  have e : (k a R + (k a R + 3 * a * d ^ 2 * D a d R * lker a d R / R ^ 4)) /
      (Lker a d * D a d R) = 2 * k a R / (Lker a d * D a d R) +
        3 * a * d ^ 2 * (1 / R ^ (2 + 2)) * (lker a d R / Lker a d) := by
    field_simp; ring
  rw [e]
  have h1 : lker a d R / Lker a d ≤ 1 := (div_le_one hL).2 hlL
  have h2 : 0 ≤ 3 * a * d ^ 2 * (1 / R ^ (2 + 2)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

lemma continuousOn_kD (h : Subcrit a d) : ContinuousOn (kD a d) (Ioi a) := fun R hR => by
  have hRa : a ≤ R := le_of_lt hR
  have hR0 : 0 < R := lt_of_lt_of_le h.ha hRa
  have hD := continuousAt_D a d hR0.ne'
  unfold kD k
  exact (((continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero _ hR0.ne')).const_mul
    2).div (continuousAt_const.mul hD)
      (mul_ne_zero h.Lker_pos.ne' (h.Dpos hRa).ne')).continuousWithinAt

lemma continuousOn_critDens (h : Subcrit a d) : ContinuousOn (critDens a d) (Ioi a) :=
  fun R hR => by
  have hRa : a ≤ R := le_of_lt hR
  have hR0 : 0 < R := lt_of_lt_of_le h.ha hRa
  have hl := (h.hasDerivAt_primitive h.continuousOn_lDens' hRa).continuousAt
  have hD := continuousAt_D a d hR0.ne'
  have hk : ContinuousAt (fun R => a / R ^ 3) R :=
    continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero _ hR0.ne')
  unfold critDens Kker k
  exact ((hk.add (hk.add (((continuousAt_const.mul hD).mul hl).div (continuousAt_id.pow 4)
    (pow_ne_zero _ hR0.ne')))).div (continuousAt_const.mul hD)
      (mul_ne_zero h.Lker_pos.ne' (h.Dpos hRa).ne')).continuousWithinAt

/-- `2k/(LD) ≤ (4a²/√Δ_c)/R³` everywhere on `Ioi a`. -/
lemma kD_le_crude (h : Subcrit a d) {R : ℝ} (hR : a ≤ R) :
    kD a d R ≤ 4 * a ^ 2 / Real.sqrt (Δc a d) * (1 / R ^ (1 + 2)) := by
  have ha := h.ha
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have hD := h.Dpos hR
  have hL := h.Lker_pos
  have hs : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 h.Δpos
  have hiL : 1 / Lker a d ≤ 2 * a := by
    rw [div_le_iff₀ hL]; have := h.Lker_ge
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hiD := h.invD_le hR
  unfold kD k
  calc 2 * (a / R ^ 3) / (Lker a d * D a d R) = 2 * (a / R ^ 3) * (1 / Lker a d) * (1 / D a d R) := by
        field_simp
    _ ≤ 2 * (a / R ^ 3) * (2 * a) * (1 / Real.sqrt (Δc a d)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hiL (by positivity)) hiD (by positivity)
          (by positivity)
    _ = 4 * a ^ 2 / Real.sqrt (Δc a d) * (1 / R ^ (1 + 2)) := by field_simp; ring

lemma integrableOn_kD (h : Subcrit a d) : IntegrableOn (kD a d) (Ioi a) :=
  integrableOn_of_le_pow h.ha (continuousOn_kD h) 1 _ (fun _R hR => kD_nonneg h hR.le)
    (fun _R hR => kD_le_crude h hR.le)

lemma integrableOn_critDens (h : Subcrit a d) : IntegrableOn (critDens a d) (Ioi a) := by
  refine (((integral_Ioi_inv_pow 1 h.ha).1.const_mul (4 * a ^ 2 / Real.sqrt (Δc a d))).add
    ((integral_Ioi_inv_pow 2 h.ha).1.const_mul (3 * a * d ^ 2))).mono'
    ((continuousOn_critDens h).aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun R hR => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (critDens_nonneg h hR.le)]
  have := critDens_le h hR.le
  have := kD_le_crude h hR.le
  simp only [Pi.add_apply]
  linarith

lemma integrableOn_critDens_travel (h : Subcrit a d) :
    IntegrableOn (fun R => critDens a d R * travel a d R) (Ioi a) := by
  have ha := h.ha
  have hs : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 h.Δpos
  have hcont : ContinuousOn (fun R => critDens a d R * travel a d R) (Ioi a) :=
    (continuousOn_critDens h).mul fun R hR =>
      (h.hasDerivAt_primitive h.continuousOn_invD' hR.le).continuousAt.continuousWithinAt
  refine (((integral_Ioi_inv_pow 0 h.ha).1.const_mul
    (4 * a ^ 2 / Real.sqrt (Δc a d) / Real.sqrt (Δc a d))).add
    ((integral_Ioi_inv_pow 1 h.ha).1.const_mul (3 * a * d ^ 2 / Real.sqrt (Δc a d)))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun R hR => ?_)
  have hRa : a ≤ R := hR.le
  have hR0 : 0 < R := lt_of_lt_of_le h.ha hRa
  have hc0 := critDens_nonneg h hRa
  have ht0 := h.travel_nonneg hRa
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc0 ht0)]
  have hc := critDens_le h hRa
  have hk := kD_le_crude h hRa
  have ht := h.travel_le hRa
  have h1 : critDens a d R * travel a d R ≤
      (4 * a ^ 2 / Real.sqrt (Δc a d) * (1 / R ^ (1 + 2)) + 3 * a * d ^ 2 * (1 / R ^ (2 + 2))) *
        (R / Real.sqrt (Δc a d)) :=
    mul_le_mul (by linarith) ht ht0 (by positivity)
  have e : (4 * a ^ 2 / Real.sqrt (Δc a d) * (1 / R ^ (1 + 2)) +
      3 * a * d ^ 2 * (1 / R ^ (2 + 2))) * (R / Real.sqrt (Δc a d)) =
      4 * a ^ 2 / Real.sqrt (Δc a d) / Real.sqrt (Δc a d) * (1 / R ^ (0 + 2)) +
        3 * a * d ^ 2 / Real.sqrt (Δc a d) * (1 / R ^ (1 + 2)) := by
    field_simp; ring
  simp only [Pi.add_apply]
  linarith

/-- On `[a, 2a]`: `2k/(LD) ≤ (86Δ_c/a) D⁻¹`. -/
lemma kD_le_near (h : Subcrit a d) {R : ℝ} (hR : a ≤ R) :
    kD a d R ≤ 86 * Δc a d / a * (1 / D a d R) := by
  have ha := h.ha
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have hD := h.Dpos hR
  have hL := h.Lker_pos
  have hk : a / R ^ 3 ≤ 1 / a ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ ha.le hR 3]
  have hiL := invL_le h
  unfold kD k
  calc 2 * (a / R ^ 3) / (Lker a d * D a d R) =
        2 * (a / R ^ 3) * (1 / Lker a d) * (1 / D a d R) := by field_simp
    _ ≤ 2 * (1 / a ^ 2) * (43 * a * Δc a d) * (1 / D a d R) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (by linarith) hiL (by positivity) (by positivity)
    _ = 86 * Δc a d / a * (1 / D a d R) := by field_simp; ring

/-- Beyond `2a`: `2k/(LD) ≤ 12a²/R³`. -/
lemma kD_le_far (h : Subcrit a d) {R : ℝ} (hR : 2 * a ≤ R) :
    kD a d R ≤ 12 * a ^ 2 * (1 / R ^ (1 + 2)) := by
  have ha := h.ha
  have hRa : a ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hD := h.Dpos hRa
  have hD3 := h.D_ge_third hR
  have hL := h.Lker_pos
  have hiL : 1 / Lker a d ≤ 2 * a := by
    rw [div_le_iff₀ hL]; have := h.Lker_ge
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hiD : 1 / D a d R ≤ 3 := by rw [div_le_iff₀ hD]; linarith
  unfold kD k
  calc 2 * (a / R ^ 3) / (Lker a d * D a d R) =
        2 * (a / R ^ 3) * (1 / Lker a d) * (1 / D a d R) := by field_simp
    _ ≤ 2 * (a / R ^ 3) * (2 * a) * 3 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hiL (by positivity)) hiD (by positivity)
          (by positivity)
    _ = 12 * a ^ 2 * (1 / R ^ (1 + 2)) := by field_simp; ring

/-- `∫_a^∞ 3ad²/R⁴ dR = d²/a² ≤ 27/4`. -/
lemma int_Bterm (h : Subcrit a d) :
    ∫ R in Ioi a, 3 * a * d ^ 2 * (1 / R ^ (2 + 2)) ≤ 27 / 4 := by
  have ha := h.ha
  have hi := integral_Ioi_inv_pow 2 ha
  rw [MeasureTheory.integral_const_mul, hi.2]
  have hd2 := d_sq_le h
  have e : 3 * a * d ^ 2 * (1 / ((((2:ℕ):ℝ) + 1) * a ^ (2 + 1))) = d ^ 2 / a ^ 2 := by
    push_cast; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]; linarith

/-- **`eq:crit2`, first bound**: `∫_a^∞ (k + K) dR/(LD) ≤ 1400`, uniformly in the impact. -/
theorem crit2_first (h : Subcrit a d) : ∫ R in Ioi a, critDens a d R ≤ 1400 := by
  have ha := h.ha
  have h2a : a ≤ 2 * a := by linarith
  have hB := (integral_Ioi_inv_pow 2 ha).1.const_mul (3 * a * d ^ 2)
  have hA := integrableOn_kD h
  have hle : ∫ R in Ioi a, critDens a d R ≤
      (∫ R in Ioi a, kD a d R) + ∫ R in Ioi a, 3 * a * d ^ 2 * (1 / R ^ (2 + 2)) :=
    calc ∫ R in Ioi a, critDens a d R
        ≤ ∫ R in Ioi a, (kD a d R + 3 * a * d ^ 2 * (1 / R ^ (2 + 2))) :=
          setIntegral_mono_on (integrableOn_critDens h) (hA.add hB) measurableSet_Ioi
            (fun R hR => critDens_le h hR.le)
      _ = _ := integral_add hA hB
  have hsplit : ∫ R in Ioi a, kD a d R =
      (∫ R in a..(2 * a), kD a d R) + ∫ R in Ioi (2 * a), kD a d R :=
    (intervalIntegral.integral_interval_add_Ioi hA (hA.mono_set (Ioi_subset_Ioi h2a))).symm
  have hnear : ∫ R in a..(2 * a), kD a d R ≤ 1376 := by
    have hi : ∫ R in a..(2 * a), kD a d R ≤ ∫ R in a..(2 * a), 86 * Δc a d / a * (1 / D a d R) :=
      intervalIntegral.integral_mono_on h2a
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2a).2
          (hA.mono_set Ioc_subset_Ioi_self))
        ((h.intervalIntegrable_of h.continuousOn_invD' le_rfl h2a).const_mul _)
        (fun R hR => kD_le_near h hR.1)
    rw [intervalIntegral.integral_const_mul] at hi
    have ht := travel_two_le h
    have hΔN := Δ_mul_Nc_le h
    have hΔ := h.Δpos
    have : 86 * Δc a d / a * travel a d (2 * a) ≤ 1376 := by
      calc 86 * Δc a d / a * travel a d (2 * a) ≤ 86 * Δc a d / a * (8 * a * Nc a d) :=
            mul_le_mul_of_nonneg_left ht (by positivity)
        _ = 688 * (Δc a d * Nc a d) := by field_simp; ring
        _ ≤ 1376 := by linarith
    unfold travel at this
    linarith
  have hfar : ∫ R in Ioi (2 * a), kD a d R ≤ 3 / 2 := by
    have := setIntegral_le_pow (by linarith : (0:ℝ) < 2 * a) (hA.mono_set (Ioi_subset_Ioi h2a)) 1
      (12 * a ^ 2) (fun R hR => kD_le_far h hR.le)
    have e : 12 * a ^ 2 * (1 / (((1:ℕ) + 1 : ℝ) * (2 * a) ^ (1 + 1))) = 3 / 2 := by
      push_cast; field_simp; ring
    linarith
  have hBt := int_Bterm h
  linarith

/-- **`eq:crit2`, second bound**: `∫_a^∞ (k + K) s dR/(LD) ≤ 12000 a N_c`. -/
theorem crit2_second (h : Subcrit a d) :
    ∫ R in Ioi a, critDens a d R * travel a d R ≤ 12000 * a * Nc a d := by
  have ha := h.ha
  have hΔ := h.Δpos
  have hN := Nc_ge_one a d
  have h2a : a ≤ 2 * a := by linarith
  have hd2 := d_sq_le h
  have hs : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 hΔ
  have htc : ContinuousOn (travel a d) (Ioi a) := fun R hR =>
    (h.hasDerivAt_primitive h.continuousOn_invD' hR.le).continuousAt.continuousWithinAt
  -- the two pieces `2k s/(LD)` and `3ad² s/R⁴`
  have hAs : IntegrableOn (fun R => kD a d R * travel a d R) (Ioi a) :=
    integrableOn_of_le_pow ha ((continuousOn_kD h).mul htc) 0
      (4 * a ^ 2 / Real.sqrt (Δc a d) / Real.sqrt (Δc a d))
      (fun R hR => mul_nonneg (kD_nonneg h hR.le) (h.travel_nonneg hR.le))
      (fun R hR => by
        have hR0 : 0 < R := lt_trans ha hR
        have hk := kD_le_crude h hR.le
        have ht := h.travel_le hR.le
        calc kD a d R * travel a d R ≤ 4 * a ^ 2 / Real.sqrt (Δc a d) * (1 / R ^ (1 + 2)) *
              (R / Real.sqrt (Δc a d)) :=
              mul_le_mul hk ht (h.travel_nonneg hR.le) (by positivity)
          _ = _ := by field_simp; ring)
  have hBs : IntegrableOn (fun R => 3 * a * d ^ 2 * (1 / R ^ (2 + 2)) * travel a d R) (Ioi a) :=
    integrableOn_of_le_pow ha
      ((continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow _) fun R hR =>
        pow_ne_zero _ (lt_trans ha hR).ne')).mul htc) 1
      (3 * a * d ^ 2 / Real.sqrt (Δc a d))
      (fun R hR => by
        have := h.travel_nonneg hR.le; have : 0 < R := lt_trans ha hR; positivity)
      (fun R hR => by
        have hR0 : 0 < R := lt_trans ha hR
        have ht := h.travel_le hR.le
        calc 3 * a * d ^ 2 * (1 / R ^ (2 + 2)) * travel a d R ≤
              3 * a * d ^ 2 * (1 / R ^ (2 + 2)) * (R / Real.sqrt (Δc a d)) :=
              mul_le_mul_of_nonneg_left ht (by positivity)
          _ = _ := by field_simp; ring)
  have hle : ∫ R in Ioi a, critDens a d R * travel a d R ≤
      (∫ R in Ioi a, kD a d R * travel a d R) +
        ∫ R in Ioi a, 3 * a * d ^ 2 * (1 / R ^ (2 + 2)) * travel a d R :=
    calc ∫ R in Ioi a, critDens a d R * travel a d R
        ≤ ∫ R in Ioi a, (kD a d R * travel a d R +
            3 * a * d ^ 2 * (1 / R ^ (2 + 2)) * travel a d R) :=
          setIntegral_mono_on (integrableOn_critDens_travel h) (hAs.add hBs) measurableSet_Ioi
            (fun R hR => by
              have := mul_le_mul_of_nonneg_right (critDens_le h hR.le) (h.travel_nonneg hR.le)
              linarith)
      _ = _ := integral_add hAs hBs
  -- `3ad² s/R⁴` with `s ≤ 8aN_c + 3R`
  have hBbound : ∫ R in Ioi a, 3 * a * d ^ 2 * (1 / R ^ (2 + 2)) * travel a d R ≤
      85 * a * Nc a d := by
    have hint : IntegrableOn (fun R => 24 * a ^ 2 * d ^ 2 * Nc a d * (1 / R ^ (2 + 2)) +
        9 * a * d ^ 2 * (1 / R ^ (1 + 2))) (Ioi a) :=
      ((integral_Ioi_inv_pow 2 ha).1.const_mul _).add ((integral_Ioi_inv_pow 1 ha).1.const_mul _)
    have h1 : ∫ R in Ioi a, 3 * a * d ^ 2 * (1 / R ^ (2 + 2)) * travel a d R ≤
        ∫ R in Ioi a, (24 * a ^ 2 * d ^ 2 * Nc a d * (1 / R ^ (2 + 2)) +
          9 * a * d ^ 2 * (1 / R ^ (1 + 2))) :=
      setIntegral_mono_on hBs hint measurableSet_Ioi (fun R hR => by
      have hR0 : 0 < R := lt_trans ha hR
      have ht := travel_le_lin h hR.le
      calc 3 * a * d ^ 2 * (1 / R ^ (2 + 2)) * travel a d R ≤
            3 * a * d ^ 2 * (1 / R ^ (2 + 2)) * (8 * a * Nc a d + 3 * R) :=
            mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := by field_simp; ring)
    rw [integral_add ((integral_Ioi_inv_pow 2 ha).1.const_mul _)
      ((integral_Ioi_inv_pow 1 ha).1.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, (integral_Ioi_inv_pow 2 ha).2,
      (integral_Ioi_inv_pow 1 ha).2] at h1
    have e : 24 * a ^ 2 * d ^ 2 * Nc a d * (1 / ((((2:ℕ):ℝ) + 1) * a ^ (2 + 1))) +
        9 * a * d ^ 2 * (1 / ((((1:ℕ):ℝ) + 1) * a ^ (1 + 1))) =
        (8 * Nc a d + 9 / 2) * (d ^ 2 / a) := by
      push_cast; field_simp; ring
    rw [e] at h1
    have hda : d ^ 2 / a ≤ 27 * a / 4 := by rw [div_le_iff₀ ha]; nlinarith
    have : (8 * Nc a d + 9 / 2) * (d ^ 2 / a) ≤ (8 * Nc a d + 9 / 2) * (27 * a / 4) :=
      mul_le_mul_of_nonneg_left hda (by linarith)
    nlinarith
  -- `2k s/(LD)`, split at `2a`
  have hsplit : ∫ R in Ioi a, kD a d R * travel a d R =
      (∫ R in a..(2 * a), kD a d R * travel a d R) +
        ∫ R in Ioi (2 * a), kD a d R * travel a d R :=
    (intervalIntegral.integral_interval_add_Ioi hAs (hAs.mono_set (Ioi_subset_Ioi h2a))).symm
  have hnear : ∫ R in a..(2 * a), kD a d R * travel a d R ≤ 11008 * a := by
    have hi : ∫ R in a..(2 * a), kD a d R * travel a d R ≤
        ∫ R in a..(2 * a), 86 * Δc a d / a * travel a d (2 * a) * (1 / D a d R) :=
      intervalIntegral.integral_mono_on h2a
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2a).2
          (hAs.mono_set Ioc_subset_Ioi_self))
        ((h.intervalIntegrable_of h.continuousOn_invD' le_rfl h2a).const_mul _)
        (fun R hR => by
          have hk := kD_le_near h hR.1
          have ht := h.travel_mono hR.1 hR.2
          have ht0 := h.travel_nonneg hR.1
          have hD := h.Dpos hR.1
          calc kD a d R * travel a d R ≤ 86 * Δc a d / a * (1 / D a d R) * travel a d (2 * a) :=
                mul_le_mul hk ht ht0 (by positivity)
            _ = _ := by ring)
    rw [intervalIntegral.integral_const_mul] at hi
    have ht := travel_two_le h
    have ht0 := h.travel_nonneg h2a
    have hΔN := Δ_mul_Nc_sq_le h
    have hsq : travel a d (2 * a) * travel a d (2 * a) ≤ (8 * a * Nc a d) * (8 * a * Nc a d) :=
      mul_le_mul ht ht ht0 (by positivity)
    have : 86 * Δc a d / a * travel a d (2 * a) * travel a d (2 * a) ≤ 11008 * a := by
      calc 86 * Δc a d / a * travel a d (2 * a) * travel a d (2 * a) =
            86 * Δc a d / a * (travel a d (2 * a) * travel a d (2 * a)) := by ring
        _ ≤ 86 * Δc a d / a * ((8 * a * Nc a d) * (8 * a * Nc a d)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 5504 * a * (Δc a d * Nc a d ^ 2) := by field_simp; ring
        _ ≤ 5504 * a * 2 := mul_le_mul_of_nonneg_left hΔN (by positivity)
        _ = 11008 * a := by ring
    have htr : ∫ R in a..(2 * a), 1 / D a d R = travel a d (2 * a) := rfl
    rw [htr] at hi
    linarith
  have hfar : ∫ R in Ioi (2 * a), kD a d R * travel a d R ≤ 30 * a * Nc a d := by
    have h2 : (0:ℝ) < 2 * a := by linarith
    have hint : IntegrableOn (fun R => 96 * a ^ 3 * Nc a d * (1 / R ^ (1 + 2)) +
        36 * a ^ 2 * (1 / R ^ (0 + 2))) (Ioi (2 * a)) :=
      ((integral_Ioi_inv_pow 1 h2).1.const_mul _).add ((integral_Ioi_inv_pow 0 h2).1.const_mul _)
    have h1 : ∫ R in Ioi (2 * a), kD a d R * travel a d R ≤
        ∫ R in Ioi (2 * a), (96 * a ^ 3 * Nc a d * (1 / R ^ (1 + 2)) +
          36 * a ^ 2 * (1 / R ^ (0 + 2))) :=
      setIntegral_mono_on (hAs.mono_set (Ioi_subset_Ioi h2a)) hint measurableSet_Ioi
      (fun R hR => by
        have hR2 : 2 * a ≤ R := hR.le
        have hR0 : 0 < R := by linarith
        have hk := kD_le_far h hR2
        have ht := travel_le_lin h (by linarith : a ≤ R)
        have ht0 := h.travel_nonneg (by linarith : a ≤ R)
        calc kD a d R * travel a d R ≤ 12 * a ^ 2 * (1 / R ^ (1 + 2)) *
              (8 * a * Nc a d + 3 * R) := mul_le_mul hk ht ht0 (by positivity)
          _ = _ := by field_simp; ring)
    rw [integral_add ((integral_Ioi_inv_pow 1 h2).1.const_mul _)
      ((integral_Ioi_inv_pow 0 h2).1.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, (integral_Ioi_inv_pow 1 h2).2,
      (integral_Ioi_inv_pow 0 h2).2] at h1
    have e : 96 * a ^ 3 * Nc a d * (1 / ((((1:ℕ):ℝ) + 1) * (2 * a) ^ (1 + 1))) +
        36 * a ^ 2 * (1 / ((((0:ℕ):ℝ) + 1) * (2 * a) ^ (0 + 1))) = 12 * a * Nc a d + 18 * a := by
      push_cast; field_simp; ring
    rw [e] at h1
    nlinarith
  nlinarith

/-! ### The coframe moment bound from `eq:crit2` -/

/-- The trace coframe moment `𝒯⁺ = ½(∫ k E₁₁ + ∫ K E₂₂) ds` of `eq:M` in the frame `b = d e¹`, for
`E = s Id + diag(e₁, e₂)`, written in the areal variable `ds = dR/D`, `s = s(R)`. -/
def Tcof (a d : ℝ) (e₁ e₂ : ℝ → ℝ) : ℝ :=
  1 / 2 * ∫ R in Ioi a,
    (k a R * (travel a d R + e₁ R) + Kker a d R * (travel a d R + e₂ R)) / D a d R

namespace Moment

lemma continuousOn_k (h : Subcrit a d) : ContinuousOn (k a) (Ioi a) := fun R hR => by
  have hR0 : 0 < R := lt_trans h.ha hR
  unfold k
  exact (continuousAt_const.div (continuousAt_id.pow 3)
    (pow_ne_zero _ hR0.ne')).continuousWithinAt

lemma continuousOn_D (h : Subcrit a d) : ContinuousOn (D a d) (Ioi a) := fun _ hR =>
  (continuousAt_D a d (lt_trans h.ha hR).ne').continuousWithinAt

lemma continuousOn_travel (h : Subcrit a d) : ContinuousOn (travel a d) (Ioi a) := fun _ hR =>
  (h.hasDerivAt_primitive h.continuousOn_invD' hR.le).continuousAt.continuousWithinAt

lemma continuousOn_Kker (h : Subcrit a d) : ContinuousOn (Kker a d) (Ioi a) := fun R hR => by
  have hRa : a ≤ R := le_of_lt hR
  have hR0 : 0 < R := lt_of_lt_of_le h.ha hRa
  have hl := (h.hasDerivAt_primitive h.continuousOn_lDens' hRa).continuousAt
  have hD := continuousAt_D a d hR0.ne'
  have hk : ContinuousAt (fun R => a / R ^ 3) R :=
    continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero _ hR0.ne')
  unfold Kker k
  exact (hk.add (((continuousAt_const.mul hD).mul hl).div (continuousAt_id.pow 4)
    (pow_ne_zero _ hR0.ne'))).continuousWithinAt

/-- The integrand of the diagonal coframe moment `Tcof`. -/
def tcofDens (a d : ℝ) (e₁ e₂ : ℝ → ℝ) (R : ℝ) : ℝ :=
  (k a R * (travel a d R + e₁ R) + Kker a d R * (travel a d R + e₂ R)) / D a d R

end Moment

open Moment in
/-- Measurable bounded diagonal remainders give an integrable radial density
and the coframe estimate with constants 6000 and 700. -/
theorem kernel_moment_of_crit2 (h : Subcrit a d) {CE : ℝ} {e₁ e₂ : ℝ → ℝ}
    (hm₁ : AEStronglyMeasurable e₁ (volume.restrict (Ioi a)))
    (hm₂ : AEStronglyMeasurable e₂ (volume.restrict (Ioi a)))
    (he₁ : ∀ R, a < R → |e₁ R| ≤ CE) (he₂ : ∀ R, a < R → |e₂ R| ≤ CE) :
    IntegrableOn (tcofDens a d e₁ e₂) (Ioi a) ∧
    ‖((Tcof a d e₁ e₂ : ℂ) - 1) / (Lker a d : ℂ)‖ ≤ 1 / Lker a d + (6000 * a * Nc a d + 700 * CE) := by
  have ha := h.ha
  have hL := h.Lker_pos
  have hCE : 0 ≤ CE := le_trans (abs_nonneg _) (he₁ (a + 1) (by linarith))
  have hg : IntegrableOn (fun R => Lker a d * (critDens a d R * travel a d R + CE * critDens a d R))
      (Ioi a) := ((integrableOn_critDens_travel h).add
        ((integrableOn_critDens h).const_mul CE)).const_mul _
  have hk := (continuousOn_k h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hK := (continuousOn_Kker h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have htr := (continuousOn_travel h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hD := (continuousOn_D h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (tcofDens a d e₁ e₂) (volume.restrict (Ioi a)) :=
    (((hk.aemeasurable.mul (htr.aemeasurable.add hm₁.aemeasurable)).add
      (hK.aemeasurable.mul (htr.aemeasurable.add hm₂.aemeasurable))).div
        hD.aemeasurable).aestronglyMeasurable
  have hdom : ∀ᵐ R ∂volume.restrict (Ioi a),
      ‖tcofDens a d e₁ e₂ R‖ ≤ Lker a d * (critDens a d R * travel a d R + CE * critDens a d R) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro R hR
    have hRa : a ≤ R := hR.le
    have hR0 : 0 < R := lt_of_lt_of_le ha hRa
    have hD := h.Dpos hRa
    have hk : 0 ≤ k a R := by unfold k; positivity
    have hK := h.Kker_nonneg hRa
    have ht := h.travel_nonneg hRa
    have h1 := abs_le.1 (he₁ R hR)
    have h2 := abs_le.1 (he₂ R hR)
    unfold tcofDens
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have e : Lker a d * (critDens a d R * travel a d R + CE * critDens a d R) * D a d R =
        (k a R + Kker a d R) * (travel a d R + CE) := by
      unfold critDens; field_simp
    rw [e, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hk, mul_le_mul_of_nonneg_left h1.2 hk,
      mul_le_mul_of_nonneg_left h2.1 hK, mul_le_mul_of_nonneg_left h2.2 hK]
  refine ⟨hg.mono' hmeas hdom, ?_⟩
  have hbound := norm_integral_le_of_norm_le hg hdom
  unfold tcofDens at hbound
  rw [integral_const_mul, integral_add (integrableOn_critDens_travel h)
    ((integrableOn_critDens h).const_mul CE), integral_const_mul] at hbound
  have c1 := crit2_first h
  have c2 := crit2_second h
  have hT : |Tcof a d e₁ e₂| ≤ Lker a d * (6000 * a * Nc a d + 700 * CE) := by
    unfold Tcof
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    rw [Real.norm_eq_abs] at hbound
    have : Lker a d * ((∫ R in Ioi a, critDens a d R * travel a d R) +
        CE * ∫ R in Ioi a, critDens a d R) ≤ Lker a d * (12000 * a * Nc a d + CE * 1400) :=
      mul_le_mul_of_nonneg_left (add_le_add c2 (mul_le_mul_of_nonneg_left c1 hCE)) hL.le
    nlinarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
    show ((Tcof a d e₁ e₂ : ℂ) - 1) = ((Tcof a d e₁ e₂ - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hL]
  have e : (1 / Lker a d + (6000 * a * Nc a d + 700 * CE)) * Lker a d =
      1 + Lker a d * (6000 * a * Nc a d + 700 * CE) := by field_simp
  rw [e]
  have := abs_sub (Tcof a d e₁ e₂) 1
  rw [abs_one] at this
  linarith

/-- A uniform subcritical gap makes `N_c` uniformly bounded, so the moment constant `κ` of
`BochnerFit.FitData` can be taken uniform on the sky. -/
lemma Nc_le_of_gap (h : Subcrit a d) {δ : ℝ} (hδ : 0 < δ) (hΔ : δ ≤ Δc a d) :
    Nc a d ≤ 1 + Real.log (1 / δ) := by
  unfold Nc; rw [abs_log_Δ h]
  have hΔp := h.Δpos
  have : Real.log (1 / Δc a d) ≤ Real.log (1 / δ) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hδ hΔ)
  linarith

/-! ### Non-circular a priori bound on `ζ` (`lem:apriori`, ll. 710–713) -/

/-- `N_c ≤ 3 + 2(a - c)/a`, from `log(1/Δ_c)/2 ≤ 1 + (a - c)/a`. -/
lemma Nc_le_delay (h : Subcrit a d) : Nc a d ≤ 3 + 2 * ((a - intercept a d) / a) := by
  have := h.delay_ratio_log
  unfold Nc; rw [abs_log_Δ h]; linarith

/-- The fixed-point data of `eq:homotopy` together with the **pointwise** `eq:crit2` moment bound
`|𝒯⁺ - 1|/L ≤ 1/L + C₂ a N_c + C₁ C_E`, whose right side varies over the sky through
`N_c = 1 + |log Δ_c|` (`kernel_moment_of_crit2` supplies it with `C₂ = 6000`, `C₁ = 700`).
Unlike `BochnerFit.FitData`, no sky-constant moment bound `κ` is assumed. -/
structure CritFit (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) where
  a : ℝ
  ubar : ℝ
  C₁ : ℝ
  C₂ : ℝ
  CE : ℝ
  d : Ω → ℝ
  ζ : ℂ
  Tplus : Ω → ℂ
  sub : ∀ ω, Subcrit a (d ω)
  hu : 0 < ubar
  hC₁ : 0 ≤ C₁
  hC₂ : 0 ≤ C₂
  hCE : 0 ≤ CE
  meas_c : Measurable fun ω => intercept a (d ω)
  int_c : Integrable (fun ω => intercept a (d ω)) P
  int_invL : Integrable (fun ω => 1 / Lker a (d ω)) P
  int_T : Integrable (fun ω => (Tplus ω - 1) / (Lker a (d ω) : ℂ)) P
  /-- `eq:fit`, first equation: `⟨c⟩ = ū` -/
  fit : ∫ ω, intercept a (d ω) ∂P = ubar
  /-- `eq:homotopy`: `P_* ζ = ⟨(𝒯⁺ - 1)/L⟩` -/
  homotopy : ((∫ ω, 1 / Lker a (d ω) ∂P : ℝ) : ℂ) * ζ =
    ∫ ω, (Tplus ω - 1) / (Lker a (d ω) : ℂ) ∂P
  /-- the pointwise `eq:crit2` bound -/
  crit2 : ∀ ω, ‖(Tplus ω - 1) / (Lker a (d ω) : ℂ)‖ ≤
    1 / Lker a (d ω) + (C₂ * a * Nc a (d ω) + C₁ * CE)

/-- **Non-circular a priori confinement of `ζ` (`lem:apriori`).** Since `0 < Δ_c ≤ 1`,
`N_c ≤ 3 + 2(a - c)/a`, so `⟨c⟩ = ū` gives `⟨N_c⟩ ≤ 3 + 2(1 - ū/a) ≤ 5`. Averaging the pointwise
`eq:crit2` bound gives `P_*|ζ| ≤ P_* + 5C₂a + C₁C_E`, and `P_* ≥ e^{-9}a/2` cancels the scale:
`|ζ| ≤ 1 + 10e⁹C₂ + 2e⁹C₁C_E/ū`, independent of `a` and `Δ_c`. -/
theorem apriori_confinement_of_crit2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : CritFit Ω P) :
    ‖X.ζ‖ ≤ 1 + 10 * Real.exp 9 * X.C₂ + 2 * Real.exp 9 * X.C₁ * X.CE / X.ubar := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have ha := (X.sub ω₀).ha
  have hu := X.hu
  have hC₁ := X.hC₁
  have hC₂ := X.hC₂
  have hCE := X.hCE
  have hP := BochnerFit.pstar_ge_of_fit X.sub X.hu X.meas_c X.int_c X.int_invL X.fit
  set Ps := ∫ ω, 1 / Lker X.a (X.d ω) ∂P
  have hPs : 0 < Ps := lt_of_lt_of_le (by positivity) hP
  -- `ū ≤ a`, since `c ≤ a` on every ray
  have hua : X.ubar ≤ X.a := by
    rw [← X.fit]
    have : ∫ ω, intercept X.a (X.d ω) ∂P ≤ ∫ _ω, X.a ∂P :=
      integral_mono X.int_c (integrable_const _) (fun ω => (X.sub ω).intercept_le)
    simpa using this
  set K := 5 * X.C₂ * X.a + X.C₁ * X.CE
  have hmaj : Integrable (fun ω => 1 / Lker X.a (X.d ω) + K - 2 * X.C₂ * intercept X.a (X.d ω))
      P := (X.int_invL.add (integrable_const K)).sub (X.int_c.const_mul _)
  have hpt : ∀ ω, ‖(X.Tplus ω - 1) / (Lker X.a (X.d ω) : ℂ)‖ ≤
      1 / Lker X.a (X.d ω) + K - 2 * X.C₂ * intercept X.a (X.d ω) := fun ω => by
    have h1 := X.crit2 ω
    have hN := Nc_le_delay (X.sub ω)
    have h2 : X.C₂ * X.a * Nc X.a (X.d ω) ≤
        X.C₂ * X.a * (3 + 2 * ((X.a - intercept X.a (X.d ω)) / X.a)) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    have e : X.C₂ * X.a * (3 + 2 * ((X.a - intercept X.a (X.d ω)) / X.a)) =
        5 * X.C₂ * X.a - 2 * X.C₂ * intercept X.a (X.d ω) := by field_simp; ring
    linarith
  have hint : ∫ ω, (1 / Lker X.a (X.d ω) + K - 2 * X.C₂ * intercept X.a (X.d ω)) ∂P =
      Ps + K - 2 * X.C₂ * X.ubar := by
    have e1 := integral_sub (X.int_invL.add (integrable_const K)) (X.int_c.const_mul (2 * X.C₂))
    have e2 := integral_add X.int_invL (integrable_const K)
    simp only [Pi.add_apply] at e1
    rw [e1, e2, integral_const_mul, X.fit, integral_const, probReal_univ, one_smul]
  have hn : Ps * ‖X.ζ‖ ≤ Ps + K := by
    have h1 : ‖((Ps : ℝ) : ℂ) * X.ζ‖ = Ps * ‖X.ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hPs.le]
    rw [← h1, X.homotopy]
    calc ‖∫ ω, (X.Tplus ω - 1) / (Lker X.a (X.d ω) : ℂ) ∂P‖
        ≤ ∫ ω, ‖(X.Tplus ω - 1) / (Lker X.a (X.d ω) : ℂ)‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (1 / Lker X.a (X.d ω) + K - 2 * X.C₂ * intercept X.a (X.d ω)) ∂P :=
          integral_mono X.int_T.norm hmaj hpt
      _ = Ps + K - 2 * X.C₂ * X.ubar := hint
      _ ≤ Ps + K := by nlinarith
  have hexp : Real.exp 9 * Real.exp (-9) = 1 := by rw [← Real.exp_add]; simp
  have he9 : 0 < Real.exp 9 := Real.exp_pos 9
  -- `a ≤ 2 e⁹ P_*`
  have haP : X.a ≤ 2 * Real.exp 9 * Ps := by
    have := mul_le_mul_of_nonneg_left hP (by positivity : (0:ℝ) ≤ 2 * Real.exp 9)
    nlinarith
  have hK : K ≤ Ps * (10 * Real.exp 9 * X.C₂ + 2 * Real.exp 9 * X.C₁ * X.CE / X.ubar) := by
    have h1 : 5 * X.C₂ * X.a ≤ Ps * (10 * Real.exp 9 * X.C₂) := by nlinarith
    have h2 : X.C₁ * X.CE ≤ Ps * (2 * Real.exp 9 * X.C₁ * X.CE / X.ubar) := by
      have hc : 0 ≤ X.C₁ * X.CE := mul_nonneg hC₁ hCE
      have : X.C₁ * X.CE * X.ubar ≤ X.C₁ * X.CE * (2 * Real.exp 9 * Ps) :=
        mul_le_mul_of_nonneg_left (le_trans hua haP) hc
      rw [show Ps * (2 * Real.exp 9 * X.C₁ * X.CE / X.ubar) =
        X.C₁ * X.CE * (2 * Real.exp 9 * Ps) / X.ubar by ring, le_div_iff₀ hu]
      linarith
    unfold K; rw [mul_add]; linarith
  rw [← sub_nonneg]
  have : 0 ≤ Ps * (1 + 10 * Real.exp 9 * X.C₂ + 2 * Real.exp 9 * X.C₁ * X.CE / X.ubar - ‖X.ζ‖) := by
    nlinarith
  exact (mul_nonneg_iff_of_pos_left hPs).1 this

/-! ## `lem:degree` (Lemma 11): the round seed -/

/-- The round-input trace moment at zero impact,
`𝒯₀⁺(a, 0) = ∫_0^∞ k (s + ū) ds = ∫_a^∞ k (R - a + ū) dR`. -/
def roundT (a ubar : ℝ) : ℝ := ∫ R in Ioi a, k a R * (R - a + ubar)

/-- **`𝒯₀⁺(a, 0) = 1 + (ū - a)/(2a)`.** -/
theorem roundT_eq (ha : 0 < a) (ubar : ℝ) : roundT a ubar = 1 + (ubar - a) / (2 * a) := by
  have h0 := integral_Ioi_inv_pow 0 ha
  have h1 := integral_Ioi_inv_pow 1 ha
  have hpt : ∀ R ∈ Ioi a, k a R * (R - a + ubar) =
      a * (1 / R ^ (0 + 2)) + a * (ubar - a) * (1 / R ^ (1 + 2)) := by
    intro R hR
    have hR0 : 0 < R := lt_trans ha hR
    unfold k; field_simp; ring
  unfold roundT
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_add (h0.1.const_mul _) (h1.1.const_mul _), integral_const_mul,
    integral_const_mul, h0.2, h1.2]
  push_cast; field_simp; ring

/-- **Round seed values**: with `P_* = ⟨1/L⟩` and the homotopy normalization at zero impact,
`ζ = (ū - a)/(2a)` and the source `𝒮₀ = (1 + ζ - 𝒯₀⁺)/L` vanishes, for every `a > 0`. -/
theorem round_seed_values {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ha : 0 < a) (ubar : ℝ) {ζ : ℂ}
    (hhom : ((∫ _ω : Ω, 1 / Lker a 0 ∂P : ℝ) : ℂ) * ζ =
      ∫ _ω : Ω, ((roundT a ubar : ℂ) - 1) / (Lker a 0 : ℂ) ∂P) :
    roundT a ubar = 1 + (ubar - a) / (2 * a) ∧ ζ = (((ubar - a) / (2 * a) : ℝ) : ℂ) ∧
      (1 + ζ - roundT a ubar) / (Lker a 0 : ℂ) = 0 := by
  have hT := roundT_eq ha ubar
  have hLpos : 0 < Lker a 0 := (⟨ha, le_rfl, dc_pos ha⟩ : Subcrit a 0).Lker_pos
  have hL' : (Lker a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hLpos.ne'
  simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at hhom
  have hz : ζ = (roundT a ubar : ℂ) - 1 := by
    have e : ((1 / Lker a 0 : ℝ) : ℂ) = 1 / (Lker a 0 : ℂ) := by push_cast; ring
    rw [e] at hhom
    field_simp at hhom
    linear_combination hhom
  have hz' : ζ = (((ubar - a) / (2 * a) : ℝ) : ℂ) := by
    rw [hz, hT]; push_cast; ring
  refine ⟨hT, hz', ?_⟩
  rw [hz]; simp

open NullPenrose.SphereCalculus in
/-- **Round-seed uniqueness**: at `t = 0` the input is round, so all four source derivatives of
`eq:boch` vanish (`M_E = 0`). The sphere Bochner maximum principle then forces `b ≡ 0`, and the
first fitting equation `⟨c⟩ = ū` with `c(a, 0) = a` forces `a = ū`. -/
theorem round_seed_unique {b : V3 → V3} (hb : ContDiff ℝ 2 b)
    (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
    (hME : ∀ x ∈ S2, ∀ u v : V3, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → x ⬝ᵥ u = 0 → x ⬝ᵥ v = 0 →
      ∀ F' C' : ℝ, HasDerivAt (fun t => divA b (gc x u t)) F' 0 →
        HasDerivAt (fun t => curlA b (gc x v t)) C' 0 → |F'| + |C'| ≤ 0)
    {a ubar : ℝ} (hfit : ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb = ubar) :
    (∀ x ∈ S2, b x = 0) ∧ a = ubar := by
  have hbd := sphere_field_bound hb htan hME
  have hz : ∀ x ∈ S2, b x = 0 := fun x hx => by
    have h1 := hbd x hx
    rw [mul_zero] at h1
    exact eq_zero_of_dot_self_le
      (Real.sqrt_eq_zero'.1 (le_antisymm h1 (Real.sqrt_nonneg _)))
  refine ⟨hz, ?_⟩
  have hpt : ∀ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS b ω.1 ω.2)) = a := fun ω => by
    have : sqS b ω.1 ω.2 = 0 := by
      unfold sqS; rw [hz _ (nVec_dot_self _ _)]; simp
    rw [this, Real.sqrt_zero, intercept_zero]
  simp_rw [hpt] at hfit
  simpa using hfit

/-- A function vanishing at `0` and bounded by `C ε²` near `0` has derivative `0` there. -/
lemma hasDerivAt_zero_of_sq_bound {g : ℝ → ℝ} {C : ℝ} (h0 : g 0 = 0)
    (hb : ∀ᶠ ε in 𝓝 (0:ℝ), |g ε| ≤ C * ε ^ 2) : HasDerivAt g 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun ε => g (0 + ε) - g 0 - ε • (0:ℝ)) =O[𝓝 0] fun ε : ℝ => ε ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C (hb.mono fun ε hε => ?_)
    rw [zero_add, h0, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ε)]
    exact hε
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))

lemma lt_dc (ha : 0 < a) : a < dc a := by
  unfold dc
  have : 1 ≤ Real.sqrt 3 := by
    calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
  nlinarith

lemma eventually_small {ubar : ℝ} (hu : 0 < ubar) (A : ℝ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), |ε| * A < ubar / 2 := by
  have hc : Tendsto (fun ε : ℝ => |ε| * A) (𝓝 0) (𝓝 (|(0:ℝ)| * A)) :=
    (continuous_abs.mul continuous_const).tendsto 0
  rw [abs_zero, zero_mul] at hc
  exact (hc.eventually (Iio_mem_nhds (by linarith))).mono fun _ h => h

/-- **The intercept is even in the impact**: `ε ↦ c(ū + εȧ, |εḋ|)` has derivative `ȧ` at `0`
(`∂_a c(a, 0) = 1` and `∂_b c(a, 0) = 0`), from the quadratic delay bound. -/
theorem hasDerivAt_intercept_seed {ubar : ℝ} (hu : 0 < ubar) (adot ddot : ℝ) :
    HasDerivAt (fun ε => intercept (ubar + ε * adot) |ε * ddot|) adot 0 := by
  have hg : HasDerivAt (fun ε => intercept (ubar + ε * adot) |ε * ddot| - (ubar + ε * adot))
      0 0 := by
    refine hasDerivAt_zero_of_sq_bound (C := 4 * ddot ^ 2 / ubar) (by simp [intercept_zero]) ?_
    filter_upwards [eventually_small hu (|adot| + |ddot|)] with ε hε
    have hεa : |ε * adot| ≤ |ε| * (|adot| + |ddot|) := by
      rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg ddot]
    have hεd : |ε * ddot| ≤ |ε| * (|adot| + |ddot|) := by
      rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg adot]
    have ha' : ubar / 2 < ubar + ε * adot := by linarith [neg_abs_le (ε * adot)]
    have hd' : |ε * ddot| ≤ ubar + ε * adot := by linarith
    have hS : Subcrit (ubar + ε * adot) |ε * ddot| :=
      ⟨by linarith, abs_nonneg _, lt_of_le_of_lt hd' (lt_dc (by linarith))⟩
    have h1 := hS.delay_quadratic hd'
    have h2 := hS.intercept_le
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hd2 : |ε * ddot| ^ 2 = ε ^ 2 * ddot ^ 2 := by rw [sq_abs]; ring
    calc ubar + ε * adot - intercept (ubar + ε * adot) |ε * ddot|
        ≤ 2 * |ε * ddot| ^ 2 / (ubar + ε * adot) := h1
      _ ≤ 2 * |ε * ddot| ^ 2 / (ubar / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) ha'.le
      _ = 4 * ddot ^ 2 / ubar * ε ^ 2 := by rw [hd2]; field_simp; ring
  have hlin : HasDerivAt (fun ε : ℝ => ubar + ε * adot) adot 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const adot).const_add ubar
  convert hg.add hlin using 1
  · funext ε; simp only [Pi.add_apply]; ring
  · ring

/-- `0 ≤ L(a, d) - L(a, 0) ≤ 8d²/a³` for `d ≤ a`. -/
theorem Lker_sub_le (h : Subcrit a d) (hda : d ≤ a) :
    0 ≤ Lker a d - Lker a 0 ∧ Lker a d - Lker a 0 ≤ 8 * d ^ 2 / a ^ 3 := by
  have ha := h.ha
  have h0 : Subcrit a 0 := ⟨ha, le_rfl, dc_pos ha⟩
  have hΔ : 1 / 4 ≤ Δc a d := by
    rw [Δc_eq a d ha.ne']
    have : 4 * d ^ 2 / (27 * a ^ 2) ≤ 4 / 27 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [h.hd0]
    linarith
  have hs : 1 / 2 ≤ Real.sqrt (Δc a d) := by
    calc (1:ℝ) / 2 = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Δc a d) := Real.sqrt_le_sqrt (by linarith)
  have hpt : ∀ R ∈ Ioi a, lDens a d R - lDens a 0 R ≤ 24 * d ^ 2 * (1 / R ^ (2 + 2)) ∧
      0 ≤ lDens a d R - lDens a 0 R := by
    intro R hR
    have hRa : a ≤ R := hR.le
    have hR0 : 0 < R := lt_trans ha hR
    have hD := h.Dpos hRa
    have hD1 := D_le_one (d := d) ha hRa
    have hDh : 1 / 2 ≤ D a d R := le_trans hs (sqrt_Δc_le_D ha hRa)
    have hD2 := D_sq ha h.hd0 h.hd hRa
    have hf0 := f_nonneg ha hRa
    have hf1 := (f_lt_one ha hRa).le
    have hD0 : D a 0 R = 1 := by unfold D Q; simp
    unfold lDens; rw [hD0]
    have hQ : 1 - D a d R ^ 2 ≤ d ^ 2 / R ^ 2 := by
      have e : 1 - D a d R ^ 2 = f a R * d ^ 2 / R ^ 2 := by rw [hD2]; unfold Q; ring
      rw [e]
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith [sq_nonneg d]
    generalize D a d R = DD at hD hD1 hDh hQ ⊢
    have e : f a R / (R ^ 2 * DD ^ 3) - f a R / (R ^ 2 * 1 ^ 3) =
        f a R / R ^ 2 * ((1 - DD ^ 3) / DD ^ 3) := by field_simp
    rw [e]
    have hA : 0 ≤ (1 - DD ^ 3) / DD ^ 3 :=
      div_nonneg (by nlinarith [pow_le_one₀ hD.le hD1 (n := 3)]) (by positivity)
    have hB : (1 - DD ^ 3) / DD ^ 3 ≤ 24 * (d ^ 2 / R ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 1 - DD ^ 3 ≤ 3 * (1 - DD ^ 2) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hD1) (by nlinarith : (0:ℝ) ≤ 2 + 2 * DD - DD ^ 2)]
      have hD3 : 1 / 8 ≤ DD ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hDh 3; norm_num at this ⊢; linarith
      nlinarith [mul_nonneg (div_nonneg (sq_nonneg d) (sq_nonneg R)) (sub_nonneg.2 hD3)]
    constructor
    · calc f a R / R ^ 2 * ((1 - DD ^ 3) / DD ^ 3) ≤ 1 / R ^ 2 * (24 * (d ^ 2 / R ^ 2)) :=
            mul_le_mul (div_le_div_of_nonneg_right hf1 (by positivity)) hB hA (by positivity)
        _ = 24 * d ^ 2 * (1 / R ^ (2 + 2)) := by field_simp; ring
    · exact mul_nonneg (div_nonneg hf0 (by positivity)) hA
  have hint := h.integrableOn_lDens.sub h0.integrableOn_lDens
  have e : Lker a d - Lker a 0 = ∫ R in Ioi a, (lDens a d R - lDens a 0 R) :=
    (integral_sub h.integrableOn_lDens h0.integrableOn_lDens).symm
  rw [e]
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun R hR => (hpt R hR).2, ?_⟩
  have := setIntegral_le_pow (φ := fun R => lDens a d R - lDens a 0 R) ha hint 2 (24 * d ^ 2)
    (fun R hR => (hpt R hR).1)
  have e2 : 24 * d ^ 2 * (1 / ((((2:ℕ):ℝ) + 1) * a ^ (2 + 1))) = 8 * d ^ 2 / a ^ 3 := by
    push_cast; field_simp; ring
  linarith

/-- **`L` is even in the impact**: `ε ↦ L(ū, |εḋ|)` has derivative `0` at `0`. -/
theorem hasDerivAt_Lker_seed {ubar : ℝ} (hu : 0 < ubar) (ddot : ℝ) :
    HasDerivAt (fun ε => Lker ubar |ε * ddot|) 0 0 := by
  have hg : HasDerivAt (fun ε => Lker ubar |ε * ddot| - Lker ubar 0) 0 0 := by
    refine hasDerivAt_zero_of_sq_bound (C := 8 * ddot ^ 2 / ubar ^ 3) (by simp) ?_
    filter_upwards [eventually_small hu |ddot|] with ε hε
    have hd' : |ε * ddot| ≤ ubar := by rw [abs_mul]; linarith
    have hS : Subcrit ubar |ε * ddot| :=
      ⟨hu, abs_nonneg _, lt_of_le_of_lt hd' (lt_dc hu)⟩
    obtain ⟨h1, h2⟩ := Lker_sub_le hS hd'
    rw [abs_of_nonneg h1]
    have hd2 : |ε * ddot| ^ 2 = ε ^ 2 * ddot ^ 2 := by rw [sq_abs]; ring
    calc Lker ubar |ε * ddot| - Lker ubar 0 ≤ 8 * |ε * ddot| ^ 2 / ubar ^ 3 := h2
      _ = 8 * ddot ^ 2 / ubar ^ 3 * ε ^ 2 := by rw [hd2]; ring
  simpa using hg.add_const (Lker ubar 0)

/-- The round-seed source `𝒮₀(a) = (1 + ζ(a) - 𝒯₀⁺(a, 0))/L(a, 0)` with `ζ(a) = (ū - a)/(2a)`. -/
def roundS (a ubar : ℝ) : ℝ := (1 + (ubar - a) / (2 * a) - roundT a ubar) / Lker a 0

theorem roundS_eq_zero (ha : 0 < a) (ubar : ℝ) : roundS a ubar = 0 := by
  unfold roundS; rw [roundT_eq ha]; simp

/-- **`∂_a 𝒮₀ = 0`**: `𝒮₀` vanishes identically in `a`. -/
theorem hasDerivAt_roundS {ubar : ℝ} (hu : 0 < ubar) (adot : ℝ) :
    HasDerivAt (fun ε => roundS (ubar + ε * adot) ubar) 0 0 := by
  have hc : Tendsto (fun ε : ℝ => ubar + ε * adot) (𝓝 0) (𝓝 (ubar + 0 * adot)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
  rw [zero_mul, add_zero] at hc
  exact (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    ((hc.eventually (Ioi_mem_nhds hu)).mono fun ε hε => roundS_eq_zero hε ubar)

/-- **Degree one (`lem:degree`)**: at the round seed `(ū, 0)` the derivative of `Id - 𝓕₀` is the
identity. Its scale component `⟨c⟩ - ū` has derivative `ȧ` in every direction `(ȧ, ḋ)`; the
source `𝒮₀` has `a`-derivative `0`; and the kernel `L` has impact-derivative `0`. -/
theorem degree_one {ubar : ℝ} (hu : 0 < ubar) (adot ddot : ℝ) :
    HasDerivAt (fun ε => intercept (ubar + ε * adot) |ε * ddot| - ubar) adot 0 ∧
      HasDerivAt (fun ε => roundS (ubar + ε * adot) ubar) 0 0 ∧
      HasDerivAt (fun ε => Lker ubar |ε * ddot|) 0 0 :=
  ⟨by simpa using (hasDerivAt_intercept_seed hu adot ddot).sub_const ubar,
    hasDerivAt_roundS hu adot, hasDerivAt_Lker_seed hu ddot⟩

/-! ### Evenness of `𝒯₀⁺` and `𝒮₀` in the impact (`lem:degree`, ll. 740–746) -/

/-- The round-input trace moment at impact `d`: with `E₀ = (s + ū) Id` and, in the frame
`b = d e¹`, `𝒦 = K Id + k'l b⊗b = diag(k, K)`,
`𝒯₀⁺(a, d) = ½ tr ∫ 𝒦 E₀ ds = ½ ∫_a^∞ (k + K)(s(R) + ū) dR/D = ∫ (s + ū)(K + ½d²k'l) ds`.
It depends on `b` only through `d² = |b|²`. -/
def T0plus (ubar a d : ℝ) : ℝ := Tcof a d (fun _ => ubar) (fun _ => ubar)

lemma D_zero (a R : ℝ) : D a 0 R = 1 := by unfold D Q; simp

lemma travel_zero (a R : ℝ) : travel a 0 R = R - a := by unfold travel; simp [D_zero]

lemma Kker_zero (a R : ℝ) : Kker a 0 R = k a R := by unfold Kker; simp

/-- At zero impact `𝒯₀⁺(a, 0) = roundT a ū = 1 + (ū - a)/(2a)`. -/
theorem T0plus_zero (a ubar : ℝ) : T0plus ubar a 0 = roundT a ubar := by
  unfold T0plus Tcof roundT
  simp_rw [D_zero, travel_zero, Kker_zero, div_one, ← two_mul]
  rw [integral_const_mul]; ring

/-- `0 ≤ s(R) - (R - a) ≤ 2d²/a` for `d ≤ a`: the truncated delay is dominated by the total. -/
lemma travel_sub_le (h : Subcrit a d) (hda : d ≤ a) {R : ℝ} (hR : a ≤ R) :
    0 ≤ travel a d R - (R - a) ∧ travel a d R - (R - a) ≤ 2 * d ^ 2 / a := by
  have hii : IntervalIntegrable (fun t => 1 / D a d t) volume a R :=
    h.intervalIntegrable_of h.continuousOn_invD' le_rfl hR
  have e : travel a d R - (R - a) = ∫ t in a..R, (1 / D a d t - 1) := by
    unfold travel; rw [intervalIntegral.integral_sub hii intervalIntegrable_const]; simp
  rw [e, intervalIntegral.integral_of_le hR]
  have hnn : ∀ t ∈ Ioi a, 0 ≤ 1 / D a d t - 1 := fun t ht => (h.delay_bound ht.le).1
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun t ht => hnn t ht.1), ?_⟩
  have h1 : ∫ t in Ioc a R, (1 / D a d t - 1) ≤ ∫ t in Ioi a, (1 / D a d t - 1) :=
    setIntegral_mono_set h.integrableOn_delay
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (Eventually.of_forall fun x (hx : x ∈ Ioc a R) => (Ioc_subset_Ioi_self hx : x ∈ Ioi a))
  have h2 := h.delay_quadratic hda
  unfold intercept at h2
  linarith

/-- **Quadratic control of `𝒯₀⁺` in the impact**: for `d ≤ a` and `ū ≥ 0`,
`0 ≤ 𝒯₀⁺(a, d) - 𝒯₀⁺(a, 0) ≤ d²(39/a² + 9ū/a³)`. -/
theorem T0plus_sub_le (h : Subcrit a d) (hda : d ≤ a) {ubar : ℝ} (hu : 0 ≤ ubar) :
    0 ≤ T0plus ubar a d - T0plus ubar a 0 ∧
      T0plus ubar a d - T0plus ubar a 0 ≤ d ^ 2 * (39 / a ^ 2 + 9 * ubar / a ^ 3) := by
  have ha := h.ha
  have hd0 := h.hd0
  have hL := h.Lker_pos
  have hΔ : 1 / 4 ≤ Δc a d := by
    rw [Δc_eq a d ha.ne']
    have : 4 * d ^ 2 / (27 * a ^ 2) ≤ 4 / 27 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hs : 1 / 2 ≤ Real.sqrt (Δc a d) := by
    calc (1:ℝ) / 2 = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Δc a d) := Real.sqrt_le_sqrt (by linarith)
  have hLle : Lker a d ≤ 8 / a := by
    have h3 : (1 / 2 : ℝ) ^ 3 ≤ Real.sqrt (Δc a d) ^ 3 := pow_le_pow_left₀ (by norm_num) hs 3
    calc Lker a d ≤ 1 / (Real.sqrt (Δc a d) ^ 3 * a) := h.Lker_le
      _ ≤ 1 / ((1 / 2) ^ 3 * a) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h3 ha.le)
      _ = 8 / a := by field_simp; norm_num
  set gd : ℝ → ℝ := fun R =>
    (k a R * (travel a d R + ubar) + Kker a d R * (travel a d R + ubar)) / D a d R
  set g0 : ℝ → ℝ := fun R => 2 * (k a R * (R - a + ubar))
  set mj : ℝ → ℝ := fun R =>
    d ^ 2 * 156 * (1 / R ^ (1 + 2)) + d ^ 2 * 52 * ubar * (1 / R ^ (2 + 2))
  have i0 := integral_Ioi_inv_pow 0 ha
  have i1 := integral_Ioi_inv_pow 1 ha
  have i2 := integral_Ioi_inv_pow 2 ha
  have hgd : IntegrableOn gd (Ioi a) :=
    IntegrableOn.congr_fun (((integrableOn_critDens_travel h).add
      ((integrableOn_critDens h).const_mul ubar)).const_mul (Lker a d)) (fun R hR => by
        have := h.Dpos (le_of_lt hR)
        simp only [gd, Pi.add_apply]; unfold critDens; field_simp) measurableSet_Ioi
  have hg0e : ∀ R ∈ Ioi a, g0 R = 2 * a * (1 / R ^ (0 + 2)) + 2 * a * (ubar - a) * (1 / R ^ (1 + 2)) :=
    fun R hR => by
      have : 0 < R := lt_trans ha hR
      simp only [g0]; unfold k; field_simp; ring
  have hg0 : IntegrableOn g0 (Ioi a) :=
    IntegrableOn.congr_fun ((i0.1.const_mul (2 * a)).add (i1.1.const_mul (2 * a * (ubar - a))))
      (fun R hR => (hg0e R hR).symm) measurableSet_Ioi
  have hmj : IntegrableOn mj (Ioi a) := (i1.1.const_mul _).add (i2.1.const_mul _)
  -- `𝒯₀⁺(a, d) - 𝒯₀⁺(a, 0) = ½ ∫ (gd - g0)`
  have hT0 : T0plus ubar a 0 = 1 / 2 * ∫ R in Ioi a, g0 R := by
    rw [T0plus_zero]; unfold roundT; simp only [g0]; rw [integral_const_mul]; ring
  have hdiff : T0plus ubar a d - T0plus ubar a 0 = 1 / 2 * ∫ R in Ioi a, (gd R - g0 R) := by
    rw [hT0, integral_sub hgd hg0]; unfold T0plus Tcof; ring
  -- the pointwise bounds
  have hpt : ∀ R ∈ Ioi a, 0 ≤ gd R - g0 R ∧ gd R - g0 R ≤ mj R := by
    intro R hR
    have hRa : a ≤ R := hR.le
    have hR0 : 0 < R := lt_trans ha hR
    have hD := h.Dpos hRa
    have hD1 := D_le_one (d := d) ha hRa
    have hDh : 1 / 2 ≤ D a d R := le_trans hs (sqrt_Δc_le_D ha hRa)
    obtain ⟨hδi0, hδi1⟩ := h.delay_bound hRa
    have hδi2 : 1 / D a d R - 1 ≤ 2 * d ^ 2 / R ^ 2 := by
      calc 1 / D a d R - 1 ≤ d ^ 2 / Real.sqrt (Δc a d) * (1 / R ^ 2) := hδi1
        _ ≤ (2 * d ^ 2) * (1 / R ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg d]
        _ = 2 * d ^ 2 / R ^ 2 := by ring
    have hδi3 : 1 / D a d R - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hD]; linarith
    obtain ⟨hδt0, hδt1⟩ := travel_sub_le h hda hRa
    have hlk := h.lker_le_Lker hRa
    have hlk0 := h.lker_nonneg hRa
    have hδK : Kker a d R - k a R = 3 * a * d ^ 2 * D a d R * lker a d R / R ^ 4 := by
      unfold Kker; ring
    have hδK0 : 0 ≤ Kker a d R - k a R := by rw [hδK]; positivity
    have hδK1 : Kker a d R - k a R ≤ 24 * d ^ 2 / R ^ 4 := by
      rw [hδK, div_le_div_iff_of_pos_right (by positivity)]
      have : D a d R * lker a d R ≤ 1 * (8 / a) :=
        mul_le_mul hD1 (le_trans hlk hLle) hlk0 zero_le_one
      calc 3 * a * d ^ 2 * D a d R * lker a d R = 3 * a * d ^ 2 * (D a d R * lker a d R) := by ring
        _ ≤ 3 * a * d ^ 2 * (1 * (8 / a)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 24 * d ^ 2 := by field_simp; ring
    set t := travel a d R
    set iD := 1 / D a d R
    have hk : k a R = a / R ^ 3 := rfl
    have e : gd R - g0 R = 2 * k a R * ((t - (R - a)) + (R - a + ubar) * (iD - 1) +
        (t - (R - a)) * (iD - 1)) + (Kker a d R - k a R) * (t + ubar) * iD := by
      simp only [gd, g0, iD]; ring
    clear_value t iD
    have hX0 : 0 ≤ R - a + ubar := by linarith
    have hP1 : 0 ≤ (t - (R - a)) + (R - a + ubar) * (iD - 1) + (t - (R - a)) * (iD - 1) := by
      positivity
    have hP1' : (t - (R - a)) + (R - a + ubar) * (iD - 1) + (t - (R - a)) * (iD - 1) ≤
        4 * d ^ 2 / a + 2 * d ^ 2 * (R + ubar) / R ^ 2 := by
      have h1 : (R - a + ubar) * (iD - 1) ≤ (R + ubar) * (2 * d ^ 2 / R ^ 2) :=
        mul_le_mul (by linarith) hδi2 hδi0 (by linarith)
      have h2 : (t - (R - a)) * (iD - 1) ≤ (t - (R - a)) * 1 :=
        mul_le_mul_of_nonneg_left hδi3 hδt0
      have e2 : (R + ubar) * (2 * d ^ 2 / R ^ 2) = 2 * d ^ 2 * (R + ubar) / R ^ 2 := by ring
      have := add_le_add (add_le_add hδt1 h1) (le_trans h2 ((mul_one _).trans_le hδt1))
      calc _ ≤ _ := this
        _ = _ := by rw [e2]; ring
    have hiD : iD ≤ 2 := by linarith
    have hiD0 : 0 ≤ iD := by linarith
    have htu : t + ubar ≤ R + ubar + 2 * a := by
      have : 2 * d ^ 2 / a ≤ 2 * a := by
        rw [div_le_iff₀ ha]; nlinarith
      linarith
    have htu0 : 0 ≤ t + ubar := by linarith
    constructor
    · rw [e]
      exact add_nonneg (mul_nonneg (by rw [hk]; positivity) hP1)
        (mul_nonneg (mul_nonneg hδK0 htu0) hiD0)
    · rw [e]
      have b1 : 2 * k a R * ((t - (R - a)) + (R - a + ubar) * (iD - 1) +
          (t - (R - a)) * (iD - 1)) ≤ 12 * d ^ 2 / R ^ 3 + 4 * d ^ 2 * ubar / R ^ 4 := by
        have hk0 : 0 ≤ 2 * k a R := by rw [hk]; positivity
        calc _ ≤ 2 * k a R * (4 * d ^ 2 / a + 2 * d ^ 2 * (R + ubar) / R ^ 2) :=
              mul_le_mul_of_nonneg_left hP1' hk0
          _ ≤ 12 * d ^ 2 / R ^ 3 + 4 * d ^ 2 * ubar / R ^ 4 := by
              rw [← sub_nonneg]
              have : 12 * d ^ 2 / R ^ 3 + 4 * d ^ 2 * ubar / R ^ 4 -
                  2 * k a R * (4 * d ^ 2 / a + 2 * d ^ 2 * (R + ubar) / R ^ 2) =
                  4 * d ^ 2 * (R + ubar) * (R - a) / R ^ 5 := by
                rw [hk]; field_simp; ring
              rw [this]; have : 0 ≤ R - a := by linarith
              positivity
      have b2 : (Kker a d R - k a R) * (t + ubar) * iD ≤
          144 * d ^ 2 / R ^ 3 + 48 * d ^ 2 * ubar / R ^ 4 := by
        calc (Kker a d R - k a R) * (t + ubar) * iD ≤
              (24 * d ^ 2 / R ^ 4) * (R + ubar + 2 * a) * 2 :=
              mul_le_mul (mul_le_mul hδK1 htu htu0 (by positivity)) hiD hiD0 (by positivity)
          _ ≤ 144 * d ^ 2 / R ^ 3 + 48 * d ^ 2 * ubar / R ^ 4 := by
              rw [← sub_nonneg]
              have : 144 * d ^ 2 / R ^ 3 + 48 * d ^ 2 * ubar / R ^ 4 -
                  (24 * d ^ 2 / R ^ 4) * (R + ubar + 2 * a) * 2 = 96 * d ^ 2 * (R - a) / R ^ 4 := by
                field_simp; ring
              rw [this]; have : 0 ≤ R - a := by linarith
              positivity
      have e3 : mj R = 156 * d ^ 2 / R ^ 3 + 52 * d ^ 2 * ubar / R ^ 4 := by
        simp only [mj]; ring
      rw [e3]
      calc _ ≤ (12 * d ^ 2 / R ^ 3 + 4 * d ^ 2 * ubar / R ^ 4) +
            (144 * d ^ 2 / R ^ 3 + 48 * d ^ 2 * ubar / R ^ 4) := add_le_add b1 b2
        _ = _ := by ring
  have hint : ∫ R in Ioi a, (gd R - g0 R) ≤ ∫ R in Ioi a, mj R :=
    setIntegral_mono_on (hgd.sub hg0) hmj measurableSet_Ioi (fun R hR => (hpt R hR).2)
  have hmjv : ∫ R in Ioi a, mj R = d ^ 2 * (78 / a ^ 2 + 52 * ubar / (3 * a ^ 3)) := by
    simp only [mj]
    rw [integral_add (i1.1.const_mul _) (i2.1.const_mul _), integral_const_mul,
      integral_const_mul, i1.2, i2.2]
    push_cast; field_simp; ring
  have hnn : 0 ≤ ∫ R in Ioi a, (gd R - g0 R) :=
    setIntegral_nonneg measurableSet_Ioi (fun R hR => (hpt R hR).1)
  rw [hdiff]
  refine ⟨by positivity, ?_⟩
  rw [hmjv] at hint
  have : d ^ 2 * (78 / a ^ 2 + 52 * ubar / (3 * a ^ 3)) ≤
      2 * (d ^ 2 * (39 / a ^ 2 + 9 * ubar / a ^ 3)) := by
    rw [← sub_nonneg]
    have : 2 * (d ^ 2 * (39 / a ^ 2 + 9 * ubar / a ^ 3)) -
        d ^ 2 * (78 / a ^ 2 + 52 * ubar / (3 * a ^ 3)) = d ^ 2 * (2 * ubar / (3 * a ^ 3)) := by
      field_simp; ring
    rw [this]; positivity
  linarith

/-- **`𝒯₀⁺` is even in the impact**: `ε ↦ 𝒯₀⁺(a, |εḋ|)` has derivative `0` at `0`. -/
theorem hasDerivAt_T0plus_seed (ha : 0 < a) {ubar : ℝ} (hu : 0 ≤ ubar) (ddot : ℝ) :
    HasDerivAt (fun ε => T0plus ubar a |ε * ddot|) 0 0 := by
  have hg : HasDerivAt (fun ε => T0plus ubar a |ε * ddot| - T0plus ubar a 0) 0 0 := by
    refine hasDerivAt_zero_of_sq_bound (C := ddot ^ 2 * (39 / a ^ 2 + 9 * ubar / a ^ 3))
      (by simp) ?_
    filter_upwards [eventually_small ha |ddot|] with ε hε
    have hd' : |ε * ddot| ≤ a := by rw [abs_mul]; linarith
    have hS : Subcrit a |ε * ddot| := ⟨ha, abs_nonneg _, lt_of_le_of_lt hd' (lt_dc ha)⟩
    obtain ⟨h1, h2⟩ := T0plus_sub_le hS hd' hu
    rw [abs_of_nonneg h1]
    have hd2 : |ε * ddot| ^ 2 = ε ^ 2 * ddot ^ 2 := by rw [sq_abs]; ring
    calc _ ≤ |ε * ddot| ^ 2 * (39 / a ^ 2 + 9 * ubar / a ^ 3) := h2
      _ = ddot ^ 2 * (39 / a ^ 2 + 9 * ubar / a ^ 3) * ε ^ 2 := by rw [hd2]; ring
  simpa using hg.add_const (T0plus ubar a 0)

/-- The round-seed source at impact `d`: `𝒮₀(a, d) = (1 + ζ(a) - 𝒯₀⁺(a, d))/L(a, d)` with the
round fitting constant `ζ(a) = (ū - a)/(2a)`. At `d = 0` it is `roundS a ū = 0`. -/
def S0 (ubar a d : ℝ) : ℝ := (1 + (ubar - a) / (2 * a) - T0plus ubar a d) / Lker a d

lemma S0_eq (ha : 0 < a) (ubar d : ℝ) :
    S0 ubar a d = -(T0plus ubar a d - T0plus ubar a 0) / Lker a d := by
  unfold S0; rw [T0plus_zero, roundT_eq ha]; ring

theorem S0_zero (ha : 0 < a) (ubar : ℝ) : S0 ubar a 0 = 0 := by rw [S0_eq ha]; simp

/-- **`∂_b 𝒮₀(ū, 0) = 0` jointly with `∂_a 𝒮₀ = 0`**: `ε ↦ 𝒮₀(ū + εȧ, |εḋ|)` has derivative `0`
at `0`, since `|𝒮₀(a, d)| ≤ 2a(𝒯₀⁺(a, d) - 𝒯₀⁺(a, 0)) = O(d²)` uniformly for `a` near `ū`. -/
theorem hasDerivAt_S0_seed {ubar : ℝ} (hu : 0 < ubar) (adot ddot : ℝ) :
    HasDerivAt (fun ε => S0 ubar (ubar + ε * adot) |ε * ddot|) 0 0 := by
  refine hasDerivAt_zero_of_sq_bound (C := 228 * ddot ^ 2 / ubar) (by simp [S0_zero hu]) ?_
  filter_upwards [eventually_small hu (|adot| + |ddot|)] with ε hε
  have hεa : |ε * adot| ≤ |ε| * (|adot| + |ddot|) := by
    rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg ddot]
  have hεd : |ε * ddot| ≤ |ε| * (|adot| + |ddot|) := by
    rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg adot]
  set a' := ubar + ε * adot with ha'def
  have ha1 : ubar / 2 < a' := by linarith [neg_abs_le (ε * adot)]
  have ha' : 0 < a' := by linarith
  have hd' : |ε * ddot| ≤ a' := by linarith
  have hS : Subcrit a' |ε * ddot| := ⟨ha', abs_nonneg _, lt_of_le_of_lt hd' (lt_dc ha')⟩
  obtain ⟨h1, h2⟩ := T0plus_sub_le hS hd' hu.le
  have hLg := hS.Lker_ge
  have hLp := hS.Lker_pos
  rw [S0_eq ha', abs_div, abs_neg, abs_of_nonneg h1, abs_of_pos hLp, div_le_iff₀ hLp]
  have hd2 : |ε * ddot| ^ 2 = ε ^ 2 * ddot ^ 2 := by rw [sq_abs]; ring
  rw [hd2] at h2
  have key : 39 / a' ^ 2 + 9 * ubar / a' ^ 3 ≤ 114 / (ubar * a') := by
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hf : 0 < (2 * a' - ubar) * (57 * a' + 9 * ubar) * a' ^ 3 := by
      have : 0 < 2 * a' - ubar := by linarith
      positivity
    nlinarith [hf]
  have hε0 : 0 ≤ ε ^ 2 * ddot ^ 2 := by positivity
  calc T0plus ubar a' |ε * ddot| - T0plus ubar a' 0
      ≤ ε ^ 2 * ddot ^ 2 * (114 / (ubar * a')) :=
        le_trans h2 (mul_le_mul_of_nonneg_left key hε0)
    _ = 228 * ddot ^ 2 / ubar * ε ^ 2 * (1 / (2 * a')) := by field_simp; ring
    _ ≤ 228 * ddot ^ 2 / ubar * ε ^ 2 * Lker a' |ε * ddot| :=
        mul_le_mul_of_nonneg_left hLg (by positivity)

/-- **Full linearization of `lem:degree`.** Along the line `(ū + εȧ, εḃ)` with `|ḃ| = ḋ`, the
scale component `⟨c⟩ - ū` of `Id - 𝓕₀` has derivative `ȧ`, while the trace moment `𝒯₀⁺`, the
kernel `L` and the source `𝒮₀` all have derivative `0` (every kernel is even in `b`). Since
`∂₊⁻¹` is linear and bounded, the component `b - ∂₊⁻¹𝒮₀` has derivative `ḃ`, so
`D(Id - 𝓕₀)(ū, 0)(ȧ, ḃ) = (ȧ, ḃ)`. -/
theorem degree_one_full {ubar : ℝ} (hu : 0 < ubar) (adot ddot : ℝ) :
    HasDerivAt (fun ε => intercept (ubar + ε * adot) |ε * ddot| - ubar) adot 0 ∧
      HasDerivAt (fun ε => T0plus ubar ubar |ε * ddot|) 0 0 ∧
      HasDerivAt (fun ε => Lker ubar |ε * ddot|) 0 0 ∧
      HasDerivAt (fun ε => S0 ubar (ubar + ε * adot) |ε * ddot|) 0 0 :=
  ⟨(degree_one hu adot ddot).1, hasDerivAt_T0plus_seed hu hu.le ddot,
    hasDerivAt_Lker_seed hu ddot, hasDerivAt_S0_seed hu adot ddot⟩

/-- **Witness for `CritFit`**: on a one-point sky, the zero-impact cone `a = ū` with coframe
`E = s Id` (`C_E = 0`) has `𝒯⁺ = 1/2`, hence `ζ = -1/2 ≠ 0`; the pointwise `eq:crit2` bound is
`kernel_moment_of_crit2` with `C₂ = 6000`, `C₁ = 700`. -/
theorem exists_critFit {ubar : ℝ} (hu : 0 < ubar) :
    ∃ X : CritFit Unit (Measure.dirac ()), X.a = ubar ∧ X.ζ = -(1 / 2) ∧ X.C₂ = 6000 ∧
      X.C₁ = 700 := by
  have h0 : Subcrit ubar 0 := ⟨hu, le_rfl, dc_pos hu⟩
  have hT : Tcof ubar 0 (fun _ => 0) (fun _ => 0) = 1 / 2 := by
    have := T0plus_zero ubar 0
    unfold T0plus at this; rw [this, roundT_eq hu]; field_simp; ring
  have hLp := h0.Lker_pos
  refine ⟨{
      a := ubar, ubar := ubar, C₁ := 700, C₂ := 6000, CE := 0, d := (fun _ => 0),
      ζ := -(1 / 2), Tplus := (fun _ => (Tcof ubar 0 (fun _ => 0) (fun _ => 0) : ℂ)),
      sub := fun _ => h0, hu := hu, hC₁ := by norm_num, hC₂ := by norm_num, hCE := le_rfl,
      meas_c := Measurable.of_discrete, int_c := Integrable.of_finite,
      int_invL := Integrable.of_finite, int_T := Integrable.of_finite,
      fit := by rw [integral_dirac, intercept_zero],
      homotopy := by
        rw [integral_dirac, integral_dirac, hT]
        have : (Lker ubar 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hLp.ne'
        push_cast; field_simp; ring,
      crit2 := fun _ => (kernel_moment_of_crit2 h0 (CE := 0)
        aestronglyMeasurable_const aestronglyMeasurable_const
        (fun _ _ => by simp) (fun _ _ => by simp)).2 }, rfl, rfl, rfl, rfl⟩

/-! ## `BochnerFit.FitData` discharged -/

/-- At zero impact the normalized trace moment is `∫ K s dR/(DL) = a`. -/
theorem momentK_zero (ha : 0 < a) : momentK a 0 = a := by
  have hD : ∀ R, D a 0 R = 1 := fun R => by unfold D Q; simp
  have htr : ∀ R, travel a 0 R = R - a := fun R => by unfold travel; simp [hD]
  have hK : ∀ R, Kker a 0 R = k a R := fun R => by unfold Kker; simp
  have hL := BochnerFit.Lker_zero ha
  have h0 := integral_Ioi_inv_pow 0 ha
  have h1 := integral_Ioi_inv_pow 1 ha
  have hpt : ∀ R ∈ Ioi a, Kker a 0 R * travel a 0 R / (D a 0 R * Lker a 0) =
      2 * a ^ 2 * (1 / R ^ (0 + 2)) - 2 * a ^ 3 * (1 / R ^ (1 + 2)) := by
    intro R hR
    have hR0 : 0 < R := lt_trans ha hR
    rw [hK, htr, hD, hL]; unfold k; field_simp; ring
  unfold momentK
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_sub (h0.1.const_mul _) (h1.1.const_mul _), integral_const_mul,
    integral_const_mul, h0.2, h1.2]
  push_cast; field_simp; ring

open NullPenrose.SphereCalculus in
/-- **`FitData` from a sphere field.** For a `C²` tangent field `b` on `S²` with source-derivative
bound `M_E`, the impact `d = |b|` on the sky, and the fixed-point data (`eq:fit`, `eq:homotopy`,
the moment bound and the trace relation at maxima of `|b|`), a `BochnerFit.FitData` record exists:
its maximum point, `d_max`, and the `BochnerMax` record come from
`SphereMaximum.exists_bochnerMax_of_sphere_vectorField`, and `sub`, `hmax`, `sub_max` follow. -/
theorem exists_fitData_of_sphereField {b : V3 → V3} (hb : ContDiff ℝ 2 b)
    (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) {ME : ℝ}
    (hME : ∀ x ∈ S2, ∀ u v : V3, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → x ⬝ᵥ u = 0 → x ⬝ᵥ v = 0 →
      ∀ F' C' : ℝ, HasDerivAt (fun t => divA b (gc x u t)) F' 0 →
        HasDerivAt (fun t => curlA b (gc x v t)) C' 0 → |F'| + |C'| ≤ ME)
    {a ubar κ mkm err : ℝ} {ζ : ℂ} {Tplus : ℝ × ℝ → ℂ}
    (ha : 0 < a) (hsub : ∀ x ∈ S2, Real.sqrt (b x ⬝ᵥ b x) < dc a) (hu : 0 < ubar)
    (hκ : 0 ≤ κ)
    (meas_c : Measurable fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2)))
    (int_c : Integrable (fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_invL : Integrable (fun ω : ℝ × ℝ => 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_T : Integrable
      (fun ω : ℝ × ℝ => (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)) skyProb)
    (fit : ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb = ubar)
    (homotopy : ((∫ ω : ℝ × ℝ, 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb : ℝ) : ℂ) * ζ =
      ∫ ω : ℝ × ℝ, (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ) ∂skyProb)
    (kernel_moment : ∀ ω : ℝ × ℝ,
      ‖(Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)‖ ≤
        1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) + κ)
    (htrace : ∀ n₀ ∈ S2, (∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) →
      divA b n₀ = 2 * (1 + ζ.re) / Lker a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) -
        (momentK a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) + mkm) + err)
    (hmk : 0 ≤ mkm) (herr : |err| ≤ ME) :
    ∃ X : BochnerFit.FitData (ℝ × ℝ) skyProb, X.a = a ∧ X.ubar = ubar ∧ X.ζ = ζ ∧
      X.Tplus = Tplus ∧ ∀ ω : ℝ × ℝ, X.d ω = Real.sqrt (sqS b ω.1 ω.2) := by
  obtain ⟨n₀, hn₀, hmax, e₁, e₂, -, -, hB⟩ := exists_bochnerMax_of_sphere_vectorField hb htan hME
  have hdle : ∀ ω : ℝ × ℝ, Real.sqrt (sqS b ω.1 ω.2) ≤ Real.sqrt (b n₀ ⬝ᵥ b n₀) := fun ω =>
    Real.sqrt_le_sqrt (hmax _ (nVec_dot_self _ _))
  exact ⟨{
      a := a, ubar := ubar, ME := ME, κ := κ, d := fun ω => Real.sqrt (sqS b ω.1 ω.2),
      ζ := ζ, Tplus := Tplus, dmax := Real.sqrt (b n₀ ⬝ᵥ b n₀), F := divA b n₀,
      C := curlA b n₀, nF := ddivA b n₀ e₁, mC := dcurlA b n₀ e₂, Fθ := 0, Cθ := 0,
      mkm := mkm, err := err,
      sub := fun ω => ⟨ha, Real.sqrt_nonneg _, lt_of_le_of_lt (hdle ω) (hsub n₀ hn₀)⟩,
      hu := hu, hκ := hκ, meas_c := meas_c, int_c := int_c, int_invL := int_invL,
      int_T := int_T, fit := fit, homotopy := homotopy, kernel_moment := kernel_moment,
      hmax := hdle, sub_max := ⟨ha, Real.sqrt_nonneg _, hsub n₀ hn₀⟩, bochner := hB,
      trace := htrace n₀ hn₀ hmax, hmk := hmk, herr := herr }, rfl, rfl, rfl, rfl,
    fun _ => rfl⟩

open NullPenrose.SphereCalculus in
lemma divA_zero (x : V3) : divA (fun _ : V3 => (0 : V3)) x = 0 := by
  simp [divA]

open NullPenrose.SphereCalculus in
lemma curlA_zero (x : V3) : curlA (fun _ : V3 => (0 : V3)) x = 0 := by
  simp [curlA, curlVec]

open NullPenrose.SphereCalculus in
/-- **The concrete round `FitData`**: the zero field `b ≡ 0` with `a = ū`, `ζ = 0`, `𝒯⁺ ≡ 1`,
`κ = 0` and `M_E = 3ū` (the trace relation `0 = 2/L - momentK - 3ū` holds exactly). -/
theorem exists_roundFitData {ubar : ℝ} (hu : 0 < ubar) :
    ∃ X : BochnerFit.FitData (ℝ × ℝ) skyProb, X.a = ubar ∧ X.ubar = ubar ∧ X.ζ = 0 ∧
      X.Tplus = (fun _ => 1) ∧ ∀ ω : ℝ × ℝ, X.d ω = 0 := by
  have hL := BochnerFit.Lker_zero hu
  have hd0 : ∀ ω : ℝ × ℝ, Real.sqrt (sqS (fun _ : V3 => (0 : V3)) ω.1 ω.2) = 0 := fun ω => by
    rw [(CoframeTransport.zero_field_sky ω.1 ω.2).1, Real.sqrt_zero]
  have hderiv : ∀ (f : (V3 → V3) → V3 → ℝ), (∀ z, f (fun _ => 0) z = 0) → ∀ x u F', HasDerivAt
      (fun t => f (fun _ => 0) (gc x u t)) F' 0 → F' = 0 := fun f hf x u F' h => by
    have hc : (fun t => f (fun _ => 0) (gc x u t)) = fun _ => 0 := funext fun t => hf _
    rw [hc] at h
    exact h.unique (hasDerivAt_const _ _)
  obtain ⟨X, hXa, hXu, hXz, hXT, hXd⟩ := exists_fitData_of_sphereField (b := fun _ : V3 => (0 : V3))
    contDiff_const (fun x _ => by simp) (ME := 3 * ubar)
    (fun x _ u v _ _ _ _ F' C' hF hC => by
      have h1 := hderiv (fun b y => divA b y) (fun y => divA_zero y) x u F' hF
      have h2 := hderiv (fun b y => curlA b y) (fun y => curlA_zero y) x v C' hC
      rw [h1, h2]; simp; linarith)
    (a := ubar) (ubar := ubar) (κ := 0) (mkm := 0) (err := -(3 * ubar)) (ζ := 0)
    (Tplus := fun _ => 1) hu (fun x _ => by simpa using dc_pos hu) hu le_rfl
    (by simp_rw [hd0, intercept_zero]; exact measurable_const)
    (by simp_rw [hd0, intercept_zero]; exact integrable_const _)
    (by simp_rw [hd0]; exact integrable_const _)
    (by simp_rw [hd0]; simp)
    (by simp_rw [hd0, intercept_zero]; simp)
    (by simp)
    (fun ω => by simp_rw [hd0]; simp [hL]; positivity)
    (fun n₀ _ _ => by
      show divA (fun _ : V3 => (0 : V3)) n₀ = 2 * (1 + (0 : ℂ).re) /
          Lker ubar (Real.sqrt ((0 : V3) ⬝ᵥ (0 : V3))) -
          (momentK ubar (Real.sqrt ((0 : V3) ⬝ᵥ (0 : V3))) + 0) + -(3 * ubar)
      rw [dotProduct_zero, Real.sqrt_zero, divA_zero, momentK_zero hu, hL, Complex.zero_re]
      field_simp; ring)
    le_rfl (by rw [abs_neg, abs_of_pos (by linarith)])
  exact ⟨X, hXa, hXu, hXz, hXT, fun ω => by rw [hXd, hd0]⟩

/-! ## Equality rigidity of `thm:abstract` (zero impact, shear-free inner region) -/

section Rigidity

open PerRayDerivations NullPenrose.Matrix2x2 NullPenrose.Squares NullPenrose.CoframeTransport
  NullPenrose.SphereCalculus

/-- The non-matter Picone bulk dominates `(3/4)|Y₀|²(f'/f)²/f`. -/
lemma bulk_ge_Y {a : ℝ} {R r r₁ : ℝ → ℝ} {Y Y' : ℝ → ℂ} {s : ℝ}
    (hf : 0 < Picone.F a R s) :
    Complex.normSq (Y s) / Picone.F a R s * (3 / 4 * (Picone.F1 a 0 R s / Picone.F a R s) ^ 2) ≤
      Picone.bulk a 0 R r r₁ (fun _ => 0) (fun _ => 0) Y Y' s := by
  unfold Picone.bulk
  simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_div, add_zero]
  exact le_add_of_nonneg_left (mul_nonneg (div_nonneg (sq_nonneg _) hf.le)
    (Complex.normSq_nonneg _))

/-- `bulk(s) = 0` forces `v̂(s) = 0`, since `f' = k g > 0` at zero impact. -/
lemma vh_eq_zero_of_bulkNM (X : IsoRay) {a : ℝ} (ha : 0 < a) (ζ : ℝ) {s : ℝ} (hs : 0 < s)
    (h : X.bulkNM a ζ s = 0) : X.vh a ζ s = 0 := by
  have hf := F_R0_pos ha hs
  have hge := bulk_ge_Y (r := X.r) (r₁ := X.r₁) (Y := X.Yc a ζ) (Y' := X.Yc' a ζ) hf
  have hb : Picone.bulk a 0 (R0 a) X.r X.r₁ (fun _ => 0) (fun _ => 0) (X.Yc a ζ) (X.Yc' a ζ) s =
      X.bulkNM a ζ s := rfl
  rw [hb, h, IsoRay.Yc, Complex.normSq_ofReal, F1_R0, F_R0 ha hs.le] at hge
  by_contra hne
  have h1 : 0 < X.vh a ζ s * X.vh a ζ s := mul_self_pos.2 hne
  have h2 : 0 < X.vh a ζ s * X.vh a ζ s / (s / (s + a)) *
      (3 / 4 * (a / (s + a) ^ 2 / (s / (s + a))) ^ 2) :=
    mul_pos (div_pos h1 (by positivity)) (by positivity)
  linarith

/-- On a straight ray `r = s + u`: `𝒯 = ∫ a r/(s+a)³ = 1 + (u - a)/(2a)`. -/
lemma Tmom_straight (X : IsoRay) {a : ℝ} (ha : 0 < a) (hr : ∀ s, 0 ≤ s → X.r s = s + X.u) :
    X.Tmom a = 1 + (X.u - a) / (2 * a) := by
  have h0 := FiniteInequality.integral_Ioi_shift_inv_pow 0 (T := 0) (u := a) (by linarith)
  have h1 := FiniteInequality.integral_Ioi_shift_inv_pow 1 (T := 0) (u := a) (by linarith)
  have hpt : ∀ s ∈ Ioi (0:ℝ), X.kr a s =
      a * (1 / (s + a) ^ (0 + 2)) + a * (X.u - a) * (1 / (s + a) ^ (1 + 2)) := by
    intro s hs
    have hs0 : 0 < s := hs
    have : 0 < s + a := by linarith
    unfold IsoRay.kr; rw [hr s hs0.le]; field_simp; ring
  unfold IsoRay.Tmom
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_add (h0.1.const_mul _) (h1.1.const_mul _), integral_const_mul,
    integral_const_mul, h0.2, h1.2]
  push_cast; field_simp; ring

/-- **Per-ray rigidity.** If the Picone bulk and the matter square of a zero-impact shear-free ray
vanish, then `v̂ = 0`, hence `∫ f j r² = 0`, so `j ≡ 0` on `(0, ∞)`, and the ray is straight,
`r = s + u`. -/
theorem ray_rigid (X : IsoRay) {a : ℝ} (ha : 0 < a) (ζ : ℝ)
    (hP : ∫ s in Ioi (0:ℝ), X.bulkNM a ζ s = 0) (hM : (X.dir a ha ζ).MatSq = 0) :
    (∀ s, 0 < s → X.j s = 0) ∧ ∀ s, 0 ≤ s → X.r s = s + X.u := by
  obtain ⟨hint, -⟩ := X.picone_improper ha ζ
  have hJ := X.integrableOn_J ha ζ
  have hNM : IntegrableOn (X.bulkNM a ζ) (Ioi 0) :=
    (hint.sub hJ).congr_fun (fun s hs => by
      simp only [Pi.sub_apply]; rw [X.bulkJ_eq ha ζ hs]; ring) measurableSet_Ioi
  have hNM0 : 0 ≤ᵐ[volume.restrict (Ioi 0)] X.bulkNM a ζ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => Picone.bulk_nonneg (F_R0_pos ha hs) le_rfl
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hNM0 hNM).1 hP
  have hvh : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), X.vh a ζ s = 0 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with s hs hmem
    exact vh_eq_zero_of_bulkNM X ha ζ hmem hs
  have hPJ : (X.dir a ha ζ).PicJ = 0 := by
    rw [IsoRay.dir_PicJ]
    rw [integral_congr_ae (hvh.mono fun s (hs : X.vh a ζ s = 0) => show
      X.j s * X.vh a ζ s ^ 2 / (s / (s + a)) = (fun _ => (0:ℝ)) s by rw [hs]; simp)]
    simp
  have hJX : (X.dir a ha ζ).jcross = 0 := by
    rw [IsoRay.dir_jcross]
    rw [integral_congr_ae (hvh.mono fun s (hs : X.vh a ζ s = 0) => show
      X.j s * X.vh a ζ s * X.r s = (fun _ => (0:ℝ)) s by rw [hs]; simp)]
    simp
  have hm := (X.dir a ha ζ).matter
  rw [hPJ, hJX, hM, IsoRay.dir_frj] at hm
  have hfrj : ∫ s in Ioi (0:ℝ), s / (s + a) * X.j s * X.r s ^ 2 = 0 := by linarith
  have hfrj0 : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun s => s / (s + a) * X.j s * X.r s ^ 2 :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) => by
      have := X.hj0 s; positivity
  have hae2 := (setIntegral_eq_zero_iff_of_nonneg_ae hfrj0 (X.integrableOn_frj ha)).1 hfrj
  have hj : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), X.j s = 0 := by
    filter_upwards [hae2, ae_restrict_mem measurableSet_Ioi] with s hs (hmem : 0 < s)
    have hr := X.hpos s hmem.le
    have hF : 0 < s / (s + a) := by positivity
    simp only [Pi.zero_apply] at hs
    rcases mul_eq_zero.1 hs with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' hF.ne'
      · exact h'
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr.ne'
  have hT := X.hT
  have hjIoc : ∀ s ∈ Ioc 0 X.T, X.j s = 0 := by
    have h1 : X.j =ᵐ[volume.restrict (Ioc 0 X.T)] fun _ => (0:ℝ) :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hj
    refine Measure.eqOn_of_ae_eq h1 (X.hjc.mono Ioc_subset_Icc_self) continuousOn_const ?_
    rw [interior_Ioc, closure_Ioo hT.ne]
    exact Ioc_subset_Icc_self
  have hjpos : ∀ s, 0 < s → X.j s = 0 := fun s hs => by
    rcases le_or_gt s X.T with h | h
    · exact hjIoc s ⟨hs, h⟩
    · exact X.hjtail s h
  have hr₁ : ∀ s ∈ Icc 0 X.T, X.r₁ s = 1 := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]; exact X.r₁_tail le_rfl
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (f := X.r₁) (f' := fun _ => (0:ℝ)) h
        (X.hr₁c.mono fun t (ht : t ∈ Icc s X.T) => le_trans hs.1 ht.1)
        (fun t ht => by
          have h0t : 0 < t := lt_of_le_of_lt hs.1 ht.1
          have := X.hfocus t ⟨h0t, ht.2⟩
          rwa [hjpos t h0t, zero_mul, neg_zero] at this)
      rw [X.r₁_tail le_rfl] at hc'
      have hne : X.T - s ≠ 0 := by linarith
      rw [eq_div_iff hne, zero_mul] at hc'
      linarith
  have hr : ∀ s, 0 ≤ s → X.r s = s + X.u := by
    intro s hs
    rcases le_or_gt X.T s with h | h
    · exact X.htail s h
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (f := fun t => X.r t - t)
        (f' := fun t => X.r₁ t - 1) h
        ((X.continuousOn_r.mono fun t (ht : t ∈ Icc s X.T) => le_trans hs ht.1).sub
          continuousOn_id)
        (fun t ht => (X.hr t (by linarith [ht.1])).sub (hasDerivAt_id' t))
      have hc0 : X.r₁ c - 1 = 0 := by rw [hr₁ c ⟨by linarith [hc.1], hc.2.le⟩]; ring
      rw [hc0] at hc'
      have hne : X.T - s ≠ 0 := by linarith
      rw [eq_div_iff hne, zero_mul, X.htail X.T le_rfl] at hc'
      linarith
  exact ⟨hjpos, hr⟩

lemma isoCone_MatSq_nonneg (C : IsoCone) (ω : Sky) : 0 ≤ (C.rayD ω).MatSq :=
  setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) => by
    have hF : 0 < (C.rayD ω).F s := (C.rayD ω).hF s hs
    exact mul_nonneg (div_nonneg ((C.ray ω).hj0 s) hF.le) (Complex.normSq_nonneg _)

lemma isoCone_integrand_eq (C : IsoCone) (ω : Sky) :
    C.toFittedCone.toRayData.integrand ω =
      C.ri ω ^ 2 * C.p0 ω + C.Cm ω + (C.PicBulk ω + (C.rayD ω).MatSq) := by
  have hQzMu : (C.rayD ω).QzMu = 0 := ((C.ray ω).dir_zero C.ha C.ζ).2.2.2
  have hminus : minus (C.M ω) = 0 := by
    rw [IsoCone.M, minus_smul]
    have : minus (1 : M2) = 0 := by apply Complex.ext <;> simp [minus]
    rw [this, mul_zero]
  show C.ri ω ^ 2 * C.p0 ω + C.Cm ω + ((C.rayD ω).QzMu + C.PicBulk ω + (C.rayD ω).MatSq) +
    Complex.normSq (minus (C.M ω)) / (C.rayD ω).Lc = _
  rw [hQzMu, hminus, map_zero, zero_div, add_zero, zero_add]

/-- **Equality rigidity of `thm:abstract`, with its converse**, for a zero-impact cone with
shear-free inner region and `p₀ ≥ 0`: `2𝓔_* = a∘` holds if and only if almost every ray is the
round ray `r = s + a` (so `u = a`), carries no matter (`j ≡ 0` on `(0, ∞)`), and has
`r_i² p₀ = 0` and `𝒞 = 0`. Then also `a = a∘` and `ζ = 0`. -/
theorem isoCone_rigidity_iff (C : IsoCone) (hp0 : ∀ ω, 0 ≤ C.p0 ω) :
    C.Estar2 = C.aC ↔ ∀ᵐ ω ∂skyProb, (C.ray ω).u = C.a ∧
      (∀ s, 0 ≤ s → (C.ray ω).r s = s + C.a) ∧ (∀ s, 0 < s → (C.ray ω).j s = 0) ∧
      C.ri ω ^ 2 * C.p0 ω = 0 ∧ C.Cm ω = 0 := by
  constructor
  · intro heq
    obtain ⟨haC, hζ⟩ := C.toFittedCone.rigidity hp0 C.Cm_nonneg C.PicBulk_nonneg
      (fun ω s _ => (C.ray ω).hj0 s) heq
    have haC' : C.a = C.aC := haC
    have hζc : (C.ζ : ℂ) = 0 := hζ
    have hζ' : C.ζ = 0 := by exact_mod_cast hζc
    have hsq := C.thm_squares
    have e1 : (C.a - C.aC) ^ 2 / (2 * C.a) = 0 := by rw [haC']; simp
    have e2 : C.a / 2 * Complex.normSq (C.ζ : ℂ) = 0 := by rw [hζ']; simp
    have hI : ∫ ω, C.toFittedCone.toRayData.integrand ω ∂skyProb = 0 := by
      rw [heq, sub_self, e1, e2] at hsq; linarith
    have hnn : 0 ≤ C.toFittedCone.toRayData.integrand := fun ω => by
      rw [isoCone_integrand_eq]
      have := hp0 ω; have := C.Cm_nonneg ω; have := C.PicBulk_nonneg ω
      have := isoCone_MatSq_nonneg C ω
      positivity
    have hae := (integral_eq_zero_iff_of_nonneg hnn C.toFittedCone.int_integrand).1 hI
    filter_upwards [hae] with ω hω
    rw [Pi.zero_apply, isoCone_integrand_eq] at hω
    have h1 : 0 ≤ C.ri ω ^ 2 * C.p0 ω := mul_nonneg (sq_nonneg _) (hp0 ω)
    have h2 := C.Cm_nonneg ω
    have h3 := C.PicBulk_nonneg ω
    have h4 := isoCone_MatSq_nonneg C ω
    have hP : C.PicBulk ω = 0 := by linarith
    have hM : (C.rayD ω).MatSq = 0 := by linarith
    obtain ⟨hj, hr⟩ := ray_rigid (C.ray ω) C.ha C.ζ hP hM
    have hT := Tmom_straight (C.ray ω) C.ha hr
    have hfp := C.fit_plus ω
    rw [hT, hζ'] at hfp
    have hu : (C.ray ω).u = C.a := by
      have : ((C.ray ω).u - C.a) / (2 * C.a) = 0 := by linarith
      have h2a : 2 * C.a ≠ 0 := by have := C.ha; positivity
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · linarith
      · exact absurd h h2a
    refine ⟨hu, fun s hs => by rw [hr s hs, hu], hj, by linarith, by linarith⟩
  · intro hae
    have hE : C.Estar2 = C.a := by
      have hc : (fun ω => (C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω) =ᵐ[skyProb]
          fun _ => C.a := hae.mono fun ω h => by
        simp only; rw [h.1, h.2.2.2.1, h.2.2.2.2]; ring
      show ∫ ω, ((C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω) ∂skyProb = C.a
      rw [integral_congr_ae hc]; simp
    have hA : C.aC = C.a := by
      have hc : (fun ω => C.ri ω ^ 2) =ᵐ[skyProb] fun _ => C.a ^ 2 := hae.mono fun ω h => by
        show (C.ray ω).r 0 ^ 2 = C.a ^ 2
        rw [h.2.1 0 le_rfl, zero_add]
      show Real.sqrt (∫ ω, C.ri ω ^ 2 ∂skyProb) = C.a
      rw [integral_congr_ae hc]
      simp [Real.sqrt_sq C.ha.le]
    rw [hE, hA]

/-- **The equality case is attained and non-vacuous**: the round cone (every ray `r = s + 1`,
`j = 0`, `a = 1`) satisfies `2𝓔_* = a∘ = 1`, while the strict witness of
`PerRayDerivations.exists_isoCone_strict` has `2𝓔_* > a∘`. -/
theorem exists_isoCone_equality :
    ∃ C : IsoCone, C.Estar2 = C.aC ∧ C.aC = 1 := by
  let X : IsoRay := {
    T := 1, hT := one_pos, u := 1, r := fun s => s + 1, r₁ := fun _ => 1, j := fun _ => 0,
    hr := fun s _ => by simpa using (hasDerivAt_id' s).add_const (1:ℝ)
    hr₁c := continuousOn_const
    hfocus := fun s _ => by simpa using hasDerivAt_const s (1:ℝ)
    hjc := continuousOn_const
    hj0 := fun _ => le_rfl
    hjtail := fun _ _ => rfl
    htail := fun _ _ => rfl
    hpos := fun s hs => by linarith }
  have hT : X.Tmom 1 = 1 := by
    rw [Tmom_straight X one_pos (fun s _ => rfl)]; norm_num [X]
  let C : IsoCone := {
    a := 1, ha := one_pos, ζ := 0, ray := fun _ => X, p0 := fun _ => 0, w := fun _ _ => 0,
    e := fun _ _ => 0, Jm := fun _ _ => 0, he := fun _ _ => le_rfl
    hcone := fun _ _ => by simp
    int_C := fun _ => by simp
    fit_mean := by
      show ∫ _ω, intercept 1 0 ∂skyProb = ∫ _ω, (1:ℝ) ∂skyProb
      rw [intercept_zero]
    fit_plus := fun _ => by rw [hT]; ring
    int_u := integrable_const _
    int_ri := integrable_const _
    int_p0 := integrable_const _
    int_Cm := integrable_const _ }
  have hiff := (isoCone_rigidity_iff C fun _ => le_rfl).2 (Eventually.of_forall fun ω =>
    ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, by simp [C], by simp [C, IsoCone.Cm]⟩)
  refine ⟨C, hiff, ?_⟩
  show Real.sqrt (∫ _ω, ((0:ℝ) + 1) ^ 2 ∂skyProb) = 1
  simp

end Rigidity

end

end NullPenrose.DelayAndDegree
