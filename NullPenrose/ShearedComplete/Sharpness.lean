module

public import NullPenrose.SharpnessAndBochner

/-!
# Sharpness of `τ = 1/3` at every cosmological constant and monotonicity in `τ`

**Sharpness at fixed `ν ≥ 0` (`sec:finish`, last paragraph).** The forced-tail family
`SharpnessAndBochner.r6` (`ϕ = 1 + εx`, `r = s + ϕ²`, `Z = 3ϱ² d log ϕ/r²`, `w = Z - d log r`)
is rescaled by a length `δ > 0`: `r_δ(s) = δ r(s/δ) = s + δϕ²`, the one-forms `Z`, `w` and their
angular divergences are evaluated at `s/δ`, and the transverse expansion is integrated from
`p(0) = 0` with the cosmological term `-3ν`:
`r_δ² p_δ = δ (r²p)(s/δ) - ν(r_δ³ - r_δ(0)³)`. We verify focusing, momentum and the transverse
constraint with `Λ = -3ν` (`seven_focusing`, `seven_momentum`, `seven_cross`, `seven_p0`), and
the doubled terminal density
`R̃³(F_τ + ν) = δ · R̃³F_τ|_{flat}(T/δ) + ν δ³ ϕ⁶` (`dens7_eq`). Hence
`2𝓔_τ = δ · 2𝓔_τ^{flat}(T/δ) + ν δ³ ⟨ϕ⁶⟩` and `a∘ = δ a∘^{flat}` (`avg_dens7`, `aCirc7`).
The flat terms scale by `δ`, the cosmological ones by `δ³`, so a strict flat violation at
`τ < 1/3` survives for small `δ` (`tau_one_third_sharp_pos_nu`), while at `τ = 1/3` the bound
`2𝓔 > a∘ + ν a∘³` holds strictly by the flat strict bound and the power-mean inequality
`⟨ϕ⁶⟩ ≥ ⟨ϕ⁴⟩^{3/2}` (`aCirc_cube_le`).

**Monotonicity in `τ`.** For `F_τ = F₀ + τ|Z|²` the observed four-vector
`𝐏_τ = ½⟨(1, n) R³(F_τ + ν)⟩` moves by `½(τ₂ - τ₁)⟨(1, n) R³|Z|²⟩`, a future causal vector
(`dipole_shift_le`). Hence `𝓔_{τ₁} ≤ 𝓔_{τ₂}`, `𝓔_{τ₂} - |𝐃_{τ₂}| ≥ 𝓔_{τ₁} - |𝐃_{τ₁}|`, and the
Minkowski mass is non-decreasing (`energy_mono`, `energy_minus_dipole_mono`, `mass_mono`).
-/

@[expose] public section

namespace NullPenrose.ShearedComplete

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.FiniteInequality NullPenrose.SharpnessAndBochner

/-! ## 1. The rescaled family -/

section Rescaled

/-- `r_δ = s + δϕ²`. -/
def r7 (δ ε s x : ℝ) : ℝ := s + δ * (1 + ε * x) ^ 2

/-- The rescaled one-form components and angular quantities, evaluated at `s/δ`. -/
def Zx7 (δ ε s x : ℝ) : ℝ := Zx6 ε (s / δ) x
def wx7 (δ ε s x : ℝ) : ℝ := wx6 ε (s / δ) x
def divZ7 (δ ε s x : ℝ) : ℝ := divZ6 ε (s / δ) x
def lap7 (δ ε s x : ℝ) : ℝ := lap6 ε (s / δ) x
def divw7 (δ ε s x : ℝ) : ℝ := divw6 ε (s / δ) x
def Zsq7 (δ ε s x : ℝ) : ℝ := Zsq6 ε (s / δ) x
def wsq7 (δ ε s x : ℝ) : ℝ := wsq6 ε (s / δ) x

/-- The Gauss curvature of `q = r_δ²γ`: `K = (1 - Δ_γ log r_δ)/r_δ²`. -/
def K7 (δ ε s x : ℝ) : ℝ := (1 - lap7 δ ε s x) / r7 δ ε s x ^ 2

/-- The transverse expansion with `Λ = -3ν`, from `p(0) = 0`. -/
def p7 (ν δ ε s x : ℝ) : ℝ :=
  p6 ε (s / δ) x / δ - ν * (r7 δ ε s x ^ 3 - r7 δ ε 0 x ^ 3) / r7 δ ε s x ^ 2

/-- `F_τ = K_q + θp/2 + div_q Z + τ|Z|_q²`, `θ = 2/r_δ`. -/
def F7 (τ ν δ ε s x : ℝ) : ℝ :=
  K7 δ ε s x + (2 / r7 δ ε s x) * p7 ν δ ε s x / 2 + divZ7 δ ε s x / r7 δ ε s x ^ 2 +
    τ * Zsq7 δ ε s x / r7 δ ε s x ^ 2

/-- The doubled terminal density `R̃³(F_τ + ν)` at the round level `s = T`. -/
def dens7 (τ ν δ ε T x : ℝ) : ℝ := r7 δ ε T x ^ 3 * (F7 τ ν δ ε T x + ν)

variable {δ ε s x : ℝ}

lemma r7_eq (hδ : 0 < δ) : r7 δ ε s x = δ * r6 ε (s / δ) x := by
  have : δ ≠ 0 := hδ.ne'
  unfold r7 r6; field_simp

lemma r6_ne_of (hδ : 0 < δ) (h : r7 δ ε s x ≠ 0) : r6 ε (s / δ) x ≠ 0 := by
  intro h0; apply h; rw [r7_eq hδ, h0, mul_zero]

/-- **Focusing**: `r_δ' = 1`, `r_δ'' = 0`. -/
theorem seven_focusing (δ ε x s : ℝ) :
    HasDerivAt (fun s => r7 δ ε s x) 1 s ∧ HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s :=
  ⟨by simpa [r7] using (hasDerivAt_id s).add_const (δ * (1 + ε * x) ^ 2), hasDerivAt_const s 1⟩

lemma hasDerivAt_div_const' (δ s : ℝ) :
    HasDerivAt (fun t : ℝ => t / δ) (1 / δ) s := by
  simpa using (hasDerivAt_id s).div_const δ

/-- **The angular divergences** of the rescaled one-forms. -/
theorem seven_div (hδ : 0 < δ) (h : r7 δ ε s x ≠ 0) :
    HasDerivAt (fun x => (1 - x ^ 2) * Zx7 δ ε s x) (divZ7 δ ε s x) x ∧
      HasDerivAt (fun x => (1 - x ^ 2) * wx7 δ ε s x) (divw7 δ ε s x) x :=
  ⟨hasDerivAt_divZ6 (r6_ne_of hδ h), hasDerivAt_divw6 (r6_ne_of hδ h)⟩

/-- **The momentum constraint** `w' + θw = d(1/r_δ)` with `J_m = 0`. -/
theorem seven_momentum (hδ : 0 < δ) (h : r7 δ ε s x ≠ 0) :
    HasDerivAt (fun x => 1 / r7 δ ε s x) (-(2 * δ * ε * (1 + ε * x)) / r7 δ ε s x ^ 2) x ∧
      HasDerivAt (fun s => wx7 δ ε s x)
        (-(2 / r7 δ ε s x) * wx7 δ ε s x + -(2 * δ * ε * (1 + ε * x)) / r7 δ ε s x ^ 2) s := by
  have h6 := r6_ne_of hδ h
  refine ⟨?_, ?_⟩
  · have hr : HasDerivAt (fun x => r7 δ ε s x) (δ * (2 * ε * (1 + ε * x))) x :=
      (((hasDerivAt_phi6 ε x).pow 2).const_mul δ |>.const_add s).congr_deriv (by push_cast; ring)
    have := hr.inv h
    convert this using 1
    · funext y; simp
    · ring
  · have hm := (six_momentum h6).2
    have hc := hm.comp s (hasDerivAt_div_const' δ s)
    refine hc.congr_deriv ?_
    rw [r7_eq hδ]
    unfold wx7
    have hδ' : δ ≠ 0 := hδ.ne'
    field_simp

lemma r2p7_eq (ν : ℝ) (hδ : 0 < δ) (h : r7 δ ε s x ≠ 0) :
    r7 δ ε s x ^ 2 * p7 ν δ ε s x =
      δ * (r6 ε (s / δ) x ^ 2 * p6 ε (s / δ) x) - ν * (r7 δ ε s x ^ 3 - r7 δ ε 0 x ^ 3) := by
  have h6 := r6_ne_of hδ h
  unfold p7
  rw [r7_eq (s := s) hδ]
  have hδ' : δ ≠ 0 := hδ.ne'
  field_simp

/-- **The transverse constraint (`eq:cross`) with `Λ = -3ν`** and `e = 0`:
`(r_δ²p_δ)' = r_δ²(-K_q + div_q w + |w|_q² - 3ν)`. -/
theorem seven_cross (ν : ℝ) (hδ : 0 < δ) (h : r7 δ ε s x ≠ 0) :
    HasDerivAt (fun s => r7 δ ε s x ^ 2 * p7 ν δ ε s x)
      (r7 δ ε s x ^ 2 * (-K7 δ ε s x + divw7 δ ε s x / r7 δ ε s x ^ 2 +
        wsq7 δ ε s x / r7 δ ε s x ^ 2 + 0 - 3 * ν)) s := by
  have h6 := r6_ne_of hδ h
  have hev : (fun s => r7 δ ε s x ^ 2 * p7 ν δ ε s x) =ᶠ[𝓝 s] fun s =>
      δ * (r6 ε (s / δ) x ^ 2 * p6 ε (s / δ) x) - ν * (r7 δ ε s x ^ 3 - r7 δ ε 0 x ^ 3) := by
    have hc : ContinuousAt (fun s => r7 δ ε s x) s := (seven_focusing δ ε x s).1.continuousAt
    filter_upwards [hc.eventually_ne h] with t ht
    exact r2p7_eq ν hδ ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hc := ((six_cross h6).comp s (hasDerivAt_div_const' δ s)).const_mul δ
  have hr3 := (((seven_focusing δ ε x s).1.pow 3).sub_const (r7 δ ε 0 x ^ 3)).const_mul ν
  have := hc.sub hr3
  refine this.congr_deriv ?_
  have hδ' : δ ≠ 0 := hδ.ne'
  have e7 := r7_eq (ε := ε) (s := s) (x := x) hδ
  simp only [K7, lap7, divw7, wsq7, K6]
  rw [e7]
  field_simp
  ring

/-- **`p₀ = 0`** on the initial sphere. -/
theorem seven_p0 (ν δ : ℝ) (hϕ : 1 + ε * x ≠ 0) : p7 ν δ ε 0 x = 0 := by
  unfold p7
  rw [zero_div, six_p0 hϕ]
  simp

/-- **The doubled terminal density**: `R̃³(F_τ + ν) = δ · R̃³F_τ|_{flat}(T/δ) + ν(δϕ²)³`. -/
theorem dens7_eq (τ ν : ℝ) {T : ℝ} (hδ : 0 < δ) (h : r7 δ ε T x ≠ 0) :
    dens7 τ ν δ ε T x = δ * dens6 τ ε (T / δ) x + ν * (δ * (1 + ε * x) ^ 2) ^ 3 := by
  have h6 := r6_ne_of hδ h
  have hδ' : δ ≠ 0 := hδ.ne'
  unfold dens7 F7 dens6 F6 K7 p7 lap7 divZ7 Zsq7 K6
  have e7 := r7_eq (ε := ε) (s := T) (x := x) hδ
  have e0 : r7 δ ε 0 x = δ * (1 + ε * x) ^ 2 := by unfold r7; ring
  rw [e0, e7]
  rw [e7] at h
  field_simp
  ring

/-- `⟨ϕ⁶⟩ = 1 + 5ε² + 3ε⁴ + ε⁶/7`. -/
theorem sixth_avg (ε : ℝ) :
    avg (fun x => (1 + ε * x) ^ 6) = 1 + 5 * ε ^ 2 + 3 * ε ^ 4 + ε ^ 6 / 7 := by
  unfold avg
  have hd : ∀ x ∈ uIcc (-1:ℝ) 1, HasDerivAt (fun x => (1 + ε * x) ^ 7 / (7 * ε))
      ((1 + ε * x) ^ 6) x ∨ ε = 0 := fun x _ => by
    by_cases hε : ε = 0
    · exact Or.inr hε
    · left
      have := ((hasDerivAt_phi6 ε x).pow 7).div_const (7 * ε)
      convert this using 1
      field_simp
      push_cast
      ring
  by_cases hε : ε = 0
  · subst hε; norm_num
  · have hd' : ∀ x ∈ uIcc (-1:ℝ) 1, HasDerivAt (fun x => (1 + ε * x) ^ 7 / (7 * ε))
        ((1 + ε * x) ^ 6) x := fun x hx => (hd x hx).resolve_right hε
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
      ((by fun_prop : Continuous fun x : ℝ => (1 + ε * x) ^ 6).intervalIntegrable _ _)]
    field_simp
    ring

/-- **The power-mean inequality** `a∘³ = ⟨ϕ⁴⟩^{3/2} ≤ ⟨ϕ⁶⟩`. -/
theorem aCirc_cube_le (ε : ℝ) : aCirc ε ^ 3 ≤ avg (fun x => (1 + ε * x) ^ 6) := by
  rw [sixth_avg]
  have hA : 0 ≤ 1 + 2 * ε ^ 2 + ε ^ 4 / 5 := by positivity
  have hsq : aCirc ε ^ 2 = 1 + 2 * ε ^ 2 + ε ^ 4 / 5 := by
    unfold aCirc; rw [area_avg, Real.sq_sqrt hA]
  have h0 : 0 ≤ aCirc ε := Real.sqrt_nonneg _
  have hB : 0 ≤ 1 + 5 * ε ^ 2 + 3 * ε ^ 4 + ε ^ 6 / 7 := by positivity
  have hpoly : (aCirc ε ^ 3) ^ 2 ≤ (1 + 5 * ε ^ 2 + 3 * ε ^ 4 + ε ^ 6 / 7) ^ 2 := by
    have e : (aCirc ε ^ 3) ^ 2 = (aCirc ε ^ 2) ^ 3 := by ring
    rw [e, hsq]
    nlinarith [sq_nonneg ε, pow_nonneg (sq_nonneg ε) 2, pow_nonneg (sq_nonneg ε) 3,
      pow_nonneg (sq_nonneg ε) 4, pow_nonneg (sq_nonneg ε) 5, pow_nonneg (sq_nonneg ε) 6]
  exact (pow_le_pow_iff_left₀ (by positivity) hB two_ne_zero).1 hpoly

/-- `a∘(δ) = ⟨r_δ(0)²⟩^{1/2} = δ a∘^{flat}`. -/
theorem aCirc7 (hδ : 0 < δ) (ε : ℝ) :
    Real.sqrt (avg fun x => r7 δ ε 0 x ^ 2) = δ * aCirc ε := by
  have e : (fun x => r7 δ ε 0 x ^ 2) = fun x => δ ^ 2 * (1 + ε * x) ^ 4 := by
    funext x; unfold r7; ring
  rw [e]
  unfold aCirc avg
  simp only [intervalIntegral.integral_const_mul]
  rw [← mul_assoc, mul_comm (1 / 2 : ℝ) (δ ^ 2), mul_assoc,
    Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]

lemma intervalIntegrable_dens6 (τ : ℝ) {T : ℝ} (hT : 0 < T) (ε : ℝ) :
    IntervalIntegrable (fun x => dens6 τ ε T x) volume (-1) 1 := by
  have hden : ∀ x : ℝ, 0 < T + (1 + ε * x) ^ 2 := fun x => by positivity
  have hc : Continuous fun x : ℝ => P6 ε x + (τ - 1 / 3) *
      (9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) / (T + (1 + ε * x) ^ 2) ^ 3) := by
    have hc2 : Continuous fun x : ℝ =>
        9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) / (T + (1 + ε * x) ^ 2) ^ 3 :=
      Continuous.div (f := fun x : ℝ => 9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2))
        (g := fun x : ℝ => (T + (1 + ε * x) ^ 2) ^ 3) (by fun_prop) (by fun_prop)
        (fun x => (pow_pos (hden x) 3).ne')
    exact (by unfold P6; fun_prop : Continuous fun x => P6 ε x).add (continuous_const.mul hc2)
  exact (hc.intervalIntegrable _ _).congr (fun x _ => (dens6_eq hT ε x).symm)

/-- **The doubled energy of the rescaled family**: `2𝓔_τ = δ · 2𝓔_τ^{flat}(T/δ) + νδ³⟨ϕ⁶⟩`. -/
theorem avg_dens7 (τ ν : ℝ) {T : ℝ} (hδ : 0 < δ) (hT : 0 < T) (ε : ℝ) :
    avg (fun x => dens7 τ ν δ ε T x) =
      δ * twoEτ τ ε (T / δ) + ν * δ ^ 3 * avg (fun x => (1 + ε * x) ^ 6) := by
  have hTδ : 0 < T / δ := div_pos hT hδ
  have hpt : ∀ x, dens7 τ ν δ ε T x = δ * dens6 τ ε (T / δ) x +
      ν * δ ^ 3 * (1 + ε * x) ^ 6 := fun x => by
    have h : r7 δ ε T x ≠ 0 := by unfold r7; positivity
    rw [dens7_eq τ ν hδ h]; ring
  have i1 := (intervalIntegrable_dens6 τ hTδ ε).const_mul δ
  have i2 := (Continuous.intervalIntegrable (μ := volume)
    (by fun_prop : Continuous fun x : ℝ => (1 + ε * x) ^ 6) (-1) 1).const_mul (ν * δ ^ 3)
  have h := tau_one_third_realization.1 τ ε (T / δ) hTδ
  unfold avg at h ⊢
  simp_rw [hpt]
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← h]
  ring

end Rescaled

/-! ## 2. Sharpness at every fixed `ν ≥ 0` -/

/-- **`τ = 1/3` is sharp for every fixed cosmological constant `-3ν`, `ν ≥ 0`.** For every
`τ < 1/3` there are a scale `δ > 0`, a separation `T > 0` and `0 < |ε| < 1` such that the rescaled
forced-tail family (which satisfies the three null constraints with `Λ = -3ν`, `seven_focusing`,
`seven_momentum`, `seven_cross`, and has `p₀ = 0`, `seven_p0`) violates
`2𝓔_τ ≥ a∘ + ν a∘³`; and at `τ = 1/3` the inequality is strict for every `δ, T > 0` and every
`0 < |ε| < 1`. -/
theorem tau_one_third_sharp_pos_nu (ν : ℝ) (hν : 0 ≤ ν) :
    (∀ τ : ℝ, τ < 1 / 3 → ∃ δ T ε : ℝ, 0 < δ ∧ 0 < T ∧ 0 < |ε| ∧ |ε| < 1 ∧
      avg (fun x => dens7 τ ν δ ε T x) <
        Real.sqrt (avg fun x => r7 δ ε 0 x ^ 2) +
          ν * Real.sqrt (avg fun x => r7 δ ε 0 x ^ 2) ^ 3) ∧
    (∀ δ T ε : ℝ, 0 < δ → 0 < T → 0 < |ε| → |ε| < 1 →
      Real.sqrt (avg fun x => r7 δ ε 0 x ^ 2) + ν * Real.sqrt (avg fun x => r7 δ ε 0 x ^ 2) ^ 3 <
        avg (fun x => dens7 (1 / 3) ν δ ε T x)) := by
  refine ⟨fun τ hτ => ?_, fun δ T ε hδ hT hε0 _ => ?_⟩
  · obtain ⟨ε₀, hε₀, hflat⟩ := tau_one_third_sharp.2 τ 1 hτ one_pos
    set ε := min (ε₀ / 2) (1 / 2) with hεdef
    have hεpos : 0 < ε := lt_min (by positivity) (by norm_num)
    have hεabs : |ε| = ε := abs_of_pos hεpos
    have hε1 : |ε| < ε₀ := by rw [hεabs]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hgap := hflat ε (by rw [hεabs]; exact hεpos) hε1
    set g := aCirc ε - twoEτ τ ε 1 with hg
    have hg0 : 0 < g := by linarith
    set M6 := avg (fun x => (1 + ε * x) ^ 6) with hM6
    have hM60 : 0 ≤ M6 := by rw [hM6, sixth_avg]; positivity
    set δ := min 1 (g / (ν * M6 + 1)) with hδdef
    have hνM : 0 < ν * M6 + 1 := by positivity
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hg0 hνM)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδg : δ ≤ g / (ν * M6 + 1) := min_le_right _ _
    refine ⟨δ, δ, ε, hδ0, hδ0, by rw [hεabs]; exact hεpos, ?_, ?_⟩
    · rw [hεabs]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    · rw [avg_dens7 τ ν hδ0 hδ0 ε, aCirc7 hδ0, div_self hδ0.ne']
      have hcub : 0 ≤ ν * (δ * aCirc ε) ^ 3 := by
        have : 0 ≤ aCirc ε := Real.sqrt_nonneg _
        positivity
      -- `ν δ² ⟨ϕ⁶⟩ < g`
      have hsmall : ν * δ ^ 2 * M6 < g := by
        have h1 : ν * δ ^ 2 * M6 ≤ ν * δ * M6 := by
          have : δ ^ 2 ≤ δ := by nlinarith
          have : 0 ≤ ν * M6 := mul_nonneg hν hM60
          nlinarith
        have h2 : ν * δ * M6 < g := by
          have h3 : δ * (ν * M6 + 1) ≤ g := (le_div_iff₀ hνM).1 hδg
          nlinarith
        linarith
      have : ν * δ ^ 3 * M6 < δ * g := by
        have := mul_lt_mul_of_pos_left hsmall hδ0
        nlinarith
      rw [← hM6]
      nlinarith
  · have hε : ε ≠ 0 := abs_pos.1 hε0
    rw [avg_dens7 (1 / 3) ν hδ hT ε, aCirc7 hδ, (tau_one_third_sharp.1 ε (T / δ)).1]
    have hstrict := (tau_one_third_sharp.1 ε (T / δ)).2 hε
    rw [(tau_one_third_sharp.1 ε (T / δ)).1] at hstrict
    have hpm := aCirc_cube_le ε
    have h1 : δ * aCirc ε < δ * (1 + ε ^ 2) := mul_lt_mul_of_pos_left hstrict hδ
    have h2 : ν * (δ * aCirc ε) ^ 3 ≤ ν * δ ^ 3 * avg (fun x => (1 + ε * x) ^ 6) := by
      have e : ν * (δ * aCirc ε) ^ 3 = ν * δ ^ 3 * aCirc ε ^ 3 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hpm (by positivity)
    linarith

/-! ## 3. Monotonicity of the observed four-vector in `τ` -/

section Monotone

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : Ω → Fin 3 → ℝ)
  (R F0 Zsq : Ω → ℝ) (ν : ℝ)

/-- The observed energy `𝓔_τ = ½⟨R³(F₀ + τ|Z|² + ν)⟩` of `eq:mass`. -/
def Eobs (τ : ℝ) : ℝ := (1 / 2) * ∫ ω, R ω ^ 3 * (F0 ω + τ * Zsq ω + ν) ∂μ

/-- The observed dipole `𝐃_τ = ½⟨n R³(F₀ + τ|Z|² + ν)⟩` of `eq:mass`. -/
def Dobs (τ : ℝ) : Fin 3 → ℝ :=
  fun i => (1 / 2) * ∫ ω, n ω i * (R ω ^ 3 * (F0 ω + τ * Zsq ω + ν)) ∂μ

/-- The Euclidean length `|𝐃| = √(𝐃·𝐃)`. -/
def vlen (D : Fin 3 → ℝ) : ℝ := Real.sqrt (D ⬝ᵥ D)

lemma dot3' (u v : Fin 3 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma dot_self_nonneg3 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dot3']
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- Cauchy–Schwarz in `ℝ³`. -/
lemma dot_le_vlen_mul (u v : Fin 3 → ℝ) : u ⬝ᵥ v ≤ vlen u * vlen v := by
  have hu : 0 ≤ u ⬝ᵥ u := dot_self_nonneg3 u
  have hv : 0 ≤ v ⬝ᵥ v := dot_self_nonneg3 v
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    rw [dot3', dot3', dot3']
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
      sq_nonneg (u 1 * v 2 - u 2 * v 1)]
  unfold vlen
  rw [← Real.sqrt_mul hu]
  exact Real.le_sqrt_of_sq_le hcs

lemma vlen_add_le (u v : Fin 3 → ℝ) : vlen (u + v) ≤ vlen u + vlen v := by
  have hu : 0 ≤ u ⬝ᵥ u := dot_self_nonneg3 u
  have hv : 0 ≤ v ⬝ᵥ v := dot_self_nonneg3 v
  have hcs := dot_le_vlen_mul u v
  have hu2 : vlen u ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu
  have hv2 : vlen v ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv
  have h0u : 0 ≤ vlen u := Real.sqrt_nonneg _
  have h0v : 0 ≤ vlen v := Real.sqrt_nonneg _
  unfold vlen
  rw [Real.sqrt_le_left (by positivity)]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
  unfold vlen at hcs hu2 hv2 h0u h0v
  nlinarith

variable (hw : Integrable (fun ω => R ω ^ 3 * Zsq ω) μ)
  (hnw : ∀ i, Integrable (fun ω => n ω i * (R ω ^ 3 * Zsq ω)) μ)
  (hF : Integrable (fun ω => R ω ^ 3 * (F0 ω + ν)) μ)
  (hnF : ∀ i, Integrable (fun ω => n ω i * (R ω ^ 3 * (F0 ω + ν))) μ)
include hw hnw hF hnF

omit hnw hnF in
/-- The energy shift `𝓔_{τ₂} - 𝓔_{τ₁} = ½(τ₂ - τ₁)⟨R³|Z|²⟩`. -/
theorem energy_shift (τ₁ τ₂ : ℝ) : Eobs μ R F0 Zsq ν τ₂ - Eobs μ R F0 Zsq ν τ₁ =
    (1 / 2) * (τ₂ - τ₁) * ∫ ω, R ω ^ 3 * Zsq ω ∂μ := by
  have e : ∀ τ : ℝ, (fun ω => R ω ^ 3 * (F0 ω + τ * Zsq ω + ν)) =
      fun ω => R ω ^ 3 * (F0 ω + ν) + τ * (R ω ^ 3 * Zsq ω) := fun τ => by funext ω; ring
  unfold Eobs
  rw [e, e, integral_add hF (hw.const_mul _), integral_add hF (hw.const_mul _),
    integral_const_mul, integral_const_mul]
  ring

omit hw hF in
/-- The dipole shift `𝐃_{τ₂} - 𝐃_{τ₁} = ½(τ₂ - τ₁)⟨n R³|Z|²⟩`. -/
theorem dipole_shift (τ₁ τ₂ : ℝ) (i : Fin 3) :
    Dobs μ n R F0 Zsq ν τ₂ i - Dobs μ n R F0 Zsq ν τ₁ i =
      (1 / 2) * (τ₂ - τ₁) * ∫ ω, n ω i * (R ω ^ 3 * Zsq ω) ∂μ := by
  have e : ∀ τ : ℝ, (fun ω => n ω i * (R ω ^ 3 * (F0 ω + τ * Zsq ω + ν))) =
      fun ω => n ω i * (R ω ^ 3 * (F0 ω + ν)) + τ * (n ω i * (R ω ^ 3 * Zsq ω)) := fun τ => by
    funext ω; ring
  unfold Dobs
  rw [e, e, integral_add (hnF i) ((hnw i).const_mul _),
    integral_add (hnF i) ((hnw i).const_mul _), integral_const_mul, integral_const_mul]
  ring

omit hF hnF in
/-- `|⟨n w⟩| ≤ ⟨w⟩` for a non-negative weight and unit vectors `n`. -/
lemma vlen_avg_le (hn : ∀ ω, n ω ⬝ᵥ n ω = 1) (hw0 : ∀ ω, 0 ≤ R ω ^ 3 * Zsq ω) :
    vlen (fun i => ∫ ω, n ω i * (R ω ^ 3 * Zsq ω) ∂μ) ≤ ∫ ω, R ω ^ 3 * Zsq ω ∂μ := by
  set V : Fin 3 → ℝ := fun i => ∫ ω, n ω i * (R ω ^ 3 * Zsq ω) ∂μ with hV
  have hVV : V ⬝ᵥ V = ∫ ω, (V ⬝ᵥ n ω) * (R ω ^ 3 * Zsq ω) ∂μ := by
    have e : (fun ω => (V ⬝ᵥ n ω) * (R ω ^ 3 * Zsq ω)) = fun ω =>
        V 0 * (n ω 0 * (R ω ^ 3 * Zsq ω)) + V 1 * (n ω 1 * (R ω ^ 3 * Zsq ω)) +
          V 2 * (n ω 2 * (R ω ^ 3 * Zsq ω)) := by
      funext ω; rw [dot3']; ring
    have i0 : Integrable (fun ω => V 0 * (n ω 0 * (R ω ^ 3 * Zsq ω))) μ := (hnw 0).const_mul _
    have i1 : Integrable (fun ω => V 1 * (n ω 1 * (R ω ^ 3 * Zsq ω))) μ := (hnw 1).const_mul _
    have i2 : Integrable (fun ω => V 2 * (n ω 2 * (R ω ^ 3 * Zsq ω))) μ := (hnw 2).const_mul _
    have i01 : Integrable (fun ω => V 0 * (n ω 0 * (R ω ^ 3 * Zsq ω)) +
        V 1 * (n ω 1 * (R ω ^ 3 * Zsq ω))) μ := i0.add i1
    rw [e, integral_add i01 i2, integral_add i0 i1, integral_const_mul,
      integral_const_mul, integral_const_mul, dot3']
  have hle : V ⬝ᵥ V ≤ vlen V * ∫ ω, R ω ^ 3 * Zsq ω ∂μ := by
    rw [hVV, ← integral_const_mul]
    have i012 : Integrable (fun ω => V 0 * (n ω 0 * (R ω ^ 3 * Zsq ω)) +
        V 1 * (n ω 1 * (R ω ^ 3 * Zsq ω)) + V 2 * (n ω 2 * (R ω ^ 3 * Zsq ω))) μ :=
      (((hnw 0).const_mul (V 0)).add ((hnw 1).const_mul (V 1))).add ((hnw 2).const_mul (V 2))
    have iV : Integrable (fun ω => (V ⬝ᵥ n ω) * (R ω ^ 3 * Zsq ω)) μ :=
      i012.congr (Eventually.of_forall fun ω => by simp only; rw [dot3']; ring)
    refine integral_mono iV (hw.const_mul _) fun ω => ?_
    · have h1 := dot_le_vlen_mul V (n ω)
      have h2 : vlen (n ω) = 1 := by rw [vlen, hn ω, Real.sqrt_one]
      rw [h2, mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (hw0 ω)
  have hV0 : 0 ≤ vlen V := Real.sqrt_nonneg _
  have hsq : vlen V ^ 2 = V ⬝ᵥ V := by
    rw [vlen, Real.sq_sqrt (dot_self_nonneg3 V)]
  by_cases h0 : vlen V = 0
  · rw [h0]; exact integral_nonneg hw0
  · have hpos : 0 < vlen V := lt_of_le_of_ne hV0 (Ne.symm h0)
    have : vlen V * vlen V ≤ vlen V * ∫ ω, R ω ^ 3 * Zsq ω ∂μ := by nlinarith
    exact le_of_mul_le_mul_left this hpos

/-- **The shift is future causal**: `|𝐃_{τ₂} - 𝐃_{τ₁}| ≤ 𝓔_{τ₂} - 𝓔_{τ₁}` for `τ₁ ≤ τ₂`. -/
theorem dipole_shift_le (hn : ∀ ω, n ω ⬝ᵥ n ω = 1) (hw0 : ∀ ω, 0 ≤ R ω ^ 3 * Zsq ω)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    vlen (Dobs μ n R F0 Zsq ν τ₂ - Dobs μ n R F0 Zsq ν τ₁) ≤
      Eobs μ R F0 Zsq ν τ₂ - Eobs μ R F0 Zsq ν τ₁ := by
  have hD : Dobs μ n R F0 Zsq ν τ₂ - Dobs μ n R F0 Zsq ν τ₁ =
      ((1 / 2) * (τ₂ - τ₁)) • fun i => ∫ ω, n ω i * (R ω ^ 3 * Zsq ω) ∂μ := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact dipole_shift μ n R F0 Zsq ν hnw hnF τ₁ τ₂ i
  have hc : 0 ≤ (1 / 2) * (τ₂ - τ₁) := by linarith
  rw [hD, energy_shift μ R F0 Zsq ν hw hF]
  have hvs : vlen (((1 / 2) * (τ₂ - τ₁)) • fun i => ∫ ω, n ω i * (R ω ^ 3 * Zsq ω) ∂μ) =
      (1 / 2) * (τ₂ - τ₁) * vlen (fun i => ∫ ω, n ω i * (R ω ^ 3 * Zsq ω) ∂μ) := by
    unfold vlen
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hc]
  rw [hvs]
  exact mul_le_mul_of_nonneg_left (vlen_avg_le μ n R Zsq hw hnw hn hw0) hc

/-- **Monotonicity of the energy in `τ`**: `𝓔_{τ₁} ≤ 𝓔_{τ₂}` for `τ₁ ≤ τ₂`. -/
theorem energy_mono (hn : ∀ ω, n ω ⬝ᵥ n ω = 1) (hw0 : ∀ ω, 0 ≤ R ω ^ 3 * Zsq ω)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) : Eobs μ R F0 Zsq ν τ₁ ≤ Eobs μ R F0 Zsq ν τ₂ := by
  have := dipole_shift_le μ n R F0 Zsq ν hw hnw hF hnF hn hw0 hτ
  have h0 : 0 ≤ vlen (Dobs μ n R F0 Zsq ν τ₂ - Dobs μ n R F0 Zsq ν τ₁) := Real.sqrt_nonneg _
  linarith

/-- **`𝓔 - |𝐃|` is non-decreasing in `τ`**: `𝓔_{τ₂} - |𝐃_{τ₂}| ≥ 𝓔_{τ₁} - |𝐃_{τ₁}|`. -/
theorem energy_minus_dipole_mono (hn : ∀ ω, n ω ⬝ᵥ n ω = 1) (hw0 : ∀ ω, 0 ≤ R ω ^ 3 * Zsq ω)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    Eobs μ R F0 Zsq ν τ₁ - vlen (Dobs μ n R F0 Zsq ν τ₁) ≤
      Eobs μ R F0 Zsq ν τ₂ - vlen (Dobs μ n R F0 Zsq ν τ₂) := by
  have h := dipole_shift_le μ n R F0 Zsq ν hw hnw hF hnF hn hw0 hτ
  have htri := vlen_add_le (Dobs μ n R F0 Zsq ν τ₁)
    (Dobs μ n R F0 Zsq ν τ₂ - Dobs μ n R F0 Zsq ν τ₁)
  rw [add_sub_cancel] at htri
  linarith

/-- **The Minkowski mass is non-decreasing in `τ`**: if `𝐏_{τ₁}` is future causal, then so is
`𝐏_{τ₂}` and `m(τ₁) ≤ m(τ₂)`, `m = (𝓔² - |𝐃|²)^{1/2}`. -/
theorem mass_mono (hn : ∀ ω, n ω ⬝ᵥ n ω = 1) (hw0 : ∀ ω, 0 ≤ R ω ^ 3 * Zsq ω)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (hcaus : vlen (Dobs μ n R F0 Zsq ν τ₁) ≤ Eobs μ R F0 Zsq ν τ₁) :
    vlen (Dobs μ n R F0 Zsq ν τ₂) ≤ Eobs μ R F0 Zsq ν τ₂ ∧
      Real.sqrt (Eobs μ R F0 Zsq ν τ₁ ^ 2 - vlen (Dobs μ n R F0 Zsq ν τ₁) ^ 2) ≤
        Real.sqrt (Eobs μ R F0 Zsq ν τ₂ ^ 2 - vlen (Dobs μ n R F0 Zsq ν τ₂) ^ 2) := by
  set D₁ := Dobs μ n R F0 Zsq ν τ₁
  set D₂ := Dobs μ n R F0 Zsq ν τ₂
  have hm := energy_minus_dipole_mono μ n R F0 Zsq ν hw hnw hF hnF hn hw0 hτ
  have hΔ := dipole_shift_le μ n R F0 Zsq ν hw hnw hF hnF hn hw0 hτ
  set e := Eobs μ R F0 Zsq ν τ₂ - Eobs μ R F0 Zsq ν τ₁ with he
  have hv0 : ∀ v : Fin 3 → ℝ, 0 ≤ v ⬝ᵥ v := dot_self_nonneg3
  have hsq : ∀ v : Fin 3 → ℝ, vlen v ^ 2 = v ⬝ᵥ v := fun v => Real.sq_sqrt (hv0 v)
  have hl0 : ∀ v : Fin 3 → ℝ, 0 ≤ vlen v := fun v => Real.sqrt_nonneg _
  refine ⟨by linarith [hl0 D₁], Real.sqrt_le_sqrt ?_⟩
  have hD2 : D₂ = D₁ + (D₂ - D₁) := by abel
  have hcs := dot_le_vlen_mul D₁ (D₂ - D₁)
  have hd2 : vlen D₂ ^ 2 = vlen D₁ ^ 2 + 2 * (D₁ ⬝ᵥ (D₂ - D₁)) + vlen (D₂ - D₁) ^ 2 := by
    rw [hsq, hsq, hsq]
    conv_lhs => rw [hD2]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (D₂ - D₁) D₁]
    ring
  have h1 : D₁ ⬝ᵥ (D₂ - D₁) ≤ Eobs μ R F0 Zsq ν τ₁ * e :=
    le_trans hcs (mul_le_mul hcaus hΔ (hl0 _) (le_trans (hl0 _) hcaus))
  have h2 : vlen (D₂ - D₁) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (hl0 _) hΔ 2
  have hE2 : Eobs μ R F0 Zsq ν τ₂ = Eobs μ R F0 Zsq ν τ₁ + e := by rw [he]; ring
  rw [hE2, hd2]
  nlinarith

end Monotone

end

end NullPenrose.ShearedComplete
