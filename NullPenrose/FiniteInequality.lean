module

public import NullPenrose.Schwarzschild
public import NullPenrose.Squares

/-!
# Layer 4: appended tail, cosmological balance, Lorentz boost and sharpness

* `eq:terminalcost`: the appended tail `r = s + u` costs exactly
  `|du|²/R̃ - Z·du + R̃|Z|²/3 = ∫_T^∞ |R̃²Z/(s+u)² - du/(s+u)|² ds`; in particular
  `∫_T^∞ |du|²/(s+u)⁴ ds = |du|²/(3R̃³)`, and the graph square completion leaves `1/3 - 1/4 = 1/12`.
* `lem:balance`: power mean `⟨u³⟩ ≥ ⟨u²⟩^{3/2} ≥ a∘³`, hence `2𝓔 ≥ 2𝓔_* + ν a∘³ ≥ 2 m_ν(a∘)`.
* Lorentz boost optimization (`ll. 634–638`) and `thm:finite` (`eq:main`).
* Sharpness of the coefficient `τ = 1/3` (`eq:quartic`).
-/

@[expose] public section

namespace NullPenrose.FiniteInequality

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild NullPenrose.Squares

/-! ## The appended tail -/

/-- `∫_T^∞ (s+u)^{-(m+2)} ds = 1/((m+1)(T+u)^{m+1})` for `T + u > 0`. -/
theorem integral_Ioi_shift_inv_pow (m : ℕ) {T u : ℝ} (hR : 0 < T + u) :
    IntegrableOn (fun s : ℝ => 1 / (s + u) ^ (m + 2)) (Ioi T) ∧
      ∫ s in Ioi T, 1 / (s + u) ^ (m + 2) = 1 / (((m:ℝ) + 1) * (T + u) ^ (m + 1)) := by
  have hd : ∀ s ∈ Ici T, HasDerivAt
      (fun s : ℝ => -(1 / ((m:ℝ) + 1)) * ((s + u) ^ (m + 1))⁻¹) (1 / (s + u) ^ (m + 2)) s := by
    intro s hs
    have hsu : s + u ≠ 0 := by have : T ≤ s := hs; linarith
    have h1 := hasDerivAt_inv_pow_prim m hsu
    have h2 : HasDerivAt (fun s : ℝ => s + u) 1 s := (hasDerivAt_id' s).add_const u
    have h3 := HasDerivAt.comp (h := fun s : ℝ => s + u) s h1 h2
    convert h3 using 1
    · funext t; rfl
    · ring
  have hpos : ∀ s ∈ Ioi T, (0:ℝ) ≤ 1 / (s + u) ^ (m + 2) := fun s hs => by
    have : 0 < s + u := by have : T < s := hs; linarith
    positivity
  have hlim : Tendsto (fun s : ℝ => -(1 / ((m:ℝ) + 1)) * ((s + u) ^ (m + 1))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_pow_prim m).comp (tendsto_atTop_add_const_right _ u tendsto_id)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  have : ((m:ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- `∫_T^∞ |du|²/(s+u)⁴ ds = |du|²/(3 R̃³)` with `R̃ = T + u`. -/
theorem tail_integral {T u c : ℝ} (hR : 0 < T + u) :
    ∫ s in Ioi T, c / (s + u) ^ 4 = c / (3 * (T + u) ^ 3) := by
  have h := integral_Ioi_shift_inv_pow 2 hR
  have e : ∀ s, c / (s + u) ^ 4 = c * (1 / (s + u) ^ (2 + 2)) := fun s => by ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, h.2]
  push_cast; field_simp; ring

/-- `eq:terminalcost`: the cost of the appended tail. -/
theorem terminal_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z du : E) {T u : ℝ} (hR : 0 < T + u) :
    ∫ s in Ioi T, ‖((T + u) ^ 2 / (s + u) ^ 2) • Z - (1 / (s + u)) • du‖ ^ 2 =
      ‖du‖ ^ 2 / (T + u) - inner ℝ Z du + (T + u) * ‖Z‖ ^ 2 / 3 := by
  set R := T + u with hRdef
  have h0 := integral_Ioi_shift_inv_pow 0 hR
  have h1 := integral_Ioi_shift_inv_pow 1 hR
  have h2 := integral_Ioi_shift_inv_pow 2 hR
  have hpt : ∀ s ∈ Ioi T, ‖(R ^ 2 / (s + u) ^ 2) • Z - (1 / (s + u)) • du‖ ^ 2 =
      R ^ 4 * ‖Z‖ ^ 2 * (1 / (s + u) ^ (2 + 2)) -
        2 * R ^ 2 * inner ℝ Z du * (1 / (s + u) ^ (1 + 2)) +
        ‖du‖ ^ 2 * (1 / (s + u) ^ (0 + 2)) := by
    intro s hs
    have hsu : 0 < s + u := by have : T < s := hs; linarith
    rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    simp only [conj_trivial]
    field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have i2 := (h2.1.const_mul (R ^ 4 * ‖Z‖ ^ 2))
  have i1 := (h1.1.const_mul (2 * R ^ 2 * inner ℝ Z du))
  have i0 := (h0.1.const_mul (‖du‖ ^ 2))
  have e1 := integral_add (i2.sub i1) i0
  have e2 := integral_sub i2 i1
  simp only [Pi.sub_apply] at e1
  rw [e1, e2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h0.2, h1.2, h2.2]
  rw [← hRdef]
  push_cast
  field_simp
  ring

/-- Square completion over the graph gives only `1/4`: the tail cost dominates `R̃|Z|²/12`,
with equality exactly for `du = (R̃/2) Z`. -/
theorem terminal_cost_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z du : E) {R : ℝ} (hR : 0 < R) :
    R * ‖Z‖ ^ 2 / 12 ≤ ‖du‖ ^ 2 / R - inner ℝ Z du + R * ‖Z‖ ^ 2 / 3 := by
  have h := norm_nonneg (du - (R / 2) • Z)
  have hsq : 0 ≤ ‖du - (R / 2) • Z‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_of_nonneg (by positivity),
    real_inner_comm] at hsq
  have : ‖du‖ ^ 2 / R - inner ℝ Z du + R * ‖Z‖ ^ 2 / 3 - R * ‖Z‖ ^ 2 / 12 =
      (‖du‖ ^ 2 - 2 * (R / 2 * inner ℝ Z du) + (R / 2 * ‖Z‖) ^ 2) / R := by
    field_simp; ring
  have : 0 ≤ (‖du‖ ^ 2 - 2 * (R / 2 * inner ℝ Z du) + (R / 2 * ‖Z‖) ^ 2) / R :=
    div_nonneg hsq hR.le
  linarith

/-- The coefficient bookkeeping `1/3 - 1/4 = 1/12`. -/
theorem third_minus_quarter : (1 : ℝ) / 3 - 1 / 4 = 1 / 12 := by norm_num

/-! ## Power mean and the cosmological balance (`lem:balance`) -/

/-- Power mean on a probability space: `⟨X²⟩^{3/2} ≤ ⟨X³⟩` for `X ≥ 0`. -/
theorem power_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) (h2 : Integrable (fun ω => X ω ^ 2) P)
    (h3 : Integrable (fun ω => X ω ^ 3) P) :
    (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (∫ ω, X ω ^ 2 ∂P) ≤ ∫ ω, X ω ^ 3 ∂P := by
  set m2 := ∫ ω, X ω ^ 2 ∂P
  set m3 := ∫ ω, X ω ^ 3 ∂P
  have hm2 : 0 ≤ m2 := integral_nonneg (fun ω => sq_nonneg _)
  have hm3 : 0 ≤ m3 := integral_nonneg (fun ω => pow_nonneg (hX ω) 3)
  rcases hm2.lt_or_eq with hpos | hzero
  · set t := Real.sqrt m2
    have ht : 0 < t := Real.sqrt_pos.2 hpos
    have htt : t ^ 2 = m2 := Real.sq_sqrt hm2
    -- Young: `3 x² t ≤ 2 x³ + t³`
    have hyoung : ∀ ω, X ω ^ 2 ≤ (2 * X ω ^ 3 + t ^ 3) / (3 * t) := fun ω => by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (X ω - t)) (by linarith [hX ω] : 0 ≤ 2 * X ω + t)]
    have hint : m2 ≤ ∫ ω, (2 * X ω ^ 3 + t ^ 3) / (3 * t) ∂P :=
      integral_mono h2 (((h3.const_mul 2).add (integrable_const _)).div_const _) hyoung
    rw [MeasureTheory.integral_div, integral_add (h3.const_mul 2) (integrable_const _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, smul_eq_mul, one_mul]
      at hint
    rw [le_div_iff₀ (by positivity)] at hint
    nlinarith
  · rw [← hzero]; simp [hm3]

/-- `⟨u²⟩ ≥ a∘²` ⟹ `⟨u³⟩ ≥ a∘³`. -/
theorem cube_mean_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → ℝ} {aC : ℝ} (haC : 0 ≤ aC) (hu : ∀ ω, 0 ≤ u ω)
    (h2 : Integrable (fun ω => u ω ^ 2) P) (h3 : Integrable (fun ω => u ω ^ 3) P)
    (hmean : aC ^ 2 ≤ ∫ ω, u ω ^ 2 ∂P) : aC ^ 3 ≤ ∫ ω, u ω ^ 3 ∂P := by
  have hpm := power_mean hu h2 h3
  have hs : aC ≤ Real.sqrt (∫ ω, u ω ^ 2 ∂P) := Real.le_sqrt_of_sq_le hmean
  calc aC ^ 3 = aC ^ 2 * aC := by ring
    _ ≤ (∫ ω, u ω ^ 2 ∂P) * Real.sqrt (∫ ω, u ω ^ 2 ∂P) :=
        mul_le_mul hmean hs haC (le_trans (sq_nonneg _) hmean)
    _ ≤ _ := hpm

/-- The tangent bound `u ≥ r_i ≥ 0` with `⟨r_i²⟩ = a∘²` gives `⟨u²⟩ ≥ a∘²`. -/
theorem sq_mean_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u ri : Ω → ℝ} {aC : ℝ} (hri : ∀ ω, 0 ≤ ri ω) (hu : ∀ ω, ri ω ≤ u ω)
    (hi : Integrable (fun ω => ri ω ^ 2) P) (hu2 : Integrable (fun ω => u ω ^ 2) P)
    (harea : ∫ ω, ri ω ^ 2 ∂P = aC ^ 2) : aC ^ 2 ≤ ∫ ω, u ω ^ 2 ∂P := by
  rw [← harea]
  exact integral_mono hi hu2 (fun ω => pow_le_pow_left₀ (hri ω) (hu ω) 2)

/-- The cosmological identity `R̃³ - 3∫_0^T r² = u³ + 3∫_0^T((s+u)² - r²)` with `R̃ = T + u`. -/
theorem cosmological_identity {T u : ℝ} {r : ℝ → ℝ}
    (hr : IntervalIntegrable (fun s => r s ^ 2) volume 0 T) :
    (T + u) ^ 3 - 3 * ∫ s in (0:ℝ)..T, r s ^ 2 =
      u ^ 3 + 3 * ∫ s in (0:ℝ)..T, ((s + u) ^ 2 - r s ^ 2) := by
  have hpoly : ∫ s in (0:ℝ)..T, (s + u) ^ 2 = ((T + u) ^ 3 - u ^ 3) / 3 := by
    have hd : ∀ s ∈ uIcc (0:ℝ) T, HasDerivAt (fun s => (s + u) ^ 3 / 3) ((s + u) ^ 2) s := by
      intro s _
      have := (((hasDerivAt_id' s).add_const u).pow 3).div_const 3
      convert this using 1; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun s : ℝ => (s + u) ^ 2).intervalIntegrable _ _)]
    ring
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun s : ℝ => (s + u) ^ 2).intervalIntegrable _ _) hr, hpoly]
  ring

/-- The doubled cosmological mass `2 m_ν(a∘) = a∘ + ν a∘³`. -/
def mν (ν aC : ℝ) : ℝ := (aC + ν * aC ^ 3) / 2

/-- Final inequality of `lem:balance` (`eq:balance` is the hypothesis `hbal`):
`2𝓔 = 2𝓔_* + ν(⟨u³⟩ + X)` with `X ≥ 0` (`hextra`, from `(s+u)² ≥ r²`), `ν ≥ 0`,
`⟨u²⟩ ≥ a∘²`, and `2𝓔_* ≥ a∘` give `2𝓔 ≥ 2𝓔_* + ν a∘³ ≥ 2 m_ν(a∘)`. -/
theorem balance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → ℝ} {aC ν E2 Estar2 extra : ℝ} (haC : 0 ≤ aC) (hν : 0 ≤ ν) (hu : ∀ ω, 0 ≤ u ω)
    (h2 : Integrable (fun ω => u ω ^ 2) P) (h3 : Integrable (fun ω => u ω ^ 3) P)
    (hmean : aC ^ 2 ≤ ∫ ω, u ω ^ 2 ∂P) (hextra : 0 ≤ extra)
    (hbal : E2 = Estar2 + ν * ((∫ ω, u ω ^ 3 ∂P) + extra)) (hstar : aC ≤ Estar2) :
    Estar2 + ν * aC ^ 3 ≤ E2 ∧ 2 * mν ν aC ≤ E2 := by
  have hcube := cube_mean_ge haC hu h2 h3 hmean
  have h1 : Estar2 + ν * aC ^ 3 ≤ E2 := by
    rw [hbal]; nlinarith [mul_le_mul_of_nonneg_left hcube hν, mul_nonneg hν hextra]
  refine ⟨h1, ?_⟩
  unfold mν; linarith

/-! ## Lorentz boost optimization and `thm:finite` -/

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Lorentz boost maximization (`ll. 634–638`).** If `m > 0` and
`𝓔 - ⟨v, 𝐃⟩ ≥ m √(1 - |v|²)` for every velocity `|v| < 1`, then `𝓔 ≥ √(|𝐃|² + m²)`. -/
theorem lorentz_invariant_mass_bound {En m : ℝ} {Dv : E3} (hm : 0 < m)
    (h : ∀ v : E3, ‖v‖ < 1 → m * Real.sqrt (1 - ‖v‖ ^ 2) ≤ En - inner ℝ v Dv) :
    Real.sqrt (‖Dv‖ ^ 2 + m ^ 2) ≤ En := by
  set S := Real.sqrt (‖Dv‖ ^ 2 + m ^ 2)
  have hS2 : S ^ 2 = ‖Dv‖ ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  set v : E3 := (1 / S) • Dv
  have hv : ‖v‖ = ‖Dv‖ / S := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have hv1 : ‖v‖ < 1 := by
    rw [hv, div_lt_one hS]
    have : ‖Dv‖ ^ 2 < S ^ 2 := by rw [hS2]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hS.le this
  have hsq : Real.sqrt (1 - ‖v‖ ^ 2) = m / S := by
    rw [hv]
    have : 1 - (‖Dv‖ / S) ^ 2 = (m / S) ^ 2 := by
      field_simp; rw [hS2]; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hin : inner ℝ v Dv = ‖Dv‖ ^ 2 / S := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp; ring
  have := h v hv1
  rw [hsq, hin] at this
  have e : m * (m / S) + ‖Dv‖ ^ 2 / S = S := by
    field_simp; rw [hS2]; ring
  linarith

/-- The energy measured in the frame boosted with velocity `v`:
`𝓔_v = (𝓔 - ⟨v, 𝐃⟩)/√(1 - |v|²)`. -/
def boostedEnergy (En : ℝ) (Dv v : E3) : ℝ := (En - inner ℝ v Dv) / Real.sqrt (1 - ‖v‖ ^ 2)

/-- **Conditional form of `thm:finite` (`eq:main`).** Assumes in every boost frame `v` a
`SquaresHyp` record (`hsq`), `p₀, 𝒞, 𝒢 ≥ 0` (`hp0`, `hC`, `hG`), `L > 0` (`hL`), the identity
`eq:balance` (`hbal`, with `extra ≥ 0` by `hextra`) and `⟨u²⟩ ≥ a∘²` (`hmean`), and proves the
Lorentz-invariant bound `𝓔 ≥ √(|𝐃|² + m_ν(a∘)²)` by maximizing over boosts. The existence of
the fitted data (`thm:fit`, including the Leray–Schauder Lemma `lem:degree`) is not proved here. -/
theorem thm_finite_inequality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {En aC ν : ℝ} {Dv : E3} (haC : 0 < aC) (hν : 0 ≤ ν)
    (X : E3 → RayData Ω) (a : E3 → ℝ) (ζ : E3 → ℂ) (Estar2 : E3 → ℝ) (u : E3 → Ω → ℝ)
    (extra : E3 → ℝ)
    (hsq : ∀ v, ‖v‖ < 1 → SquaresHyp P (X v) (a v) aC (ζ v) (Estar2 v))
    (hp0 : ∀ v, ‖v‖ < 1 → ∀ ω, 0 ≤ (X v).p0 ω) (hC : ∀ v, ‖v‖ < 1 → ∀ ω, 0 ≤ (X v).Cm ω)
    (hG : ∀ v, ‖v‖ < 1 → ∀ ω, 0 ≤ (X v).G ω) (hL : ∀ v, ‖v‖ < 1 → ∀ ω, 0 < (X v).L ω)
    (hu : ∀ v ω, 0 ≤ u v ω) (hu2 : ∀ v, Integrable (fun ω => u v ω ^ 2) P)
    (hu3 : ∀ v, Integrable (fun ω => u v ω ^ 3) P) (hmean : ∀ v, aC ^ 2 ≤ ∫ ω, u v ω ^ 2 ∂P)
    (hextra : ∀ v, 0 ≤ extra v)
    (hbal : ∀ v, ‖v‖ < 1 →
      2 * boostedEnergy En Dv v = Estar2 v + ν * ((∫ ω, u v ω ^ 3 ∂P) + extra v)) :
    Real.sqrt (‖Dv‖ ^ 2 + mν ν aC ^ 2) ≤ En := by
  have hm : 0 < mν ν aC := by unfold mν; positivity
  apply lorentz_invariant_mass_bound hm
  intro v hv
  have hstar := energy_ge (hsq v hv) (hp0 v hv) (hC v hv) (hG v hv) (hL v hv)
  have hb := (balance haC.le hν (hu v) (hu2 v) (hu3 v) (hmean v) (hextra v) (hbal v hv) hstar).2
  have hs : 0 < Real.sqrt (1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
  unfold boostedEnergy at hb
  have : mν ν aC ≤ (En - inner ℝ v Dv) / Real.sqrt (1 - ‖v‖ ^ 2) := by linarith
  rw [le_div_iff₀ hs] at this
  linarith

/-! ## Sharpness of `τ = 1/3` (`eq:quartic`) -/

/-- Sky average over the height coordinate `x = n³ ∈ [-1,1]` (Archimedes: `dΩ/(4π) = dx/2`). -/
def avg (φ : ℝ → ℝ) : ℝ := (1 / 2) * ∫ x in (-1:ℝ)..1, φ x

/-- The initial value of `r + r²p + r div w + r|Z|²/3` for `f = 1 + εx`:
`f² + fΔf + 2|df|²` with `Δx = -2x`, `|dx|² = 1 - x²`, equals `1 + 2ε² - 3ε²x²`. -/
theorem initial_value (ε x : ℝ) :
    (1 + ε * x) ^ 2 + (1 + ε * x) * (ε * (-2 * x)) + 2 * (ε ^ 2 * (1 - x ^ 2)) =
      1 + 2 * ε ^ 2 - 3 * ε ^ 2 * x ^ 2 := by ring

/-- `a∘² = ⟨f⁴⟩ = 1 + 2ε² + ε⁴/5`. -/
theorem area_avg (ε : ℝ) : avg (fun x => (1 + ε * x) ^ 4) = 1 + 2 * ε ^ 2 + ε ^ 4 / 5 := by
  unfold avg
  have hd : ∀ x ∈ uIcc (-1:ℝ) 1, HasDerivAt
      (fun x => x + 2 * ε * x ^ 2 + 2 * ε ^ 2 * x ^ 3 + ε ^ 3 * x ^ 4 + ε ^ 4 * x ^ 5 / 5)
      ((1 + ε * x) ^ 4) x := by
    intro x _
    have hh := (((((hasDerivAt_id x).add (((hasDerivAt_pow 2 x).const_mul (2 * ε)))).add
      ((hasDerivAt_pow 3 x).const_mul (2 * ε ^ 2))).add
      ((hasDerivAt_pow 4 x).const_mul (ε ^ 3))).add
      (((hasDerivAt_pow 5 x).const_mul (ε ^ 4)).div_const 5))
    convert hh using 1 <;> (try funext y) <;> (try simp) <;> (try ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => (1 + ε * x) ^ 4).intervalIntegrable _ _)]
  ring

/-- `2𝓔 = ⟨1 + 2ε² - 3ε²x²⟩ = 1 + ε²`. -/
theorem energy_avg (ε : ℝ) : avg (fun x => 1 + 2 * ε ^ 2 - 3 * ε ^ 2 * x ^ 2) = 1 + ε ^ 2 := by
  unfold avg
  have hd : ∀ x ∈ uIcc (-1:ℝ) 1, HasDerivAt
      (fun x => (1 + 2 * ε ^ 2) * x - ε ^ 2 * x ^ 3) (1 + 2 * ε ^ 2 - 3 * ε ^ 2 * x ^ 2) x := by
    intro x _
    have hh := ((hasDerivAt_id x).const_mul (1 + 2 * ε ^ 2)).sub
      ((hasDerivAt_pow 3 x).const_mul (ε ^ 2))
    convert hh using 1 <;> (try funext y) <;> (try simp) <;> (try ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => 1 + 2 * ε ^ 2 - 3 * ε ^ 2 * x ^ 2).intervalIntegrable
      _ _)]
  ring

/-- `eq:quartic`: `(2𝓔)² - a∘² = 4ε⁴/5`. -/
theorem quartic_excess (ε : ℝ) :
    (avg (fun x => 1 + 2 * ε ^ 2 - 3 * ε ^ 2 * x ^ 2)) ^ 2 - avg (fun x => (1 + ε * x) ^ 4) =
      4 * ε ^ 4 / 5 := by
  rw [energy_avg, area_avg]; ring

/-- The measured area radius of the family: `a∘(ε) = √⟨f⁴⟩`. -/
def aCirc (ε : ℝ) : ℝ := Real.sqrt (avg (fun x => (1 + ε * x) ^ 4))

/-- The correction `⟨r|Z|²_γ⟩` at the last cut `s = T`:
`r|Z|² = 9 ε² f⁶ (1 - x²)/(T + f²)³`. -/
def Wcorr (ε T : ℝ) : ℝ :=
  avg (fun x => 9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) / (T + (1 + ε * x) ^ 2) ^ 3)

/-- The doubled energy with coefficient `τ`: `2𝓔_τ = 2𝓔 + (τ - 1/3)⟨r|Z|²⟩`. -/
def twoEτ (τ ε T : ℝ) : ℝ := 1 + ε ^ 2 + (τ - 1 / 3) * Wcorr ε T

/-- Lower bound `⟨r|Z|²⟩ ≥ (3/32) ε²/(T + 9/4)³` for `|ε| ≤ 1/2`. -/
theorem Wcorr_ge {ε T : ℝ} (hT : 0 < T) (hε : |ε| ≤ 1 / 2) :
    3 / 32 * ε ^ 2 / (T + 9 / 4) ^ 3 ≤ Wcorr ε T := by
  unfold Wcorr avg
  set c := 9 * ε ^ 2 * (1 / 64) / (T + 9 / 4) ^ 3
  have hc0 : 0 ≤ c := by positivity
  have hden : ∀ x : ℝ, 0 < T + (1 + ε * x) ^ 2 := fun x => by positivity
  have hcont : Continuous fun x : ℝ =>
      9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) / (T + (1 + ε * x) ^ 2) ^ 3 := by
    exact Continuous.div (f := fun x : ℝ => 9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2))
      (g := fun x : ℝ => (T + (1 + ε * x) ^ 2) ^ 3) (by fun_prop) (by fun_prop)
      (fun x => (pow_pos (hden x) 3).ne')
  have hmono : ∫ x in (-1:ℝ)..1, c * (1 - x ^ 2) ≤
      ∫ x in (-1:ℝ)..1, 9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) /
        (T + (1 + ε * x) ^ 2) ^ 3 := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun x : ℝ => c * (1 - x ^ 2)).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
    intro x hx
    have hx1 : |x| ≤ 1 := abs_le.2 ⟨hx.1, hx.2⟩
    have hεx : |ε * x| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg x]
    have hlo : 1 / 2 ≤ 1 + ε * x := by linarith [neg_abs_le (ε * x)]
    have hhi : 1 + ε * x ≤ 3 / 2 := by linarith [le_abs_self (ε * x)]
    have h6 : (1 / 2) ^ 6 ≤ (1 + ε * x) ^ 6 := pow_le_pow_left₀ (by norm_num) hlo 6
    have h2 : (1 + ε * x) ^ 2 ≤ 9 / 4 := by nlinarith
    have hD : (T + (1 + ε * x) ^ 2) ^ 3 ≤ (T + 9 / 4) ^ 3 :=
      pow_le_pow_left₀ (hden x).le (by linarith) 3
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_le.1 hx1]
    have hD0 := pow_pos (hden x) 3
    rw [le_div_iff₀ hD0]
    have hcD : c * (T + (1 + ε * x) ^ 2) ^ 3 ≤ 9 * ε ^ 2 * (1 / 64) := by
      have hTp : 0 < (T + 9 / 4) ^ 3 := by positivity
      calc c * (T + (1 + ε * x) ^ 2) ^ 3 ≤ c * (T + 9 / 4) ^ 3 :=
            mul_le_mul_of_nonneg_left hD hc0
        _ = 9 * ε ^ 2 * (1 / 64) := by unfold c; field_simp
    have h64 : (1 / 64 : ℝ) ≤ (1 + ε * x) ^ 6 := by norm_num at h6 ⊢; linarith
    calc c * (1 - x ^ 2) * (T + (1 + ε * x) ^ 2) ^ 3 =
        (c * (T + (1 + ε * x) ^ 2) ^ 3) * (1 - x ^ 2) := by ring
      _ ≤ 9 * ε ^ 2 * (1 / 64) * (1 - x ^ 2) := mul_le_mul_of_nonneg_right hcD h1x
      _ ≤ 9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ h1x
          exact mul_le_mul_of_nonneg_left h64 (by positivity)
  have hval : ∫ x in (-1:ℝ)..1, c * (1 - x ^ 2) = c * (4 / 3) := by
    have hd : ∀ x ∈ uIcc (-1:ℝ) 1, HasDerivAt (fun x => c * (x - x ^ 3 / 3)) (c * (1 - x ^ 2)) x :=
      by
      intro x _
      have hh := ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).const_mul c
      convert hh using 1 <;> (try funext y) <;> (try simp) <;> (try ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ => c * (1 - x ^ 2)).intervalIntegrable _ _)]
    ring
  rw [hval] at hmono
  have : 3 / 32 * ε ^ 2 / (T + 9 / 4) ^ 3 = 1 / 2 * (c * (4 / 3)) := by
    unfold c; field_simp; ring
  rw [this]
  linarith

/-- **Sharpness of `τ = 1/3` (`eq:quartic`).**
(i) At `τ = 1/3` the quadratic term vanishes identically, `2𝓔_{1/3} = 1 + ε²`, and the quartic
excess `(2𝓔)² - a∘² = 4ε⁴/5` is strictly positive for `ε ≠ 0`: the bound holds strictly.
(ii) For every `τ < 1/3` and every fixed separation `T > 0` there is `ε₀ > 0` such that all
`0 < |ε| < ε₀` violate the energy bound: `2𝓔_τ < a∘ = 2 m₀(a∘)`. -/
theorem tau_one_third_sharp :
    (∀ ε T : ℝ, twoEτ (1 / 3) ε T = 1 + ε ^ 2 ∧
      (ε ≠ 0 → aCirc ε < twoEτ (1 / 3) ε T)) ∧
    (∀ τ T : ℝ, τ < 1 / 3 → 0 < T → ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      twoEτ τ ε T < aCirc ε) := by
  have hA : ∀ ε : ℝ, 0 ≤ avg (fun x => (1 + ε * x) ^ 4) := fun ε => by
    rw [area_avg]; positivity
  refine ⟨fun ε T => ⟨by unfold twoEτ; ring, fun hε => ?_⟩, fun τ T hτ hT => ?_⟩
  · unfold twoEτ
    simp only [sub_self, zero_mul, add_zero]
    unfold aCirc
    have hq := quartic_excess ε
    rw [energy_avg] at hq
    have hpos : 0 < 4 * ε ^ 4 / 5 := by positivity
    rw [show (1:ℝ) + ε ^ 2 = Real.sqrt ((1 + ε ^ 2) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (hA ε) (by linarith)
  · set κ := (1 / 3 - τ) * (3 / 32) / (T + 9 / 4) ^ 3
    have hκ : 0 < κ := by
      have : 0 < 1 / 3 - τ := by linarith
      positivity
    refine ⟨min (1 / 2) (Real.sqrt (5 / 2 * κ)), lt_min (by norm_num)
      (Real.sqrt_pos.2 (by positivity)), fun ε hε0 hε => ?_⟩
    have hε1 : |ε| ≤ 1 / 2 := le_trans hε.le (min_le_left _ _)
    have hε2 : |ε| < Real.sqrt (5 / 2 * κ) := lt_of_lt_of_le hε (min_le_right _ _)
    have hεsq : ε ^ 2 < 5 / 2 * κ := by
      have := pow_lt_pow_left₀ hε2 (abs_nonneg ε) (two_ne_zero)
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at this
    have hW := Wcorr_ge hT hε1
    have hε0' : 0 < ε ^ 2 := by
      have : ε ≠ 0 := abs_pos.1 hε0
      positivity
    -- `1 + ε² - a∘ ≤ (2/5) ε⁴`
    have hA2 : aCirc ε ^ 2 = 1 + 2 * ε ^ 2 + ε ^ 4 / 5 := by
      unfold aCirc; rw [Real.sq_sqrt (hA ε), area_avg]
    have haC0 : 0 ≤ aCirc ε := Real.sqrt_nonneg _
    have haC1 : 1 ≤ aCirc ε := by nlinarith [sq_nonneg ε, sq_nonneg (ε ^ 2)]
    have hgap : 1 + ε ^ 2 - aCirc ε ≤ 2 / 5 * ε ^ 4 := by
      have hprod : (1 + ε ^ 2 - aCirc ε) * (1 + ε ^ 2 + aCirc ε) = 4 * ε ^ 4 / 5 := by
        nlinarith [hA2]
      have hsum : 2 ≤ 1 + ε ^ 2 + aCirc ε := by nlinarith [sq_nonneg ε]
      by_contra hneg
      push_neg at hneg
      have : 2 / 5 * ε ^ 4 * 2 < (1 + ε ^ 2 - aCirc ε) * (1 + ε ^ 2 + aCirc ε) := by
        have h4 : 0 ≤ 2 / 5 * ε ^ 4 := by positivity
        calc 2 / 5 * ε ^ 4 * 2 ≤ 2 / 5 * ε ^ 4 * (1 + ε ^ 2 + aCirc ε) :=
              mul_le_mul_of_nonneg_left hsum h4
          _ < (1 + ε ^ 2 - aCirc ε) * (1 + ε ^ 2 + aCirc ε) :=
              mul_lt_mul_of_pos_right hneg (by linarith)
      rw [hprod] at this; linarith
    -- the negative quadratic correction dominates the quartic gap
    have hcorr : (τ - 1 / 3) * Wcorr ε T ≤ -(κ * ε ^ 2) := by
      have : (1 / 3 - τ) * (3 / 32 * ε ^ 2 / (T + 9 / 4) ^ 3) ≤ (1 / 3 - τ) * Wcorr ε T :=
        mul_le_mul_of_nonneg_left hW (by linarith)
      have e : (1 / 3 - τ) * (3 / 32 * ε ^ 2 / (T + 9 / 4) ^ 3) = κ * ε ^ 2 := by
        unfold κ; field_simp
      linarith
    have hq : 2 / 5 * ε ^ 4 < κ * ε ^ 2 := by
      have : 2 / 5 * ε ^ 4 = (2 / 5 * ε ^ 2) * ε ^ 2 := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right (by linarith) hε0'
    unfold twoEτ
    linarith

end

end NullPenrose.FiniteInequality
