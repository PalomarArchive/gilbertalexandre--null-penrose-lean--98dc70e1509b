module

public import NullPenrose.Schwarzschild

/-!
# Tail contraction for the Jacobi rows (`thm:equal`, `Null-Penrose.tex` l. 992–994)

In the equality case at null infinity the actual parallel coframe `E` and the rows `F` of a tilted
Schwarzschild (or, at `ν = 0` with charge, Reissner–Nordström) sheet solve the same row equations
`y'' = ±λ y` (respectively `y'' + (λ + 2C₀²) y = 0`) with the same asymptote `(s + c) Id - H`. The
manuscript concludes `E = F` because a difference `y` with zero limiting value and slope satisfies
`|y(s)| ≤ ∫_s^∞ (t - s) λ(t) |y(t)| dt`, an integral operator that contracts in supremum norm on a
distant tail, and uniqueness for the linear equation then gives equality everywhere.

This file proves that argument for functions with values in any real Banach space `V`.

* `tail_bound`: the improper fundamental theorem of calculus estimate
  `‖f(s)‖ ≤ B/((m+1) s^{m+1})` for `f → 0` with `‖f'(t)‖ ≤ B/t^{m+2}`.
* `tail_vanish`: if `‖y''(t)‖ ≤ (c/t³)‖y(t)‖` on `[S, ∞)` with `c < 2S`, and `y, y' → 0`, then
  `y = 0` on `[S, ∞)`: the two-fold tail integral has norm at most `c/(2S) < 1`.
* `backward_unique`: Grönwall uniqueness for `‖y''‖ ≤ L‖y‖` on `[S₀, S]` with zero data at `S`.
* `jacobi_tail_unique`: the combination; on `[S₀, ∞)`, `S₀ > 0`, a solution of
  `‖y''(t)‖ ≤ (c/t³)‖y(t)‖` with `y, y' → 0` vanishes identically.
* `rows_eq_of_jacobi`: two solutions of `y'' = μ(t) y` with `|μ(t)| ≤ c/t³` and the same asymptote
  coincide (`E = F` in `thm:equal`).
* `schwarzschild_lambda_le`: the Schwarzschild coefficient `λ = 3ad²/(2R⁵)` satisfies the
  hypothesis `λ ≤ c/s³` on rays with `R(s) ≥ k s`, and the charged coefficient
  `λ + 2C₀² = 3a d²/(2R⁵) + 2q²d²/R⁶` (Reissner–Nordström, `ν = 0`) satisfies it too
  (`rn_coefficient_le`).
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Real MeasureTheory Set Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## The improper fundamental theorem of calculus on a tail -/

/-- `t ↦ B/t^{m+2}` is integrable on `(s, ∞)` with integral `B/((m+1)s^{m+1})`, `s > 0`. -/
lemma integrableOn_const_div_pow (m : ℕ) (B : ℝ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => B / t ^ (m + 2)) (Ioi s) ∧
      ∫ t in Ioi s, B / t ^ (m + 2) = B / ((m + 1) * s ^ (m + 1)) := by
  obtain ⟨hi, hv⟩ := NullPenrose.Schwarzschild.integral_Ioi_inv_pow m hs
  have hfun : (fun t : ℝ => B / t ^ (m + 2)) = fun t => B * (1 / t ^ (m + 2)) := by
    funext t; ring
  refine ⟨by rw [hfun]; exact hi.const_mul B, ?_⟩
  rw [hfun, integral_const_mul, hv]
  ring

/-- **The tail estimate.** If `f → 0` at infinity, `f' = df/dt` is continuous on `[S, ∞)` and
`‖f'(t)‖ ≤ B/t^{m+2}` there, then `‖f(s)‖ ≤ B/((m+1)s^{m+1})` for `s ≥ S > 0`, because
`f(s) = -∫_s^∞ f'`. -/
theorem tail_bound [CompleteSpace V] (m : ℕ) {f f' : ℝ → V} {S B : ℝ} (hS : 0 < S)
    (hf : ∀ t, S ≤ t → HasDerivAt f (f' t) t) (hf'c : ContinuousOn f' (Ici S))
    (hlim : Tendsto f atTop (𝓝 0)) (hb : ∀ t, S ≤ t → ‖f' t‖ ≤ B / t ^ (m + 2)) :
    ∀ s, S ≤ s → ‖f s‖ ≤ B / ((m + 1) * s ^ (m + 1)) := by
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le hS hs
  obtain ⟨hgi, hgv⟩ := integrableOn_const_div_pow m B hs0
  have hsub : Ioi s ⊆ Ici S := fun t ht => le_trans hs (le_of_lt ht)
  have hmeas : AEStronglyMeasurable f' (volume.restrict (Ioi s)) :=
    (hf'c.mono hsub).aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn f' (Ioi s) := by
    refine Integrable.mono' hgi hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    exact hb t (le_trans hs (le_of_lt ht))
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (m := (0 : V))
    (hf s hs).continuousAt.continuousWithinAt
    (fun t ht => hf t (le_trans hs (le_of_lt ht))) hint hlim
  have hnorm : ‖∫ t in Ioi s, f' t‖ ≤ ∫ t in Ioi s, B / t ^ (m + 2) := by
    refine norm_integral_le_of_norm_le hgi ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    exact hb t (le_trans hs (le_of_lt ht))
  rw [hFTC, zero_sub, norm_neg, hgv] at hnorm
  exact hnorm

/-! ## The contraction on a distant tail -/

omit [NormedSpace ℝ V] in
/-- A continuous function on `[S, ∞)` with limit zero is bounded there. -/
lemma exists_bound_of_tendsto_zero {y : ℝ → V} {S : ℝ} (hy : ContinuousOn y (Ici S))
    (hlim : Tendsto y atTop (𝓝 0)) : ∃ M, 0 ≤ M ∧ ∀ t, S ≤ t → ‖y t‖ ≤ M := by
  have hn : Tendsto (fun t => ‖y t‖) atTop (𝓝 0) := by simpa using hlim.norm
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hn.eventually (ge_mem_nhds (zero_lt_one' ℝ)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := S) (b := T)).exists_bound_of_continuousOn
    (hy.mono Icc_subset_Ici_self)
  refine ⟨max 1 C, le_trans zero_le_one (le_max_left _ _), fun t ht => ?_⟩
  rcases le_total t T with htT | htT
  · exact le_trans (hC t ⟨ht, htT⟩) (le_max_right _ _)
  · exact le_trans (hT t htT) (le_max_left _ _)

/-- One contraction step: `‖y‖ ≤ K` on `[S, ∞)` implies `‖y‖ ≤ (c/(2S)) K` there. -/
lemma tail_step [CompleteSpace V] {y y₁ y₂ : ℝ → V} {S c K : ℝ} (hS : 0 < S) (hc : 0 ≤ c)
    (hK : 0 ≤ K)
    (hy : ∀ t, S ≤ t → HasDerivAt y (y₁ t) t) (hy₁ : ∀ t, S ≤ t → HasDerivAt y₁ (y₂ t) t)
    (hy₁c : ContinuousOn y₁ (Ici S)) (hy₂c : ContinuousOn y₂ (Ici S))
    (hlim : Tendsto y atTop (𝓝 0)) (hlim₁ : Tendsto y₁ atTop (𝓝 0))
    (hb : ∀ t, S ≤ t → ‖y₂ t‖ ≤ c / t ^ 3 * ‖y t‖) (hyK : ∀ t, S ≤ t → ‖y t‖ ≤ K) :
    ∀ t, S ≤ t → ‖y t‖ ≤ c / (2 * S) * K := by
  have hb₂ : ∀ t, S ≤ t → ‖y₂ t‖ ≤ c * K / t ^ (1 + 2) := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hS ht
    calc ‖y₂ t‖ ≤ c / t ^ 3 * ‖y t‖ := hb t ht
      _ ≤ c / t ^ 3 * K := mul_le_mul_of_nonneg_left (hyK t ht) (by positivity)
      _ = c * K / t ^ (1 + 2) := by ring
  have h1 := tail_bound 1 hS hy₁ hy₂c hlim₁ hb₂
  have hb₁ : ∀ t, S ≤ t → ‖y₁ t‖ ≤ c * K / 2 / t ^ (0 + 2) := fun t ht => by
    have := h1 t ht
    convert this using 1
    push_cast
    ring
  have h0 := tail_bound 0 hS hy hy₁c hlim hb₁
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le hS ht
  calc ‖y t‖ ≤ c * K / 2 / ((0 + 1) * t ^ (0 + 1)) := by exact_mod_cast h0 t ht
    _ = c * K / (2 * t) := by ring
    _ ≤ c * K / (2 * S) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = c / (2 * S) * K := by ring

/-- **Tail vanishing (`thm:equal`).** If `y'' = y₂` with `‖y₂(t)‖ ≤ (c/t³)‖y(t)‖` on `[S, ∞)`,
`0 ≤ c < 2S`, and `y, y' → 0` at infinity, then `y = 0` on `[S, ∞)`: iterating `tail_step` gives
`‖y‖ ≤ (c/(2S))ⁿ M → 0`. -/
theorem tail_vanish [CompleteSpace V] {y y₁ y₂ : ℝ → V} {S c : ℝ} (hS : 0 < S) (hc : 0 ≤ c)
    (hcS : c < 2 * S)
    (hy : ∀ t, S ≤ t → HasDerivAt y (y₁ t) t) (hy₁ : ∀ t, S ≤ t → HasDerivAt y₁ (y₂ t) t)
    (hy₁c : ContinuousOn y₁ (Ici S)) (hy₂c : ContinuousOn y₂ (Ici S))
    (hlim : Tendsto y atTop (𝓝 0)) (hlim₁ : Tendsto y₁ atTop (𝓝 0))
    (hb : ∀ t, S ≤ t → ‖y₂ t‖ ≤ c / t ^ 3 * ‖y t‖) :
    ∀ t, S ≤ t → y t = 0 := by
  have hyc : ContinuousOn y (Ici S) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_tendsto_zero hyc hlim
  set q := c / (2 * S) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; exact hcS
  have hiter : ∀ n : ℕ, ∀ t, S ≤ t → ‖y t‖ ≤ q ^ n * M := by
    intro n
    induction n with
    | zero => intro t ht; simpa using hM t ht
    | succ n ih =>
      intro t ht
      have := tail_step hS hc (by positivity) hy hy₁ hy₁c hy₂c hlim hlim₁ hb ih t ht
      calc ‖y t‖ ≤ q * (q ^ n * M) := this
        _ = q ^ (n + 1) * M := by ring
  intro t ht
  have hlimq : Tendsto (fun n : ℕ => q ^ n * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const M
  have hle : ‖y t‖ ≤ 0 := ge_of_tendsto' hlimq fun n => hiter n t ht
  exact norm_le_zero_iff.1 hle

/-! ## Backward uniqueness on a compact interval -/

/-- **Grönwall uniqueness backwards.** If `‖y''‖ ≤ L‖y‖` on `[S₀, S]` and `y(S) = y'(S) = 0`, then
`y = 0` on `[S₀, S]`. The pair `(y, y')(-τ)` satisfies `‖d/dτ‖ ≤ max 1 L · ‖·‖` with zero initial
value at `τ = -S`. -/
theorem backward_unique {y y₁ y₂ : ℝ → V} {S₀ S L : ℝ}
    (hy : ∀ t ∈ Icc S₀ S, HasDerivAt y (y₁ t) t) (hy₁ : ∀ t ∈ Icc S₀ S, HasDerivAt y₁ (y₂ t) t)
    (hb : ∀ t ∈ Icc S₀ S, ‖y₂ t‖ ≤ L * ‖y t‖) (h0 : y S = 0) (h1 : y₁ S = 0) :
    ∀ t ∈ Icc S₀ S, y t = 0 := by
  have hmem : ∀ τ ∈ Icc (-S) (-S₀), -τ ∈ Icc S₀ S := fun τ hτ => ⟨by linarith [hτ.2],
    by linarith [hτ.1]⟩
  have hderiv : ∀ τ ∈ Icc (-S) (-S₀), HasDerivAt (fun τ => (y (-τ), y₁ (-τ)))
      ((-y₁ (-τ), -y₂ (-τ)) : V × V) τ := fun τ hτ => by
    have hn : HasDerivAt (fun τ : ℝ => -τ) (-1) τ := by
      have h := (hasDerivAt_id' τ).neg
      exact h
    have h1' := (hy (-τ) (hmem τ hτ)).scomp τ hn
    have h2' := (hy₁ (-τ) (hmem τ hτ)).scomp τ hn
    exact (h1'.prodMk h2').congr_deriv (by simp)
  have hcont : ContinuousOn (fun τ => (y (-τ), y₁ (-τ))) (Icc (-S) (-S₀)) := fun τ hτ =>
    (hderiv τ hτ).continuousAt.continuousWithinAt
  have hK : 0 ≤ max 1 L := le_trans zero_le_one (le_max_left _ _)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun τ => (y (-τ), y₁ (-τ))) (f' := fun τ => ((-y₁ (-τ), -y₂ (-τ)) : V × V))
    (δ := 0) (K := max 1 L) (ε := 0) hcont
    (fun τ hτ => (hderiv τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (by simp [h0, h1])
    (fun τ hτ => by
      have hτ' := hmem τ (Ico_subset_Icc_self hτ)
      rw [add_zero]
      show ‖((-y₁ (-τ), -y₂ (-τ)) : V × V)‖ ≤ max 1 L * ‖((y (-τ), y₁ (-τ)) : V × V)‖
      rw [Prod.norm_def, Prod.norm_def, norm_neg, norm_neg]
      refine max_le ?_ ?_
      · calc ‖y₁ (-τ)‖ ≤ max ‖y (-τ)‖ ‖y₁ (-τ)‖ := le_max_right _ _
          _ = 1 * max ‖y (-τ)‖ ‖y₁ (-τ)‖ := (one_mul _).symm
          _ ≤ max 1 L * max ‖y (-τ)‖ ‖y₁ (-τ)‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · calc ‖y₂ (-τ)‖ ≤ L * ‖y (-τ)‖ := hb _ hτ'
          _ ≤ max 1 L * max ‖y (-τ)‖ ‖y₁ (-τ)‖ :=
            mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) hK)
  intro t ht
  have hτ : -t ∈ Icc (-S) (-S₀) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have := hgron (-t) hτ
  rw [gronwallBound_ε0_δ0] at this
  have hf0 : ((y (- -t), y₁ (- -t)) : V × V) = 0 := norm_le_zero_iff.1 this
  have := congrArg Prod.fst hf0
  simpa using this

/-! ## Uniqueness for the Jacobi rows on `[S₀, ∞)` -/

/-- **`thm:equal`: a Jacobi difference with zero asymptote vanishes.** On `[S₀, ∞)`, `S₀ > 0`, a
`C²` solution of `‖y''(t)‖ ≤ (c/t³)‖y(t)‖` with `y, y' → 0` vanishes identically: it vanishes on
the tail `[max S₀ (c+1), ∞)` by `tail_vanish`, and on `[S₀, max S₀ (c+1)]` by `backward_unique`. -/
theorem jacobi_tail_unique [CompleteSpace V] {y y₁ y₂ : ℝ → V} {S₀ c : ℝ} (hS₀ : 0 < S₀)
    (hc : 0 ≤ c)
    (hy : ∀ t, S₀ ≤ t → HasDerivAt y (y₁ t) t) (hy₁ : ∀ t, S₀ ≤ t → HasDerivAt y₁ (y₂ t) t)
    (hy₂c : ContinuousOn y₂ (Ici S₀))
    (hlim : Tendsto y atTop (𝓝 0)) (hlim₁ : Tendsto y₁ atTop (𝓝 0))
    (hb : ∀ t, S₀ ≤ t → ‖y₂ t‖ ≤ c / t ^ 3 * ‖y t‖) :
    ∀ t, S₀ ≤ t → y t = 0 := by
  set S := max S₀ (c + 1) with hSdef
  have hS : 0 < S := lt_of_lt_of_le hS₀ (le_max_left _ _)
  have hSS₀ : S₀ ≤ S := le_max_left _ _
  have hcS : c < 2 * S := by have := le_max_right S₀ (c + 1); linarith
  have hy₁c : ContinuousOn y₁ (Ici S₀) := fun t ht => (hy₁ t ht).continuousAt.continuousWithinAt
  have htail := tail_vanish hS hc hcS (fun t ht => hy t (le_trans hSS₀ ht))
    (fun t ht => hy₁ t (le_trans hSS₀ ht)) (hy₁c.mono (Ici_subset_Ici.2 hSS₀))
    (hy₂c.mono (Ici_subset_Ici.2 hSS₀)) hlim hlim₁ (fun t ht => hb t (le_trans hSS₀ ht))
  have hyS : y S = 0 := htail S le_rfl
  have hy₁S : y₁ S = 0 := by
    have hz : HasDerivWithinAt y 0 (Ici S) S :=
      (hasDerivWithinAt_const S (Ici S) (0 : V)).congr (fun t ht => htail t ht) hyS
    exact (uniqueDiffOn_Ici S S (show S ∈ Ici S from le_rfl)).eq_deriv _ (hy S hSS₀).hasDerivWithinAt hz
  have hback := backward_unique (L := c / S₀ ^ 3) (fun t ht => hy t ht.1) (fun t ht => hy₁ t ht.1)
    (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hS₀ ht.1
      calc ‖y₂ t‖ ≤ c / t ^ 3 * ‖y t‖ := hb t ht.1
        _ ≤ c / S₀ ^ 3 * ‖y t‖ := by
          have := ht.1
          gcongr) hyS hy₁S
  intro t ht
  rcases le_total t S with htS | htS
  · exact hback t ⟨ht, htS⟩
  · exact htail t htS

/-- **`E = F` in `thm:equal`.** Two `C²` solutions of the same row equation `y'' = μ(t) y`,
`|μ(t)| ≤ c/t³` on `[S₀, ∞)`, with the same asymptote (their difference and the difference of
their slopes tend to zero) coincide on `[S₀, ∞)`. With `μ = λ` for the first row and `μ = -λ`
for the second (or `μ = -(λ + 2C₀²)` on a Reissner–Nordström sheet) this identifies the actual
parallel coframe with the rows `eq:Schrows`. -/
theorem rows_eq_of_jacobi [CompleteSpace V] {E F E₁ F₁ : ℝ → V} {μ : ℝ → ℝ} {S₀ c : ℝ}
    (hS₀ : 0 < S₀) (hc : 0 ≤ c)
    (hE : ∀ t, S₀ ≤ t → HasDerivAt E (E₁ t) t)
    (hE₁ : ∀ t, S₀ ≤ t → HasDerivAt E₁ (μ t • E t) t)
    (hF : ∀ t, S₀ ≤ t → HasDerivAt F (F₁ t) t)
    (hF₁ : ∀ t, S₀ ≤ t → HasDerivAt F₁ (μ t • F t) t)
    (hμc : ContinuousOn μ (Ici S₀)) (hμ : ∀ t, S₀ ≤ t → |μ t| ≤ c / t ^ 3)
    (hlim : Tendsto (fun t => E t - F t) atTop (𝓝 0))
    (hlim₁ : Tendsto (fun t => E₁ t - F₁ t) atTop (𝓝 0)) :
    ∀ t, S₀ ≤ t → E t = F t := by
  have hEc : ContinuousOn E (Ici S₀) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (Ici S₀) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have key := jacobi_tail_unique (y := fun t => E t - F t) (y₁ := fun t => E₁ t - F₁ t)
    (y₂ := fun t => μ t • (E t - F t)) hS₀ hc (fun t ht => (hE t ht).sub (hF t ht))
    (fun t ht => by
      have := (hE₁ t ht).sub (hF₁ t ht)
      rwa [← smul_sub] at this)
    (hμc.smul (hEc.sub hFc)) hlim hlim₁
    (fun t ht => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hμ t ht) (norm_nonneg _))
  exact fun t ht => sub_eq_zero.1 (key t ht)

/-- **The ray coefficients decay like `t⁻³`.** On a ray with `R(t) ≥ k t`, `k > 0`, the
coefficients `A/R⁵ + B/R⁶` of the row equations (the Schwarzschild `λ = 3ad²/(2R⁵)` has
`A = 3ad²/2`, `B = 0`; the charged second-row coefficient `λ + 2C₀² = 3a_Q d²/(2R⁵) - 2q²d²/R⁶`
of `rn_row2_coefficient` has `A = 3a_Q d²/2`, `B = -2q²d²`) are bounded by `c/t³` on `[S₀, ∞)`,
the hypothesis of `rows_eq_of_jacobi`. -/
theorem ray_coefficient_le {A B k S₀ t R : ℝ} (hk : 0 < k) (hS₀ : 0 < S₀) (ht : S₀ ≤ t)
    (hR : k * t ≤ R) :
    |A / R ^ 5 + B / R ^ 6| ≤ (|A| / (k ^ 5 * S₀ ^ 2) + |B| / (k ^ 6 * S₀ ^ 3)) / t ^ 3 := by
  have ht0 : 0 < t := lt_of_lt_of_le hS₀ ht
  have hkt : 0 < k * t := mul_pos hk ht0
  have hR0 : 0 < R := lt_of_lt_of_le hkt hR
  have h5 : |A / R ^ 5| ≤ |A| / (k ^ 5 * S₀ ^ 2) / t ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hR0 5)]
    calc |A| / R ^ 5 ≤ |A| / (k * t) ^ 5 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (pow_le_pow_left₀ hkt.le hR 5)
      _ = |A| / (k ^ 5 * t ^ 2 * t ^ 3) := by ring
      _ ≤ |A| / (k ^ 5 * S₀ ^ 2 * t ^ 3) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by gcongr)
      _ = |A| / (k ^ 5 * S₀ ^ 2) / t ^ 3 := by ring
  have h6 : |B / R ^ 6| ≤ |B| / (k ^ 6 * S₀ ^ 3) / t ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hR0 6)]
    calc |B| / R ^ 6 ≤ |B| / (k * t) ^ 6 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (pow_le_pow_left₀ hkt.le hR 6)
      _ = |B| / (k ^ 6 * t ^ 3 * t ^ 3) := by ring
      _ ≤ |B| / (k ^ 6 * S₀ ^ 3 * t ^ 3) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by gcongr)
      _ = |B| / (k ^ 6 * S₀ ^ 3) / t ^ 3 := by ring
  calc |A / R ^ 5 + B / R ^ 6| ≤ |A / R ^ 5| + |B / R ^ 6| := abs_add_le _ _
    _ ≤ |A| / (k ^ 5 * S₀ ^ 2) / t ^ 3 + |B| / (k ^ 6 * S₀ ^ 3) / t ^ 3 := add_le_add h5 h6
    _ = (|A| / (k ^ 5 * S₀ ^ 2) + |B| / (k ^ 6 * S₀ ^ 3)) / t ^ 3 := by ring

end

end NullPenrose.Uniformization
