module

public import NullPenrose.CoframeTransport
public import NullPenrose.FiniteInequality

/-!
# Per-ray derivations of `prop:first`, `prop:green`, `eq:crossG` and the improper Picone limit

* **The radial integration by parts of `prop:first` (general impact).** Along any comparison ray,
  for a coframe with `det E = r²`, `det E' = r'² - σ² r²` and focusing `r'' = -(σ² + j) r`
  (equivalently `cof E : E'' = -2 j det E`, `eq:twist`), the polynomial integrand
  `-f det E' + (f''/2) det E` is `-B' - f j r²` with `B = f r r' - f' r²/2` (`radial_ibp`). The
  boundary expression has `B(0) = -r_i²/(2a)` and `B(S) = S + u - 3a/2 + o(1)` under the end
  asymptotics of `eq:optend` (`radB_zero`, `radB_sub_tendsto`).
* **Picone on a piece with a jumping source.** `picone_integrated_Ioo` integrates the Picone total
  derivative on `[s₀, s₁]` with `r''` required only on the open interval, so that the matter
  density may jump at the break.
* **The general pointwise Picone integrand.** For any shear ratio `μ`, `ϖ = 1 - |μ|²`,
  `Y₀ = √ϖ v̂`: the difference of the integrands of `𝒬(v̂)` and `𝒬(μv̂)` equals
  `|(𝔇 - g'/g)Y₀|² - σ²|Y₀|²` with `ω = Im(μ̄μ')/ϖ`, `σ = |μ'|/ϖ` (`picone_integrand_identity`).
* **A fully derived class: zero impact, shear-free inner region, appended tail.** For a
  `IsoCone` (per-ray focusing `r'' = -j r` on `(0, T)`, the appended tail `r = s + u` beyond the
  break, the dominant energy cone, and only the two fitting equations `⟨c⟩ = ⟨u⟩`, `M⁺ = ζ`),
  the per-ray Dirichlet data, `𝒫(E)` (as a limit), the Picone bulk and the energy `2𝓔_*`
  (`eq:flat`) are constructed, and **every** field of `CoframeTransport.FittedCone` — hence of
  `Squares.SquaresHyp` — is derived (`IsoCone.toFittedCone`, `IsoCone.squaresHyp`): `first`
  from `radial_ibp`, `green` from an exact derivative, `cross` from the integration by parts of
  `eq:crossG` and `fit_mean`, and `picone` from the improper two-piece Picone identity with its far
  flux `(c - u + a/2)|ζ|²`.
* **A strict witness.** `exists_isoCone_strict` is a focusing cone (`j = 1/r` on `[0, 1]`,
  `r_i = 1/2`, `u = 1`) with `a∘ = 1/2 < 1 = 2𝓔_*`, for which `eq:squares` holds with every term
  derived.
-/

@[expose] public section

namespace NullPenrose.PerRayDerivations

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild

/-! ## 1. The radial integration by parts of `prop:first` -/

section RadialFirst

open NullPenrose.Picone (F F1 F2)

variable {a d : ℝ} {R r r₁ r₂ σ2 j : ℝ → ℝ}

/-- The boundary expression `B = [f (det E)' - f' det E]/2 = f r r' - f' r²/2`. -/
def radB (a d : ℝ) (R r r₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  F a R s * r s * r₁ s - F1 a d R s * r s ^ 2 / 2

/-- The radial integrand of `𝒫(E)` without the comparison one-form,
`-f det E' + (f''/2) det E`, with `det E = r²` and `det E' = r'² - σ² r²`. -/
def radI (a d : ℝ) (R r r₁ σ2 : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(F a R s * (r₁ s ^ 2 - σ2 s * r s ^ 2)) + F2 a d R s / 2 * r s ^ 2

/-- `B' = -(-f det E' + (f''/2) det E) - f j r²` under focusing `r'' = -(σ² + j) r`. -/
theorem hasDerivAt_radB (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) {s : ℝ}
    (hge : a ≤ R s) (hR : HasDerivAt R (D a d (R s)) s) (hr : HasDerivAt r (r₁ s) s)
    (hr1 : HasDerivAt r₁ (r₂ s) s) (hfoc : r₂ s = (-σ2 s - j s) * r s) :
    HasDerivAt (radB a d R r r₁) (-radI a d R r r₁ σ2 s - F a R s * j s * r s ^ 2) s := by
  have hF := hasDerivAt_f_at (d := d) ha hge hR
  have hF1 := hasDerivAt_f'_U_at ha hd0 hd hge hR
  have h := ((hF.mul hr).mul hr1).sub ((hF1.mul (hr.pow 2)).div_const 2)
  unfold radB radI
  convert h using 1
  · funext t; simp [F, F1]
  · simp only [F, F2, Pi.pow_apply, Pi.mul_apply]
    rw [hfoc]
    push_cast
    ring

lemma continuousAt_F_ray (ha : 0 < a) {s : ℝ} (hge : a ≤ R s)
    (hR : HasDerivAt R (D a d (R s)) s) : ContinuousAt (F a R) s :=
  (hasDerivAt_f_at (d := d) ha hge hR).continuousAt

lemma continuousAt_F1_ray (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) {s : ℝ} (hge : a ≤ R s)
    (hR : HasDerivAt R (D a d (R s)) s) : ContinuousAt (F1 a d R) s :=
  (hasDerivAt_f'_U_at ha hd0 hd hge hR).continuousAt

/-- **The radial integration by parts of `prop:first` on one smooth piece.** On `[s₀, s₁]`, with
`r` differentiable up to the endpoints, `r'` continuous there and focusing on the open interval,
`∫ (-f det E' + (f''/2) det E) = -[B]_{s₀}^{s₁} - ∫ f j r²`. -/
theorem radial_ibp (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    (hge : ∀ s ∈ Icc s₀ s₁, a ≤ R s) (hR : ∀ s ∈ Icc s₀ s₁, HasDerivAt R (D a d (R s)) s)
    (hr : ∀ s ∈ Icc s₀ s₁, HasDerivAt r (r₁ s) s) (hr1c : ContinuousOn r₁ (Icc s₀ s₁))
    (hr1 : ∀ s ∈ Ioo s₀ s₁, HasDerivAt r₁ (r₂ s) s)
    (hfoc : ∀ s ∈ Ioo s₀ s₁, r₂ s = (-σ2 s - j s) * r s)
    (hI : IntervalIntegrable (radI a d R r r₁ σ2) volume s₀ s₁)
    (hJ : IntervalIntegrable (fun s => F a R s * j s * r s ^ 2) volume s₀ s₁) :
    ∫ s in s₀..s₁, radI a d R r r₁ σ2 s =
      -(radB a d R r r₁ s₁ - radB a d R r r₁ s₀) -
        ∫ s in s₀..s₁, F a R s * j s * r s ^ 2 := by
  have hcont : ContinuousOn (radB a d R r r₁) (Icc s₀ s₁) := by
    intro s hs
    have h1 := continuousAt_F_ray (d := d) ha (hge s hs) (hR s hs)
    have h2 := continuousAt_F1_ray ha hd0 hd (hge s hs) (hR s hs)
    have h3 := (hr s hs).continuousAt
    unfold radB
    exact (((h1.mul h3).continuousWithinAt).mul (hr1c s hs)).sub
      (((h2.mul (h3.pow 2)).div_const 2).continuousWithinAt)
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hle hcont
    (fun s hs => hasDerivAt_radB ha hd0 hd (hge s (Ioo_subset_Icc_self hs))
      (hR s (Ioo_subset_Icc_self hs)) (hr s (Ioo_subset_Icc_self hs)) (hr1 s hs) (hfoc s hs))
    (hI.neg.sub hJ)
  rw [intervalIntegral.integral_sub (f := fun s => -radI a d R r r₁ σ2 s)
    (g := fun s => F a R s * j s * r s ^ 2) hI.neg hJ, intervalIntegral.integral_neg] at hFTC
  linarith

/-- At the vertex `R(0) = a`: `f(0) = 0` and `f'(0) = 1/a`, so `B(0) = -r_i²/(2a)`. -/
theorem radB_zero (ha : 0 < a) (hR0 : R 0 = a) : radB a d R r r₁ 0 = -(r 0 ^ 2 / (2 * a)) := by
  have hD : D a d a = 1 := by
    unfold D Q f; simp [div_self ha.ne']
  unfold radB F F1 k g
  rw [hR0, hD]
  unfold f
  field_simp
  ring

/-- **The far end of `prop:first`.** If `R(s) - s → c`, `r(s) - s → u` and `s (r'(s) - 1) → 0`
(the asymptotics of `eq:optend`), then `B(S) - S → u - 3a/2`. -/
theorem radB_sub_tendsto {c u : ℝ}
    (hRc : Tendsto (fun s => R s - s) atTop (𝓝 c)) (hru : Tendsto (fun s => r s - s) atTop (𝓝 u))
    (hr1 : Tendsto (fun s => s * (r₁ s - 1)) atTop (𝓝 0)) :
    Tendsto (fun S => radB a d R r r₁ S - S) atTop (𝓝 (u - 3 * a / 2)) := by
  have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero
  -- `X/s → 1` whenever `X - s` converges
  have ratio : ∀ {X : ℝ → ℝ} {p : ℝ}, Tendsto (fun s => X s - s) atTop (𝓝 p) →
      Tendsto (fun s => X s / s) atTop (𝓝 1) := fun {X p} hX => by
    have := (hX.mul hinv).const_add 1
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp; ring
  have hRs := ratio hRc
  have hrs := ratio hru
  have hR_top : Tendsto R atTop atTop := by
    have : Tendsto (fun s => (R s - s) + s) atTop atTop :=
      tendsto_atTop_add_left_of_le' _ (c - 1)
        ((hRc.eventually (lt_mem_nhds (show c - 1 < c by linarith))).mono fun _ h => h.le)
        tendsto_id
    simpa using this
  have hr1' : Tendsto (fun s => r₁ s - 1) atTop (𝓝 0) := by
    have := hr1.mul hinv
    simp only [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp
  have hr1one : Tendsto r₁ atTop (𝓝 1) := by
    have := hr1'.const_add 1
    simp only [add_zero] at this
    refine this.congr' (Eventually.of_forall fun s => ?_)
    ring
  have hRinv : Tendsto (fun s => a / R s) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hR_top).const_mul a
    simpa [div_eq_mul_inv] using this
  -- `D(R) → 1`
  have hD : Tendsto (fun s => D a d (R s)) atTop (𝓝 1) := by
    have hQ : Tendsto (fun s => Q a d (R s)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun s => (1 - a / R s) * d ^ 2 * (1 / R s) ^ 2) atTop (𝓝 0) := by
        have := ((hRinv.const_sub 1).mul_const (d ^ 2)).mul
          ((tendsto_inv_atTop_zero.comp hR_top).pow 2)
        simpa using this
      have := h1.const_sub 1
      simp only [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [hR_top.eventually (eventually_gt_atTop 0)] with s hs
      unfold Q f; field_simp
    have := (Real.continuous_sqrt.tendsto 1).comp hQ
    simp only [Real.sqrt_one] at this
    exact this
  -- assemble `B - S = (r - s) + r(r' - 1) - a (r/R) r' - (a/2) D (r/R)²`
  have hrR : Tendsto (fun s => r s / R s) atTop (𝓝 1) := by
    have := hrs.div hRs one_ne_zero
    simp only [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hR_top.eventually (eventually_gt_atTop 0)]
      with s hs hRp
    simp only [Pi.div_apply]
    field_simp
  have hmain : Tendsto (fun s => (r s - s) + r s / s * (s * (r₁ s - 1)) -
      a * (r s / R s) * r₁ s - a / 2 * D a d (R s) * (r s / R s) ^ 2) atTop
      (𝓝 (u + 1 * 0 - a * 1 * 1 - a / 2 * 1 * 1 ^ 2)) :=
    ((hru.add (hrs.mul hr1)).sub ((hrR.const_mul a).mul hr1one)).sub
      (((hD.const_mul (a / 2)).mul (hrR.pow 2)))
  have e : u + 1 * 0 - a * 1 * 1 - a / 2 * 1 * 1 ^ 2 = u - 3 * a / 2 := by ring
  rw [e] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hR_top.eventually (eventually_gt_atTop 0)] with s hs hRp
  unfold radB F F1 f k g
  field_simp
  ring

end RadialFirst

/-! ## 2. The Picone identity on a piece whose source jumps at the break -/

section PiconeIoo

open NullPenrose.Picone

variable {a d : ℝ} {R r r₁ r₂ : ℝ → ℝ}

/-- Continuity of the Picone flux `δ |Y₀|²/f` on a closed piece where `f > 0`. -/
theorem continuousOn_flux (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) {s₀ s₁ : ℝ}
    {Y Y' : ℝ → ℂ}
    (hge : ∀ s ∈ Icc s₀ s₁, a ≤ R s) (hR : ∀ s ∈ Icc s₀ s₁, HasDerivAt R (D a d (R s)) s)
    (hr0 : ∀ s ∈ Icc s₀ s₁, HasDerivAt r (r₁ s) s) (hr1c : ContinuousOn r₁ (Icc s₀ s₁))
    (hf : ∀ s ∈ Icc s₀ s₁, 0 < F a R s) (hrs : ∀ s ∈ Icc s₀ s₁, 0 < r s)
    (hY : ∀ s ∈ Icc s₀ s₁, HasDerivAt Y (Y' s) s) :
    ContinuousOn (flux a d R r r₁ Y) (Icc s₀ s₁) := by
  intro s hs
  have hF := (hasDerivAt_f_at (d := d) ha (hge s hs) (hR s hs)).continuousAt
  have hF1 := (hasDerivAt_f'_U_at ha hd0 hd (hge s hs) (hR s hs)).continuousAt
  have hG := (hasDerivAt_g_at ha hd0 hd (hge s hs) (hR s hs)).continuousAt
  have hG1 := (hasDerivAt_g'_at (d := d) ha (hge s hs) (hR s hs)).continuousAt
  have hGp := G_pos_at ha hd0 hd (hge s hs)
  have hr := (hr0 s hs).continuousAt
  have hYc := (hY s hs).continuousAt
  have hfs := hf s hs
  have hδ : ContinuousWithinAt (δ a d R r r₁) (Icc s₀ s₁) s := by
    unfold δ F1 F G1 G
    refine ((hr1c s hs).div hr.continuousWithinAt (hrs s hs).ne').add
      ((hF1.div (hF.const_mul 2) (by have : 0 < f a (R s) := hfs; positivity)).continuousWithinAt)
      |>.sub ?_
    exact (hG1.div hG hGp.ne').continuousWithinAt
  unfold flux
  exact (hδ.div hF.continuousWithinAt hfs.ne').mul
    (Complex.continuous_normSq.continuousAt.comp hYc).continuousWithinAt

/-- **The integrated Picone identity on a piece with a jumping source.** As
`Picone.picone_integrated`, but `r''` (hence the focusing source `σ² + j`) is required only on the
open interval, while `r'` is continuous up to the endpoints. -/
theorem picone_integrated_Ioo (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a)
    {σ2 j ω : ℝ → ℝ} {Y Y' : ℝ → ℂ} {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    (hge : ∀ s ∈ Icc s₀ s₁, a ≤ R s) (hR : ∀ s ∈ Icc s₀ s₁, HasDerivAt R (D a d (R s)) s)
    (hr0 : ∀ s ∈ Icc s₀ s₁, HasDerivAt r (r₁ s) s) (hr1c : ContinuousOn r₁ (Icc s₀ s₁))
    (hr1 : ∀ s ∈ Ioo s₀ s₁, HasDerivAt r₁ (r₂ s) s)
    (hf : ∀ s ∈ Icc s₀ s₁, 0 < F a R s) (hrs : ∀ s ∈ Icc s₀ s₁, 0 < r s)
    (hfocus : ∀ s ∈ Ioo s₀ s₁, r₂ s = (-σ2 s - j s) * r s)
    (hY : ∀ s ∈ Icc s₀ s₁, HasDerivAt Y (Y' s) s)
    (hL : IntervalIntegrable (lhs a d R σ2 ω Y Y') volume s₀ s₁)
    (hB : IntervalIntegrable (bulk a d R r r₁ j ω Y Y') volume s₀ s₁) :
    ∫ s in s₀..s₁, lhs a d R σ2 ω Y Y' s =
      (∫ s in s₀..s₁, bulk a d R r r₁ j ω Y Y' s) +
        (flux a d R r r₁ Y s₁ - flux a d R r r₁ Y s₀) := by
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hle
    (continuousOn_flux ha hd0 hd hge hR hr0 hr1c hf hrs hY)
    (fun s hs => picone_total_at ha hd0 hd (hge s (Ioo_subset_Icc_self hs))
      (hR s (Ioo_subset_Icc_self hs)) (hr0 s (Ioo_subset_Icc_self hs)) (hr1 s hs)
      (hf s (Ioo_subset_Icc_self hs)) (hrs s (Ioo_subset_Icc_self hs)) (hfocus s hs)
      (hY s (Ioo_subset_Icc_self hs)))
    (hL.sub hB)
  rw [intervalIntegral.integral_sub hL hB] at hFTC
  exact sub_eq_iff_eq_add'.mp hFTC

end PiconeIoo

/-! ## 3. The general pointwise Picone integrand (`thm:squares`, "the remaining endpoint") -/

section Integrand

open Complex

/-- **The difference of the integrands of `𝒬(v̂)` and `𝒬(μv̂)`.** For a shear ratio `μ` with
`ϖ = 1 - |μ|² = S² > 0` (so `ϖ' = -2 Re(μ̄μ')`), put `Y₀ = S v̂`, `Y₀' = S v̂' + (ϖ'/(2S)) v̂`,
`ω = Im(μ̄μ')/ϖ` and `σ² = |μ'|²/ϖ²` (`eq:slots`). With `γ = g'/g`:
`|v̂' - γ v̂|² - |(μv̂)' - γ μv̂|² = |(𝔇 - γ)Y₀|² - σ²|Y₀|²`, where `𝔇 = ∂_s - iω`. -/
theorem picone_integrand_identity (v v' μ μ' : ℂ) (γ S : ℝ) (hS : 0 < S)
    (hSS : S ^ 2 = 1 - normSq μ) :
    normSq (v' - γ * v) - normSq (μ' * v + μ * v' - γ * (μ * v)) =
      normSq (((S : ℂ) * v' + ((-2 * ((starRingEnd ℂ) μ * μ').re / (2 * S) : ℝ) : ℂ) * v) -
        I * ((((starRingEnd ℂ) μ * μ').im / S ^ 2 : ℝ) : ℂ) * ((S : ℂ) * v) -
        γ * ((S : ℂ) * v)) -
      normSq μ' / (S ^ 2) ^ 2 * normSq ((S : ℂ) * v) := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, v' = w + γ * v := ⟨v' - γ * v, by ring⟩
  subst hw
  set c := (starRingEnd ℂ) μ * μ' with hc
  have hS0 : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hvec : ((S : ℂ) * (w + γ * v) + ((-2 * c.re / (2 * S) : ℝ) : ℂ) * v) -
      I * (((c.im / S ^ 2 : ℝ)) : ℂ) * ((S : ℂ) * v) - γ * ((S : ℂ) * v) =
      (S : ℂ) * w - c / (S : ℂ) * v := by
    have hcre : (c : ℂ) = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
    conv_rhs => rw [hcre]
    push_cast
    field_simp
    ring_nf
  have hlhs : μ' * v + μ * (w + γ * v) - γ * (μ * v) = μ' * v + μ * w := by ring
  have hw' : w + (γ : ℂ) * v - γ * v = w := by ring
  rw [hvec, hlhs, hw', Complex.normSq_sub ((S : ℂ) * w) (c / (S : ℂ) * v),
    Complex.normSq_add (μ' * v) (μ * w)]
  have e1 : normSq ((S : ℂ) * w) = S ^ 2 * normSq w := by
    rw [normSq_mul, normSq_ofReal]; ring
  have e2 : normSq (c / (S : ℂ) * v) = normSq μ * normSq μ' * normSq v / S ^ 2 := by
    rw [normSq_mul, normSq_div, normSq_ofReal, hc, normSq_mul, Complex.normSq_conj]
    field_simp
  have e3 : ((S : ℂ) * w * (starRingEnd ℂ) (c / (S : ℂ) * v)).re =
      (w * (starRingEnd ℂ) (c * v)).re := by
    rw [map_mul, map_mul, map_div₀, Complex.conj_ofReal, map_mul]
    field_simp
  have e4 : (μ' * v * (starRingEnd ℂ) (μ * w)).re = (w * (starRingEnd ℂ) (c * v)).re := by
    rw [hc, ← Complex.conj_re]
    congr 1
    simp only [map_mul, Complex.conj_conj]
    ring
  have e5 : normSq ((S : ℂ) * v) = S ^ 2 * normSq v := by
    rw [normSq_mul, normSq_ofReal]; ring
  have e6 : normSq (μ' * v) = normSq μ' * normSq v := normSq_mul _ _
  have e7 : normSq (μ * w) = normSq μ * normSq w := normSq_mul _ _
  rw [e1, e2, e3, e4, e5, e6, e7]
  have hμ : normSq μ = 1 - S ^ 2 := by linarith
  rw [hμ]
  field_simp
  ring

/-- `ϖ = 1 - |μ|²` has derivative `-2 Re(μ̄μ')`, and `Y₀ = √ϖ v̂` has the derivative used in
`picone_integrand_identity`. -/
theorem hasDerivAt_Y0 {μ v : ℝ → ℂ} {μ' v' : ℂ} {s : ℝ} (hμ : HasDerivAt μ μ' s)
    (hv : HasDerivAt v v' s) (hlt : normSq (μ s) < 1) :
    HasDerivAt (fun t => ((Real.sqrt (1 - normSq (μ t)) : ℝ) : ℂ) * v t)
      (((Real.sqrt (1 - normSq (μ s)) : ℝ) : ℂ) * v' +
        ((-2 * ((starRingEnd ℂ) (μ s) * μ').re / (2 * Real.sqrt (1 - normSq (μ s))) : ℝ) : ℂ) *
          v s) s := by
  have hϖ : HasDerivAt (fun t => 1 - normSq (μ t)) (-2 * ((starRingEnd ℂ) (μ s) * μ').re) s := by
    have := (NullPenrose.Picone.hasDerivAt_normSq hμ).const_sub 1
    convert this using 1; ring
  have hsq := (hϖ.sqrt (by linarith)).ofReal_comp
  have := hsq.mul hv
  convert this using 1
  push_cast
  ring

end Integrand

/-! ## 4. The zero-impact comparison ray `R = s + a` -/

section ZeroImpact

open NullPenrose.Picone (F F1 F2 G G1)

variable {a : ℝ}

/-- The comparison ray at zero impact. -/
def R0 (a : ℝ) (s : ℝ) : ℝ := s + a

lemma D_zero (a R : ℝ) : D a 0 R = 1 := by
  unfold D Q; simp

lemma isRay_R0 (ha : 0 < a) : IsRay a 0 (R0 a) where
  ha := ha
  hd0 := le_rfl
  hd := dc_pos ha
  hge s hs := by unfold R0; linarith
  hderiv s _ := by
    rw [D_zero]; exact (hasDerivAt_id s).add_const a

lemma R0_ge {s : ℝ} (hs : 0 ≤ s) : a ≤ R0 a s := by unfold R0; linarith

lemma R0_deriv (a s : ℝ) : HasDerivAt (R0 a) (D a 0 (R0 a s)) s := by
  rw [D_zero]; exact (hasDerivAt_id s).add_const a

lemma F_R0 (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) : F a (R0 a) s = s / (s + a) := by
  have : s + a ≠ 0 := by linarith
  unfold F R0 f; field_simp; ring

lemma F1_R0 (a s : ℝ) : F1 a 0 (R0 a) s = a / (s + a) ^ 2 := by
  unfold F1 k g R0; rw [D_zero]
  by_cases h : s + a = 0
  · simp [h]
  · field_simp

lemma F2_R0 (a s : ℝ) : F2 a 0 (R0 a) s = -2 * a / (s + a) ^ 3 := by
  unfold F2 U k lam R0; simp only [f]
  by_cases h : s + a = 0
  · simp [h]
  · field_simp; ring

lemma G_R0 (a s : ℝ) : G a 0 (R0 a) s = s + a := by
  unfold G g R0; rw [D_zero, mul_one]

lemma G1_R0 (a s : ℝ) : G1 a 0 (R0 a) s = 1 := by
  unfold G1; simp

lemma F_R0_pos (ha : 0 < a) {s : ℝ} (hs : 0 < s) : 0 < F a (R0 a) s := by
  rw [F_R0 ha hs.le]; have : 0 < s + a := by linarith
  positivity

/-- `L(a, 0) = ∫_0^∞ s/(s+a)³ ds = 1/(2a)`, with integrability. -/
lemma integral_kernel_zero (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => s / (s + a) ^ 3) (Ioi 0) ∧
      ∫ s in Ioi (0:ℝ), s / (s + a) ^ 3 = 1 / (2 * a) := by
  have h0 := FiniteInequality.integral_Ioi_shift_inv_pow 0 (T := 0) (u := a) (by linarith)
  have h1 := FiniteInequality.integral_Ioi_shift_inv_pow 1 (T := 0) (u := a) (by linarith)
  have hpt : ∀ s ∈ Ioi (0:ℝ), s / (s + a) ^ 3 =
      1 / (s + a) ^ (0 + 2) - a * (1 / (s + a) ^ (1 + 2)) := fun s hs => by
    have : (s + a) ≠ 0 := by have : (0:ℝ) < s := hs; linarith
    field_simp; ring
  have hint := h0.1.sub (h1.1.const_mul a)
  refine ⟨hint.congr_fun (fun s hs => (hpt s hs).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub h0.1 (h1.1.const_mul a),
    MeasureTheory.integral_const_mul, h0.2, h1.2]
  push_cast; field_simp; ring

lemma integrableOn_inv_sq (ha : 0 < a) : IntegrableOn (fun s : ℝ => 1 / (s + a) ^ 2) (Ioi 0) :=
  (FiniteInequality.integral_Ioi_shift_inv_pow 0 (T := 0) (u := a) (by linarith)).1

/-- A function bounded by `B/(s+a)²` and a.e.-measurable on `(0, ∞)` is integrable there. -/
lemma integrableOn_of_le_inv_sq (ha : 0 < a) {φ : ℝ → ℝ} {B : ℝ}
    (hm : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hb : ∀ s ∈ Ioi (0:ℝ), |φ s| ≤ B * (1 / (s + a) ^ 2)) : IntegrableOn φ (Ioi 0) := by
  refine ((integrableOn_inv_sq ha).const_mul B).mono' hm ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
    rw [Real.norm_eq_abs]; exact hb s hs

/-- `s(s+u)/(s+a)² → 1`. -/
lemma tendsto_ratio_sq (u a : ℝ) :
    Tendsto (fun s : ℝ => s * (s + u) / (s + a) ^ 2) atTop (𝓝 1) := by
  have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero
  have h := (((hinv.const_mul u).const_add 1).div
    (((hinv.const_mul a).const_add 1).pow 2) (by norm_num))
  simp only [mul_zero, add_zero, one_pow, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-a)] with s hs hsa
  have : s + a ≠ 0 := by linarith
  simp only [Pi.div_apply]
  field_simp

end ZeroImpact

/-! ## 5. One generator of a zero-impact shear-free datum with its appended tail -/

/-- Integrability on `(0, ∞)` of a function that is continuous and bounded on `(0, T]` and vanishes
beyond `T`. -/
lemma integrableOn_Ioi_of_Ioc {φ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hc : ContinuousOn φ (Ioc 0 T))
    {M : ℝ} (hb : ∀ s ∈ Ioc 0 T, |φ s| ≤ M) (hz : ∀ s, T < s → φ s = 0) :
    IntegrableOn φ (Ioi 0) := by
  have h1 : IntegrableOn φ (Ioc 0 T) :=
    IntegrableOn.of_bound (by simp) (hc.aestronglyMeasurable measurableSet_Ioc) M
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => by
        rw [Real.norm_eq_abs]; exact hb s hs)
  have h2 : IntegrableOn φ (Ioi T) :=
    integrableOn_zero.congr_fun (fun s hs => (hz s hs).symm) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hT]
  exact h1.union h2

lemma s_div_cube_le {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) : s / (s + a) ^ 3 ≤ 1 / (s + a) ^ 2 := by
  have hsa : 0 < s + a := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hsa 2]

/-- One generator of a zero-impact, shear-free one-break datum (`def:class` with `E = r Id`)
continued by the appended tail of Section `sec:obs`: focusing `r'' = -j r` on `(0, T)` with `r'`
continuous through the break, and `r = s + u`, `j = 0` beyond it. -/
structure IsoRay where
  T : ℝ
  hT : 0 < T
  u : ℝ
  r : ℝ → ℝ
  r₁ : ℝ → ℝ
  j : ℝ → ℝ
  hr : ∀ s, 0 ≤ s → HasDerivAt r (r₁ s) s
  hr₁c : ContinuousOn r₁ (Ici 0)
  /-- focusing `eq:focus` with `σ = 0` -/
  hfocus : ∀ s ∈ Ioo 0 T, HasDerivAt r₁ (-(j s * r s)) s
  hjc : ContinuousOn j (Icc 0 T)
  /-- null energy `j ≥ 0` (`eq:cone`) -/
  hj0 : ∀ s, 0 ≤ j s
  hjtail : ∀ s, T < s → j s = 0
  /-- the appended tail `r = s + u` (`eq:tail`) -/
  htail : ∀ s, T ≤ s → r s = s + u
  hpos : ∀ s, 0 ≤ s → 0 < r s

namespace IsoRay

variable (X : IsoRay) {a : ℝ}

lemma continuousOn_r : ContinuousOn X.r (Ici 0) := fun s hs =>
  (X.hr s hs).continuousAt.continuousWithinAt

/-- `r' = 1` on the tail, including at the break. -/
lemma r₁_tail {s : ℝ} (hs : X.T ≤ s) : X.r₁ s = 1 := by
  have hs0 : 0 ≤ s := le_trans X.hT.le hs
  have h1 : HasDerivWithinAt X.r 1 (Ici s) s := by
    have : HasDerivWithinAt (fun t => t + X.u) 1 (Ici s) s :=
      ((hasDerivAt_id s).add_const X.u).hasDerivWithinAt
    exact this.congr (fun t ht => X.htail t (le_trans hs ht)) (X.htail s hs)
  exact (uniqueDiffWithinAt_Ici s).eq_deriv _ (X.hr s hs0).hasDerivWithinAt h1

lemma ru_pos : 0 < X.T + X.u := by
  have := X.hpos X.T X.hT.le; rwa [X.htail X.T le_rfl] at this

lemma exists_bound_r₁ : ∃ B, ∀ s, 0 ≤ s → |X.r₁ s| ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (X.hr₁c.mono (Icc_subset_Ici_self : Icc 0 X.T ⊆ Ici 0))
  refine ⟨max M 1, fun s hs => ?_⟩
  rcases le_or_gt s X.T with h | h
  · exact le_trans (by simpa using hM s ⟨hs, h⟩) (le_max_left _ _)
  · rw [X.r₁_tail h.le]; simp

lemma exists_bound_r (ha : 0 < a) : ∃ K, 0 ≤ K ∧ ∀ s, 0 ≤ s → |X.r s| ≤ K * (s + a) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (X.continuousOn_r.mono (Icc_subset_Ici_self : Icc 0 X.T ⊆ Ici 0))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, X.hT.le⟩)
  refine ⟨(M + |X.u|) / a + 1, by positivity, fun s hs => ?_⟩
  have hsa : 0 < s + a := by linarith
  have key : M + |X.u| + s ≤ ((M + |X.u|) / a + 1) * (s + a) := by
    have : (M + |X.u|) ≤ (M + |X.u|) / a * (s + a) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith [abs_nonneg X.u]
    nlinarith
  rcases le_or_gt s X.T with h | h
  · have := hM s ⟨hs, h⟩
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg X.u]
  · rw [X.htail s h.le]
    have : |s + X.u| ≤ s + |X.u| := by
      rw [abs_le]; constructor <;> linarith [abs_nonneg X.u, neg_abs_le X.u, le_abs_self X.u]
    nlinarith

lemma exists_lower_r : ∃ m, 0 < m ∧ ∀ s, 0 ≤ s → m ≤ X.r s := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, X.hT.le⟩
    (X.continuousOn_r.mono (Icc_subset_Ici_self : Icc 0 X.T ⊆ Ici 0))
  refine ⟨X.r x, X.hpos x hx.1, fun s hs => ?_⟩
  rcases le_or_gt s X.T with h | h
  · exact hmin ⟨hs, h⟩
  · have h1 : X.r x ≤ X.r X.T := hmin ⟨X.hT.le, le_rfl⟩
    rw [X.htail s h.le]; rw [X.htail X.T le_rfl] at h1; linarith

lemma exists_bound_j : ∃ B, ∀ s, 0 ≤ s → X.j s ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn X.hjc
  refine ⟨max M 0, fun s hs => ?_⟩
  rcases le_or_gt s X.T with h | h
  · exact le_trans (le_trans (le_abs_self _) (by simpa using hM s ⟨hs, h⟩)) (le_max_left _ _)
  · rw [X.hjtail s h]; exact le_max_right _ _

/-! ### The moment `𝒯` and the explicit Dirichlet primitive -/

/-- The moment density `k E = a r/(s+a)³` at zero impact (`E = r Id`). -/
def kr (a s : ℝ) : ℝ := a * X.r s / (s + a) ^ 3

/-- `𝒯 = ∫_0^∞ k r` (`eq:M` at zero impact; `𝒯 = 𝒯⁺ Id`). -/
def Tmom (a : ℝ) : ℝ := ∫ s in Ioi (0:ℝ), X.kr a s

/-- `I(s) = ∫_0^s k r`. -/
def Imom (a s : ℝ) : ℝ := ∫ t in (0:ℝ)..s, X.kr a t

/-- The flux variable `Ψ = g r' - g' r = (s+a) r' - r` (`Green.flux` at zero impact). -/
def Ψ (a s : ℝ) : ℝ := (s + a) * X.r₁ s - X.r s

/-- `v̂/g = I - s r/(s+a)²` (the fitted test quotient). -/
def q (a s : ℝ) : ℝ := X.Imom a s - s * X.r s / (s + a) ^ 2

/-- The Dirichlet quotient `v/g = -V/g = q - (𝒯 - 1) s²/(s+a)²` of the primitive
`V = f r - g I + C g l`, `C = (𝒯 - 1)/L` (`eq:primitive`, `eq:Vx`). -/
def vg (a s : ℝ) : ℝ := X.q a s - (X.Tmom a - 1) * (s ^ 2 / (s + a) ^ 2)

/-- `(v/g)' = -(f/g²)(Ψ + C)` with `C = 2a(𝒯 - 1)`. -/
def wv (a s : ℝ) : ℝ := -(s / (s + a) ^ 3 * (X.Ψ a s + 2 * a * (X.Tmom a - 1)))

lemma continuousOn_kr (ha : 0 < a) : ContinuousOn (X.kr a) (Ici 0) := fun s hs => by
  have : (0:ℝ) < s + a := by have : (0:ℝ) ≤ s := hs; linarith
  exact ((continuousAt_const.mul (X.hr s hs).continuousAt).div
    (by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 3) s)
    (pow_pos this 3).ne').continuousWithinAt

lemma integrableOn_kr (ha : 0 < a) : IntegrableOn (X.kr a) (Ioi 0) := by
  obtain ⟨K, hK0, hK⟩ := X.exists_bound_r ha
  refine integrableOn_of_le_inv_sq ha (B := a * K)
    (((X.continuousOn_kr ha).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    fun s hs => ?_
  have hs0 : (0:ℝ) ≤ s := le_of_lt hs
  have hsa : 0 < s + a := by linarith
  have hr := hK s hs0
  unfold kr
  rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by positivity : (0:ℝ) < (s + a) ^ 3),
    div_le_iff₀ (by positivity)]
  have : a * K * (1 / (s + a) ^ 2) * (s + a) ^ 3 = a * (K * (s + a)) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hr ha.le

lemma intervalIntegrable_kr (ha : 0 < a) {S : ℝ} (hS : 0 ≤ S) :
    IntervalIntegrable (X.kr a) volume 0 S :=
  ((X.continuousOn_kr ha).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hS

lemma hasDerivAt_Imom (ha : 0 < a) {s : ℝ} (hs : 0 < s) : HasDerivAt (X.Imom a) (X.kr a s) s :=
  intervalIntegral.integral_hasDerivAt_right (X.intervalIntegrable_kr ha hs.le)
    (((X.continuousOn_kr ha).mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (((X.continuousOn_kr ha) s hs.le).continuousAt (Ici_mem_nhds hs))

lemma continuousOn_Imom (ha : 0 < a) {S : ℝ} (hS : 0 ≤ S) : ContinuousOn (X.Imom a) (Icc 0 S) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := X.kr a)
    (a := 0) (b := S) (by
      rw [uIcc_of_le hS]
      exact ((X.continuousOn_kr ha).mono Icc_subset_Ici_self).integrableOn_Icc)
  rwa [uIcc_of_le hS] at h

lemma Imom_zero : X.Imom a 0 = 0 := by simp [Imom]

lemma tendsto_Imom (ha : 0 < a) : Tendsto (X.Imom a) atTop (𝓝 (X.Tmom a)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (X.integrableOn_kr ha) tendsto_id

lemma Ψ_tail {s : ℝ} (hs : X.T ≤ s) : X.Ψ a s = a - X.u := by
  unfold Ψ; rw [X.r₁_tail hs, X.htail s hs]; ring

lemma continuousOn_Ψ : ContinuousOn (X.Ψ a) (Ici 0) :=
  ((continuousOn_id.add continuousOn_const).mul X.hr₁c).sub X.continuousOn_r

lemma exists_bound_Ψ : ∃ B, 0 ≤ B ∧ ∀ s, 0 ≤ s → |X.Ψ a s| ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((X.continuousOn_Ψ (a := a)).mono (Icc_subset_Ici_self : Icc 0 X.T ⊆ Ici 0))
  refine ⟨max (max M |a - X.u|) 0, le_max_right _ _, fun s hs => ?_⟩
  rcases le_or_gt s X.T with h | h
  · exact le_trans (by simpa using hM s ⟨hs, h⟩)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  · rw [X.Ψ_tail h.le]; exact le_trans (le_max_right _ _) (le_max_left _ _)

lemma hasDerivAt_q (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (X.q a) (-(s / (s + a) ^ 3 * X.Ψ a s)) s := by
  have hsa : s + a ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t => t * X.r t) (1 * X.r s + s * X.r₁ s) s :=
    (hasDerivAt_id s).mul (X.hr s hs.le)
  have h2 : HasDerivAt (fun t => (t + a) ^ 2) (2 * (s + a)) s := by
    have := ((hasDerivAt_id' s).add_const a).fun_pow 2
    convert this using 1; ring
  have h := (X.hasDerivAt_Imom ha hs).sub (h1.div h2 (pow_ne_zero 2 hsa))
  unfold q
  convert h using 1
  unfold kr Ψ
  field_simp
  ring

lemma continuousOn_q (ha : 0 < a) {S : ℝ} (hS : 0 ≤ S) : ContinuousOn (X.q a) (Icc 0 S) := by
  refine (X.continuousOn_Imom ha hS).sub ?_
  intro s hs
  have hsa : (0:ℝ) < s + a := by linarith [hs.1]
  exact ((continuousAt_id.mul (X.hr s hs.1).continuousAt).div
    (by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 2) s)
    (pow_pos hsa 2).ne').continuousWithinAt

lemma q_zero : X.q a 0 = 0 := by simp [q, X.Imom_zero]

lemma tendsto_q (ha : 0 < a) : Tendsto (X.q a) atTop (𝓝 (X.Tmom a - 1)) := by
  refine ((X.tendsto_Imom ha).sub (tendsto_ratio_sq X.u a)).congr' ?_
  filter_upwards [eventually_ge_atTop X.T] with s hs
  unfold q; rw [X.htail s hs]

/-- The quadratic vanishing `|v̂/g| ≤ C s²` at the vertex (`Y₀ = O(s²)` in `eq:far`). -/
lemma exists_bound_q (ha : 0 < a) : ∃ C, 0 ≤ C ∧ ∀ s, 0 ≤ s → |X.q a s| ≤ C * s ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := X.exists_bound_Ψ (a := a)
  refine ⟨B / a ^ 3, by positivity, fun s hs => ?_⟩
  rcases hs.lt_or_eq with hs' | hs'
  · have hcont : ContinuousOn (fun t => -(t / (t + a) ^ 3 * X.Ψ a t)) (Icc 0 s) := by
      intro t ht
      have hta : (0:ℝ) < t + a := by linarith [ht.1]
      exact (((continuousAt_id.div (by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 3) t)
        (pow_pos hta 3).ne').continuousWithinAt).mul
        ((X.continuousOn_Ψ (a := a)).mono Icc_subset_Ici_self t ht)).neg
    have hFTC := integral_eq_sub_of_hasDerivAt_of_le hs (X.continuousOn_q ha hs)
      (fun t ht => X.hasDerivAt_q ha ht.1) (hcont.intervalIntegrable_of_Icc hs)
    rw [X.q_zero, sub_zero] at hFTC
    rw [← hFTC]
    have hb : ∀ t ∈ Set.uIoc (0:ℝ) s, ‖-(t / (t + a) ^ 3 * X.Ψ a t)‖ ≤ B / a ^ 3 * s := by
      intro t ht
      rw [uIoc_of_le hs] at ht
      have ht0 : 0 < t := ht.1
      have hta : 0 < t + a := by linarith
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht0,
        abs_of_pos (by positivity : (0:ℝ) < (t + a) ^ 3)]
      have h1 : t / (t + a) ^ 3 ≤ s / a ^ 3 :=
        div_le_div₀ hs ht.2 (by positivity) (pow_le_pow_left₀ ha.le (by linarith) 3)
      calc t / (t + a) ^ 3 * |X.Ψ a t| ≤ s / a ^ 3 * B :=
            mul_le_mul h1 (hB t ht0.le) (abs_nonneg _) (by positivity)
        _ = B / a ^ 3 * s := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs'] at this
    calc _ ≤ B / a ^ 3 * s * s := this
      _ = B / a ^ 3 * s ^ 2 := by ring
  · subst hs'; simp [X.q_zero]

lemma hasDerivAt_vg (ha : 0 < a) {s : ℝ} (hs : 0 < s) : HasDerivAt (X.vg a) (X.wv a s) s := by
  have hsa : s + a ≠ 0 := by linarith
  have h2 : HasDerivAt (fun t => t ^ 2 / (t + a) ^ 2) (2 * a * s / (s + a) ^ 3) s := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have h3 : HasDerivAt (fun t => (t + a) ^ 2) (2 * (s + a)) s := by
      have := ((hasDerivAt_id' s).add_const a).fun_pow 2
      convert this using 1; ring
    convert h1.div h3 (pow_ne_zero 2 hsa) using 1
    field_simp; ring
  have h := (X.hasDerivAt_q ha hs).sub (h2.const_mul (X.Tmom a - 1))
  unfold vg wv
  convert h using 1
  field_simp
  ring

lemma vg_zero : X.vg a 0 = 0 := by simp [vg, X.q_zero]

lemma continuousOn_vg (ha : 0 < a) {S : ℝ} (hS : 0 ≤ S) : ContinuousOn (X.vg a) (Icc 0 S) := by
  refine (X.continuousOn_q ha hS).sub (continuousOn_const.mul ?_)
  intro s hs
  have hsa : (0:ℝ) < s + a := by linarith [hs.1]
  exact ((continuousAt_id.pow 2).div (by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 2) s)
    (pow_pos hsa 2).ne').continuousWithinAt

lemma tendsto_vg (ha : 0 < a) : Tendsto (X.vg a) atTop (𝓝 0) := by
  have h := (X.tendsto_q ha).sub ((tendsto_ratio_sq 0 a).const_mul (X.Tmom a - 1))
  simp only [mul_one, sub_self, add_zero] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  unfold vg; ring_nf

/-! ### The shifted test field `v̂ = v + ζ H₀` -/

/-- `v̂/g = v/g + ζ H₀/g` with `H₀/g = l/L = s²/(s+a)²`. -/
def pq (a ζ s : ℝ) : ℝ := X.vg a s + ζ * (s ^ 2 / (s + a) ^ 2)

/-- `(v̂/g)' = (v/g)' + ζ f/(g² L)`. -/
def pqd (a ζ s : ℝ) : ℝ := X.wv a s + ζ * (2 * a * s / (s + a) ^ 3)

/-- `v̂ = g (v̂/g)`. -/
def vh (a ζ s : ℝ) : ℝ := (s + a) * X.pq a ζ s

/-- `v̂'`. -/
def vh' (a ζ s : ℝ) : ℝ := X.pq a ζ s + (s + a) * X.pqd a ζ s

lemma pqd_eq (a ζ s : ℝ) :
    X.pqd a ζ s = -(s / (s + a) ^ 3 * (X.Ψ a s + 2 * a * (X.Tmom a - 1 - ζ))) := by
  unfold pqd wv; ring

lemma pq_eq (a ζ s : ℝ) :
    X.pq a ζ s = X.q a s - (X.Tmom a - 1 - ζ) * (s ^ 2 / (s + a) ^ 2) := by
  unfold pq vg; ring

lemma hasDerivAt_pq (ha : 0 < a) (ζ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (X.pq a ζ) (X.pqd a ζ s) s := by
  have hsa : s + a ≠ 0 := by linarith
  have h2 : HasDerivAt (fun t => t ^ 2 / (t + a) ^ 2) (2 * a * s / (s + a) ^ 3) s := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have h3 : HasDerivAt (fun t => (t + a) ^ 2) (2 * (s + a)) s := by
      have := ((hasDerivAt_id' s).add_const a).fun_pow 2
      convert this using 1; ring
    convert h1.div h3 (pow_ne_zero 2 hsa) using 1
    field_simp; ring
  exact (X.hasDerivAt_vg ha hs).add (h2.const_mul ζ)

lemma hasDerivAt_vh (ha : 0 < a) (ζ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (X.vh a ζ) (X.vh' a ζ s) s := by
  have := ((hasDerivAt_id' s).add_const a).mul (X.hasDerivAt_pq ha ζ hs)
  unfold vh vh'
  convert this using 1; ring

lemma continuousOn_pq (ha : 0 < a) (ζ : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    ContinuousOn (X.pq a ζ) (Icc 0 S) := by
  refine (X.continuousOn_vg ha hS).add (continuousOn_const.mul ?_)
  intro s hs
  have hsa : (0:ℝ) < s + a := by linarith [hs.1]
  exact ((continuousAt_id.pow 2).div (by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 2) s)
    (pow_pos hsa 2).ne').continuousWithinAt

lemma continuousOn_vh (ha : 0 < a) (ζ : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    ContinuousOn (X.vh a ζ) (Icc 0 S) :=
  (continuousOn_id.add continuousOn_const).mul (X.continuousOn_pq ha ζ hS)

lemma pq_zero (ζ : ℝ) : X.pq a ζ 0 = 0 := by simp [pq, X.vg_zero]

lemma tendsto_pq (ha : 0 < a) (ζ : ℝ) : Tendsto (X.pq a ζ) atTop (𝓝 ζ) := by
  have h := (X.tendsto_vg ha).add ((tendsto_ratio_sq 0 a).const_mul ζ)
  simp only [mul_one, zero_add] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  unfold pq; ring_nf

lemma exists_bound_pq (ha : 0 < a) (ζ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s, 0 ≤ s → |X.pq a ζ s| ≤ C * s ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := X.exists_bound_q ha
  refine ⟨C + |X.Tmom a - 1 - ζ| / a ^ 2, by positivity, fun s hs => ?_⟩
  have hsa : 0 < s + a := by linarith
  rw [X.pq_eq]
  have h1 : s ^ 2 / (s + a) ^ 2 ≤ s ^ 2 / a ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ ha.le (by linarith) 2)
  have hy : (0:ℝ) ≤ s ^ 2 / (s + a) ^ 2 := by positivity
  calc |X.q a s - (X.Tmom a - 1 - ζ) * (s ^ 2 / (s + a) ^ 2)|
      ≤ |X.q a s| + |(X.Tmom a - 1 - ζ) * (s ^ 2 / (s + a) ^ 2)| := abs_sub _ _
    _ = |X.q a s| + |X.Tmom a - 1 - ζ| * (s ^ 2 / (s + a) ^ 2) := by
        rw [abs_mul, abs_of_nonneg hy]
    _ ≤ C * s ^ 2 + |X.Tmom a - 1 - ζ| * (s ^ 2 / a ^ 2) :=
        add_le_add (hC s hs) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    _ = (C + |X.Tmom a - 1 - ζ| / a ^ 2) * s ^ 2 := by field_simp

lemma exists_bound_pqd (ha : 0 < a) (ζ : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ s, 0 ≤ s → |X.pqd a ζ s| ≤ B * (s / (s + a) ^ 3) := by
  obtain ⟨B, hB0, hB⟩ := X.exists_bound_Ψ (a := a)
  refine ⟨B + 2 * a * |X.Tmom a - 1 - ζ|, by positivity, fun s hs => ?_⟩
  have hsa : 0 < s + a := by linarith
  rw [X.pqd_eq, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ s / (s + a) ^ 3),
    mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc |X.Ψ a s + 2 * a * (X.Tmom a - 1 - ζ)| ≤ |X.Ψ a s| + |2 * a * (X.Tmom a - 1 - ζ)| :=
        abs_add_le _ _
    _ ≤ B + 2 * a * |X.Tmom a - 1 - ζ| := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * a)]
        linarith [hB s hs]

lemma continuousOn_pqd (ha : 0 < a) (ζ : ℝ) : ContinuousOn (X.pqd a ζ) (Ici 0) := by
  intro s hs
  have hs0 : (0:ℝ) ≤ s := hs
  have hsa : (0:ℝ) < s + a := by linarith
  rw [show X.pqd a ζ = fun t => -(t / (t + a) ^ 3 * (X.Ψ a t + 2 * a * (X.Tmom a - 1 - ζ)))
    from funext (X.pqd_eq a ζ)]
  exact (((continuousAt_id.div (by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 3) s)
    (pow_pos hsa 3).ne').continuousWithinAt).mul
    ((X.continuousOn_Ψ (a := a) s hs).add continuousWithinAt_const)).neg

/-! ### The per-ray Dirichlet data -/

/-- The weighted Dirichlet integrand `(g²/f)((v̂/g)')² = ((s+a)³/s)(v̂/g)'²` of `𝒬(v̂)`. -/
def Qint (a ζ s : ℝ) : ℝ := (s + a) ^ 3 / s * X.pqd a ζ s ^ 2

lemma Qint_bound (ha : 0 < a) (ζ : ℝ) :
    ∃ B, ∀ s ∈ Ioi (0:ℝ), |X.Qint a ζ s| ≤ B * (1 / (s + a) ^ 2) := by
  obtain ⟨B, hB0, hB⟩ := X.exists_bound_pqd ha ζ
  refine ⟨B ^ 2, fun s hs => ?_⟩
  have hs0 : (0:ℝ) < s := hs
  have hsa : 0 < s + a := by linarith
  have h1 := hB s hs0.le
  have h2 : X.pqd a ζ s ^ 2 ≤ (B * (s / (s + a) ^ 3)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  unfold Qint
  rw [abs_of_nonneg (by positivity)]
  calc (s + a) ^ 3 / s * X.pqd a ζ s ^ 2 ≤ (s + a) ^ 3 / s * (B * (s / (s + a) ^ 3)) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = B ^ 2 * (s / (s + a) ^ 3) := by field_simp
    _ ≤ B ^ 2 * (1 / (s + a) ^ 2) :=
        mul_le_mul_of_nonneg_left (s_div_cube_le ha hs0.le) (sq_nonneg _)

lemma continuousOn_Qint (ha : 0 < a) (ζ : ℝ) : ContinuousOn (X.Qint a ζ) (Ioi 0) := by
  intro s hs
  have hs0 : (0:ℝ) < s := hs
  exact ((by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 3) s).div continuousAt_id
    hs0.ne').continuousWithinAt.mul
    (((X.continuousOn_pqd ha ζ).mono Ioi_subset_Ici_self s hs).pow 2)

lemma integrableOn_Qint (ha : 0 < a) (ζ : ℝ) : IntegrableOn (X.Qint a ζ) (Ioi 0) := by
  obtain ⟨B, hB⟩ := X.Qint_bound ha ζ
  exact integrableOn_of_le_inv_sq ha
    ((X.continuousOn_Qint ha ζ).aestronglyMeasurable measurableSet_Ioi) hB

lemma integrableOn_wv (ha : 0 < a) : IntegrableOn (X.wv a) (Ioi 0) := by
  obtain ⟨B', hB'0, hB'⟩ := X.exists_bound_Ψ (a := a)
  have hcont : ContinuousOn (X.wv a) (Ioi 0) := by
    have := (X.continuousOn_pqd ha 0).mono (Ioi_subset_Ici_self : Ioi (0:ℝ) ⊆ Ici 0)
    refine this.congr fun s _ => ?_
    unfold pqd; ring
  refine integrableOn_of_le_inv_sq ha (B := B' + 2 * a * |X.Tmom a - 1|)
    (hcont.aestronglyMeasurable measurableSet_Ioi) fun s hs => ?_
  have hs0 : (0:ℝ) < s := hs
  have hsa : 0 < s + a := by linarith
  unfold wv
  rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ s / (s + a) ^ 3)]
  have hΨ : |X.Ψ a s + 2 * a * (X.Tmom a - 1)| ≤ B' + 2 * a * |X.Tmom a - 1| := by
    calc _ ≤ |X.Ψ a s| + |2 * a * (X.Tmom a - 1)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * a)]; linarith [hB' s hs0.le]
  calc s / (s + a) ^ 3 * |X.Ψ a s + 2 * a * (X.Tmom a - 1)|
      ≤ 1 / (s + a) ^ 2 * (B' + 2 * a * |X.Tmom a - 1|) :=
        mul_le_mul (s_div_cube_le ha hs0.le) hΨ (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma continuousOn_F0 (ha : 0 < a) : ContinuousOn (fun s : ℝ => s / (s + a)) (Ioc 0 X.T) :=
  continuousOn_id.div (continuousOn_id.add continuousOn_const) fun s hs => by
    have : (0:ℝ) < s := hs.1; linarith

lemma integrableOn_J (ha : 0 < a) (ζ : ℝ) :
    IntegrableOn (fun s => X.j s * X.vh a ζ s ^ 2 / (s / (s + a))) (Ioi 0) := by
  obtain ⟨Bj, hBj⟩ := X.exists_bound_j
  obtain ⟨C, hC0, hC⟩ := X.exists_bound_pq ha ζ
  have hT := X.hT
  refine integrableOn_Ioi_of_Ioc hT.le ?_ (M := max Bj 0 * ((X.T + a) ^ 3 * C ^ 2 * X.T ^ 3))
    ?_ fun s hs => by simp [X.hjtail s hs]
  · refine ((X.hjc.mono Ioc_subset_Icc_self).mul
      (((X.continuousOn_vh ha ζ hT.le).mono Ioc_subset_Icc_self).pow 2)).div
      (X.continuousOn_F0 ha) fun s hs => ?_
    have : (0:ℝ) < s := hs.1; have : 0 < s + a := by linarith
    positivity
  · intro s hs
    have hs0 : (0:ℝ) < s := hs.1
    have hsa : 0 < s + a := by linarith
    have hj0 := X.hj0 s
    have hjB : X.j s ≤ max Bj 0 := le_trans (hBj s hs0.le) (le_max_left _ _)
    have hpq := hC s hs0.le
    have hpq2 : X.pq a ζ s ^ 2 ≤ (C * s ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpq 2
    have e : X.j s * X.vh a ζ s ^ 2 / (s / (s + a)) =
        X.j s * ((s + a) ^ 3 * (X.pq a ζ s ^ 2 / s)) := by
      unfold vh; field_simp
    rw [e, abs_of_nonneg (by positivity)]
    have h1 : X.pq a ζ s ^ 2 / s ≤ C ^ 2 * X.T ^ 3 := by
      rw [div_le_iff₀ hs0]
      have : s ^ 3 ≤ X.T ^ 3 := pow_le_pow_left₀ hs0.le hs.2 3
      nlinarith [sq_nonneg C, pow_pos hs0 3]
    have h2 : (s + a) ^ 3 ≤ (X.T + a) ^ 3 := pow_le_pow_left₀ hsa.le (by linarith [hs.2]) 3
    calc X.j s * ((s + a) ^ 3 * (X.pq a ζ s ^ 2 / s))
        ≤ max Bj 0 * ((X.T + a) ^ 3 * (C ^ 2 * X.T ^ 3)) :=
          mul_le_mul hjB (mul_le_mul h2 h1 (by positivity) (by positivity)) (by positivity)
            (le_max_right _ _)
      _ = _ := by ring

lemma integrableOn_jx (ha : 0 < a) (ζ : ℝ) :
    IntegrableOn (fun s => X.j s * X.vh a ζ s * X.r s) (Ioi 0) := by
  have hT := X.hT
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((X.hjc.mul (X.continuousOn_vh ha ζ hT.le)).mul
      (X.continuousOn_r.mono (Icc_subset_Ici_self : Icc 0 X.T ⊆ Ici 0)))
  refine integrableOn_Ioi_of_Ioc hT.le ?_ (M := M1) ?_ fun s hs => by simp [X.hjtail s hs]
  · exact ((X.hjc.mul (X.continuousOn_vh ha ζ hT.le)).mul
      (X.continuousOn_r.mono (Icc_subset_Ici_self : Icc 0 X.T ⊆ Ici 0))).mono Ioc_subset_Icc_self
  · intro s hs; have := hM1 s (Ioc_subset_Icc_self hs); rwa [Real.norm_eq_abs] at this

lemma integrableOn_frj (ha : 0 < a) :
    IntegrableOn (fun s => s / (s + a) * X.j s * X.r s ^ 2) (Ioi 0) := by
  have hT := X.hT
  have hc : ContinuousOn (fun s => s / (s + a) * X.j s * X.r s ^ 2) (Icc 0 X.T) := by
    refine ((continuousOn_id.div (continuousOn_id.add continuousOn_const) fun s hs => ?_).mul
      X.hjc).mul ((X.continuousOn_r.mono (Icc_subset_Ici_self : Icc 0 X.T ⊆ Ici 0)).pow 2)
    change s + a ≠ 0
    have : (0:ℝ) ≤ s := hs.1; linarith
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine integrableOn_Ioi_of_Ioc hT.le (hc.mono Ioc_subset_Icc_self) (M := M1) ?_
    fun s hs => by simp [X.hjtail s hs]
  intro s hs; have := hM1 s (Ioc_subset_Icc_self hs); rwa [Real.norm_eq_abs] at this

lemma integrableOn_Wwv (ha : 0 < a) :
    IntegrableOn (fun s => (s + a) ^ 2 / (s / (s + a)) * (X.wv a s * X.wv a s)) (Ioi 0) := by
  refine (X.integrableOn_Qint ha (X.Tmom a - 1 - (X.Tmom a - 1) + 0)).congr_fun
    (fun s hs => ?_) measurableSet_Ioi
  have hs0 : (0:ℝ) < s := hs
  have hsa : s + a ≠ 0 := by linarith
  unfold Qint pqd
  field_simp
  ring

/-- **The per-ray Dirichlet data of a zero-impact shear-free ray** (`eq:green`, `eq:ramp`):
weights `f = s/(s+a)`, `g = s + a`, `L = 1/(2a)`, the explicit Dirichlet quotient
`v/g = -V/g` of the primitive `V = f r - g I + C g l`, `z = μ v̂ = 0` (since `E⁻ = 0`),
`η = ϖ = 1`, `v̂ = v + ζ H₀`, `α = E⁺ = r`. -/
def dir (a : ℝ) (ha : 0 < a) (ζ : ℝ) : CoframeTransport.RayDirichlet where
  F := fun s => s / (s + a)
  G := fun s => s + a
  W := fun s => (s + a) ^ 2 / (s / (s + a))
  Lc := 1 / (2 * a)
  vg := fun s => (X.vg a s : ℂ)
  wv := fun s => (X.wv a s : ℂ)
  wz := fun _ => 0
  wm := fun _ => 0
  j := X.j
  η := fun _ => 1
  vhat := fun s => (X.vh a ζ s : ℂ)
  α := fun s => (X.r s : ℂ)
  hF := fun s hs => div_pos hs (by linarith)
  hG := fun s hs => by linarith
  hW := fun _ _ => rfl
  hLdef := by
    rw [← (integral_kernel_zero ha).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have : (0:ℝ) < s := hs
    have : s + a ≠ 0 := by linarith
    field_simp
  hLpos := by positivity
  hv := fun s hs => (X.hasDerivAt_vg ha hs).ofReal_comp
  hv0 := by
    have h1 : ContinuousWithinAt (X.vg a) (Icc 0 1) 0 :=
      X.continuousOn_vg ha zero_le_one 0 ⟨le_rfl, zero_le_one⟩
    have h2 : ContinuousWithinAt (X.vg a) (Ici 0) 0 :=
      (continuousWithinAt_Icc_iff_Ici zero_lt_one).1 h1
    exact (Complex.continuous_ofReal.continuousAt).comp_continuousWithinAt h2
  hvz := by simp [X.vg_zero]
  hvinf := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (X.tendsto_vg ha)
    rw [Complex.ofReal_zero] at this
    exact this
  hη := fun _ _ => one_pos
  hα := fun s hs => Complex.ofReal_ne_zero.2 (X.hpos s hs.le).ne'
  int_wv := (X.integrableOn_wv ha).ofReal
  int_Wv := (X.integrableOn_Wwv ha).congr_fun (fun s _ => by
    simp only [Complex.normSq_ofReal]) measurableSet_Ioi
  int_Wφv := by
    have h : IntegrableOn (fun s => ((2 * a : ℝ) : ℂ) * (X.wv a s : ℂ)) (Ioi 0) :=
      (X.integrableOn_wv ha).ofReal.const_mul _
    refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have : (0:ℝ) < s := hs
    have : s + a ≠ 0 := by linarith
    simp only
    congr 1
    norm_cast
    field_simp
  int_Wφ := by
    have h : IntegrableOn (fun s : ℝ => 4 * a ^ 2 * (s / (s + a) ^ 3)) (Ioi 0) :=
      (integral_kernel_zero ha).1.const_mul _
    refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have : (0:ℝ) < s := hs
    have : s + a ≠ 0 := by linarith
    field_simp
    ring
  int_Wz := by simp
  int_Wm := by simp
  int_Wmz := by simp
  int_J := (X.integrableOn_J ha ζ).congr_fun (fun s _ => by
    simp only [Real.sqrt_one, Complex.ofReal_one, one_mul, Complex.normSq_ofReal]; ring)
    measurableSet_Ioi
  int_jx := (X.integrableOn_jx ha ζ).congr_fun (fun s _ => by
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]; ring)
    measurableSet_Ioi
  int_frj := (X.integrableOn_frj ha).congr_fun (fun s _ => by
    simp only [Real.sqrt_one, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    measurableSet_Ioi

lemma dir_Qvhat (ha : 0 < a) (ζ : ℝ) :
    (X.dir a ha ζ).Qvhat (ζ : ℂ) = ∫ s in Ioi (0:ℝ), X.Qint a ζ s := by
  unfold CoframeTransport.RayDirichlet.Qvhat CoframeTransport.RayDirichlet.φ
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0:ℝ) < s := hs
  have hsa : s + a ≠ 0 := by linarith
  have e : (X.wv a s : ℂ) + (ζ : ℂ) * (((s / (s + a)) / ((s + a) ^ 2 * (1 / (2 * a))) : ℝ) : ℂ)
      = (X.pqd a ζ s : ℂ) := by
    unfold pqd; push_cast; field_simp
  simp only [dir]
  rw [e, Complex.normSq_ofReal]
  unfold Qint; field_simp

lemma dir_zero (ha : 0 < a) (ζ : ℝ) :
    (X.dir a ha ζ).Qz = 0 ∧ (X.dir a ha ζ).Qmuvhat = 0 ∧ (X.dir a ha ζ).ReQmuz = 0 ∧
      (X.dir a ha ζ).QzMu = 0 := by
  simp [dir, CoframeTransport.RayDirichlet.Qz, CoframeTransport.RayDirichlet.Qmuvhat,
    CoframeTransport.RayDirichlet.ReQmuz, CoframeTransport.RayDirichlet.QzMu]

lemma dir_jcross (ha : 0 < a) (ζ : ℝ) :
    (X.dir a ha ζ).jcross = ∫ s in Ioi (0:ℝ), X.j s * X.vh a ζ s * X.r s := by
  unfold CoframeTransport.RayDirichlet.jcross
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [dir, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]; ring

lemma dir_PicJ (ha : 0 < a) (ζ : ℝ) :
    (X.dir a ha ζ).PicJ = ∫ s in Ioi (0:ℝ), X.j s * X.vh a ζ s ^ 2 / (s / (s + a)) := by
  unfold CoframeTransport.RayDirichlet.PicJ
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [dir, Real.sqrt_one, Complex.ofReal_one, one_mul, Complex.normSq_ofReal]; ring

lemma dir_frj (ha : 0 < a) (ζ : ℝ) :
    (X.dir a ha ζ).frj = ∫ s in Ioi (0:ℝ), s / (s + a) * X.j s * X.r s ^ 2 := by
  unfold CoframeTransport.RayDirichlet.frj
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [dir, Real.sqrt_one, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### The radial polynomial `𝒫(E)` and Propositions `prop:first`, `prop:green` -/

open NullPenrose.Picone (F F1 F2) in
/-- The truncated sums of `𝒫(E)` (`eq:polynomial` at zero impact, `E = r Id`, `X = 0`):
`S + 2u - 2a + ∫_0^S (-f r'² + (f''/2) r²)`. -/
def PpSeq (a S : ℝ) : ℝ :=
  S + 2 * X.u - 2 * a + ∫ s in (0:ℝ)..S, radI a 0 (R0 a) X.r X.r₁ (fun _ => 0) s

/-- The radial polynomial `𝒫(E)`, as the limit of `PpSeq`. -/
def Ppoly (a : ℝ) : ℝ := limUnder atTop (X.PpSeq a)

open NullPenrose.Picone (F F1 F2) in
lemma continuousOn_radI (ha : 0 < a) :
    ContinuousOn (radI a 0 (R0 a) X.r X.r₁ (fun _ => 0)) (Ici 0) := by
  intro s hs
  have hs0 : (0:ℝ) ≤ s := hs
  have hF := continuousAt_F_ray (d := 0) ha (R0_ge hs0) (R0_deriv a s)
  have hF2 : ContinuousAt (F2 a 0 (R0 a)) s := by
    have : F2 a 0 (R0 a) = fun t => -2 * a / (t + a) ^ 3 := funext (F2_R0 a)
    rw [this]
    have : (0:ℝ) < s + a := by linarith
    exact continuousAt_const.div (by fun_prop) (pow_pos this 3).ne'
  have hr := (X.hr s hs0).continuousAt
  unfold radI
  exact ((hF.continuousWithinAt.mul (((X.hr₁c s hs).pow 2).sub
    (continuousWithinAt_const.mul (hr.continuousWithinAt.pow 2)))).neg).add
    ((hF2.div_const 2).continuousWithinAt.mul (hr.continuousWithinAt.pow 2))

open NullPenrose.Picone (F F1 F2) in
/-- **`prop:first`, radial part.** `S + 2u - 2a + ∫_0^S(-f r'² + (f''/2)r²) →
u - a/2 - r_i²/(2a) - ∫_0^∞ f j r²`. -/
theorem tendsto_PpSeq_first (ha : 0 < a) :
    Tendsto (X.PpSeq a) atTop (𝓝 (X.u - a / 2 - X.r 0 ^ 2 / (2 * a) -
      ∫ s in Ioi (0:ℝ), F a (R0 a) s * X.j s * X.r s ^ 2)) := by
  have hT := X.hT
  set J := fun s => F a (R0 a) s * X.j s * X.r s ^ 2 with hJdef
  have hJint : IntegrableOn J (Ioi 0) := by
    refine (X.integrableOn_frj ha).congr_fun (fun s hs => ?_) measurableSet_Ioi
    simp only [hJdef]; rw [F_R0 ha (le_of_lt hs)]
  have hJc : ContinuousOn J (Icc 0 X.T) := by
    intro s hs
    exact ((continuousAt_F_ray (d := 0) ha (R0_ge hs.1) (R0_deriv a s)).continuousWithinAt.mul
      (X.hjc s hs)).mul ((X.hr s hs.1).continuousAt.continuousWithinAt.pow 2)
  have hIc := X.continuousOn_radI ha
  -- the boundary expression at infinity
  have hB := radB_sub_tendsto (a := a) (d := 0) (R := R0 a) (r := X.r) (r₁ := X.r₁) (c := a)
    (u := X.u) (by simp [R0]) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop X.T] with s hs
      rw [X.htail s hs]; ring) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop X.T] with s hs
      rw [X.r₁_tail hs]; ring)
  have hJlim := intervalIntegral_tendsto_integral_Ioi 0 hJint tendsto_id
  have hmain := ((hB.neg.const_add (2 * X.u - 2 * a - X.r 0 ^ 2 / (2 * a))).sub hJlim)
  have hval : X.u - a / 2 - X.r 0 ^ 2 / (2 * a) - ∫ s in Ioi (0:ℝ), J s =
      2 * X.u - 2 * a - X.r 0 ^ 2 / (2 * a) + -(X.u - 3 * a / 2) - ∫ s in Ioi (0:ℝ), J s := by
    ring
  rw [hval]
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop X.T] with S hS
  have hS0 : 0 ≤ S := le_trans hT.le hS
  have hIi : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      IntervalIntegrable (radI a 0 (R0 a) X.r X.r₁ (fun _ => 0)) volume x y :=
    fun x y hx hxy => (hIc.mono fun t (ht : t ∈ Icc x y) =>
      show t ∈ Ici (0:ℝ) from le_trans hx ht.1).intervalIntegrable_of_Icc hxy
  have hJi : ∀ x y : ℝ, 0 ≤ x → x ≤ y → IntervalIntegrable J volume x y := fun x y hx hxy => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    exact hJint.mono_set fun t (ht : t ∈ Ioc x y) => show t ∈ Ioi (0:ℝ) from lt_of_le_of_lt hx ht.1
  have h1 := radial_ibp (R := R0 a) (r := X.r) (r₁ := X.r₁) (r₂ := fun s => -(X.j s * X.r s))
    (σ2 := fun _ => 0) (j := X.j) ha le_rfl (dc_pos ha) hT.le
    (fun s hs => R0_ge hs.1) (fun s _ => R0_deriv a s) (fun s hs => X.hr s hs.1)
    (X.hr₁c.mono Icc_subset_Ici_self) X.hfocus (fun s _ => by ring)
    (hIi 0 X.T le_rfl hT.le) (hJi 0 X.T le_rfl hT.le)
  have h2 := radial_ibp (R := R0 a) (r := X.r) (r₁ := X.r₁) (r₂ := fun _ => 0)
    (σ2 := fun _ => 0) (j := X.j) ha le_rfl (dc_pos ha) hS
    (fun s hs => R0_ge (le_trans hT.le hs.1)) (fun s _ => R0_deriv a s)
    (fun s hs => X.hr s (le_trans hT.le hs.1))
    (X.hr₁c.mono fun t (ht : t ∈ Icc X.T S) => show t ∈ Ici (0:ℝ) from le_trans hT.le ht.1)
    (fun s hs => by
      refine (hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs.1] with t ht
      exact X.r₁_tail ht.le)
    (fun s hs => by rw [X.hjtail s hs.1]; ring)
    (hIi X.T S hT.le hS) (hJi X.T S hT.le hS)
  have hsI := intervalIntegral.integral_add_adjacent_intervals (hIi 0 X.T le_rfl hT.le)
    (hIi X.T S hT.le hS)
  have hsJ := intervalIntegral.integral_add_adjacent_intervals (hJi 0 X.T le_rfl hT.le)
    (hJi X.T S hT.le hS)
  have hB0 := radB_zero (d := 0) (R := R0 a) (r := X.r) (r₁ := X.r₁) ha (by simp [R0])
  unfold PpSeq
  simp only [id]
  rw [← hsI, h1, h2, ← hsJ, hB0]
  ring

/-- The density `(f/g²) Ψ² = s Ψ²/(s+a)³` of `𝒬(v̂)` under the fit. -/
def QΨ (a s : ℝ) : ℝ := s / (s + a) ^ 3 * X.Ψ a s ^ 2

lemma continuousOn_QΨ (ha : 0 < a) : ContinuousOn (X.QΨ a) (Ici 0) := by
  intro s hs
  have hsa : (0:ℝ) < s + a := by have : (0:ℝ) ≤ s := hs; linarith
  exact ((continuousAt_id.div (by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 3) s)
    (pow_pos hsa 3).ne').continuousWithinAt).mul ((X.continuousOn_Ψ (a := a) s hs).pow 2)

lemma QΨ_eq_Qint (ha : 0 < a) {ζ : ℝ} (hfit : X.Tmom a - 1 = ζ) (s : ℝ) (hs : 0 < s) :
    X.Qint a ζ s = X.QΨ a s := by
  have hsa : s + a ≠ 0 := by linarith
  unfold Qint QΨ
  rw [X.pqd_eq, hfit, sub_self, mul_zero, add_zero]
  field_simp

lemma integrableOn_QΨ (ha : 0 < a) : IntegrableOn (X.QΨ a) (Ioi 0) :=
  (X.integrableOn_Qint ha (X.Tmom a - 1)).congr_fun
    (fun s hs => X.QΨ_eq_Qint ha rfl s hs) measurableSet_Ioi

open NullPenrose.Picone (F F1 F2) in
/-- The exact derivative behind `prop:green` at zero impact:
`(f/g²)Ψ² + (-f r'² + (f''/2) r²) = (-s r²/(s+a)²)'`. -/
lemma hasDerivAt_green (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t => -(t * X.r t ^ 2 / (t + a) ^ 2))
      (radI a 0 (R0 a) X.r X.r₁ (fun _ => 0) s + X.QΨ a s) s := by
  have hsa : s + a ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t => t * X.r t ^ 2) (1 * X.r s ^ 2 + s * (2 * X.r s * X.r₁ s)) s := by
    have := (hasDerivAt_id' s).mul ((X.hr s hs).fun_pow 2)
    convert this using 1; ring
  have h2 : HasDerivAt (fun t => (t + a) ^ 2) (2 * (s + a)) s := by
    have := ((hasDerivAt_id' s).add_const a).fun_pow 2
    convert this using 1; ring
  have h := (h1.div h2 (pow_ne_zero 2 hsa)).neg
  convert h using 1
  unfold radI QΨ Ψ
  rw [F_R0 ha hs, F2_R0]
  field_simp
  ring

open NullPenrose.Picone (F F1 F2) in
/-- **`prop:green` at zero impact.** The same truncated sums converge to `-𝒬(v̂) = -∫ (f/g²)Ψ²`. -/
theorem tendsto_PpSeq_green (ha : 0 < a) :
    Tendsto (X.PpSeq a) atTop (𝓝 (-∫ s in Ioi (0:ℝ), X.QΨ a s)) := by
  have hT := X.hT
  have hQlim := intervalIntegral_tendsto_integral_Ioi 0 (X.integrableOn_QΨ ha) tendsto_id
  have hsa_top : Tendsto (fun S : ℝ => S + a) atTop atTop := tendsto_atTop_add_const_right _ a tendsto_id
  have hA : Tendsto (fun S : ℝ => 2 * a * (X.u - a) / (S + a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsa_top
  have hB : Tendsto (fun S : ℝ => S / (S + a) * (1 / (S + a))) atTop (𝓝 (1 * 0)) := by
    refine Tendsto.mul ?_ ?_
    · have := tendsto_ratio_sq 0 a
      have h2 : Tendsto (fun S : ℝ => S / (S + a)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero
        have := ((hinv.const_mul a).const_add 1).inv₀ (by norm_num)
        simp only [mul_zero, add_zero, inv_one] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with S hS
        field_simp
      exact h2
    · have := tendsto_inv_atTop_zero.comp hsa_top
      simp only [one_div]
      exact this
  have hmain := (hA.sub (hB.const_mul ((X.u - a) ^ 2))).sub hQlim
  simp only [mul_zero, sub_zero, zero_sub] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop X.T] with S hS
  have hS0 : 0 ≤ S := le_trans hT.le hS
  have hSa : S + a ≠ 0 := by linarith
  have hint : IntervalIntegrable
      (fun s => radI a 0 (R0 a) X.r X.r₁ (fun _ => 0) s + X.QΨ a s) volume 0 S :=
    ((X.continuousOn_radI ha).add (X.continuousOn_QΨ ha) |>.mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hS0
  have hFTC := integral_eq_sub_of_hasDerivAt (fun s hs => by
    rw [uIcc_of_le hS0] at hs; exact X.hasDerivAt_green ha hs.1) hint
  have hIi : IntervalIntegrable (radI a 0 (R0 a) X.r X.r₁ (fun _ => 0)) volume 0 S :=
    ((X.continuousOn_radI ha).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hS0
  have hQi : IntervalIntegrable (X.QΨ a) volume 0 S :=
    ((X.continuousOn_QΨ ha).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hS0
  rw [intervalIntegral.integral_add hIi hQi] at hFTC
  unfold PpSeq
  simp only [id]
  have e : ∫ s in (0:ℝ)..S, radI a 0 (R0 a) X.r X.r₁ (fun _ => 0) s =
      -(S * X.r S ^ 2 / (S + a) ^ 2) - ∫ s in (0:ℝ)..S, X.QΨ a s := by
    simp only [zero_mul, zero_div, neg_zero, sub_zero] at hFTC
    linarith
  rw [e, X.htail S hS]
  field_simp
  ring

theorem Ppoly_first (ha : 0 < a) :
    X.Ppoly a = X.u - a / 2 - X.r 0 ^ 2 / (2 * a) -
      ∫ s in Ioi (0:ℝ), s / (s + a) * X.j s * X.r s ^ 2 := by
  rw [Ppoly, (X.tendsto_PpSeq_first ha).limUnder_eq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [F_R0 ha (le_of_lt hs)]

theorem Ppoly_green (ha : 0 < a) : X.Ppoly a = -∫ s in Ioi (0:ℝ), X.QΨ a s := by
  rw [Ppoly, (X.tendsto_PpSeq_green ha).limUnder_eq]

/-! ### The integration by parts of `eq:crossG` -/

lemma hasDerivAt_Ψ {s : ℝ} (hs : s ∈ Ioo 0 X.T) :
    HasDerivAt (X.Ψ a) ((s + a) * (-(X.j s * X.r s))) s := by
  have h := (((hasDerivAt_id' s).add_const a).mul (X.hfocus s hs)).sub (X.hr s hs.1.le)
  unfold Ψ
  convert h using 1; ring

/-- **`eq:crossG` on one ray.** Testing `-𝒜 v̂ = A₀ = r'' = -j r` against `v̂`:
`𝒬(v̂) = ∫ (f/g²)Ψ² = (𝒯 - 1)(u - a) - ∫ j v̂ r`, where the boundary flux at infinity is
`lim (v̂/g) · (g²/f)(v̂/g)' = (𝒯 - 1)(u - a)` (`H⁺ + u - c` with `H = 0`, `c = a`). -/
theorem QΨ_ibp (ha : 0 < a) :
    ∫ s in Ioi (0:ℝ), X.QΨ a s =
      (X.Tmom a - 1) * (X.u - a) - ∫ s in Ioi (0:ℝ), X.j s * ((s + a) * X.q a s) * X.r s := by
  have hT := X.hT
  -- the inner piece
  have hPc : ContinuousOn (fun s => X.q a s * X.Ψ a s) (Icc 0 X.T) :=
    (X.continuousOn_q ha hT.le).mul ((X.continuousOn_Ψ (a := a)).mono Icc_subset_Ici_self)
  have hdc : ContinuousOn (fun s => -X.QΨ a s - X.j s * ((s + a) * X.q a s) * X.r s)
      (Icc 0 X.T) :=
    (((X.continuousOn_QΨ ha).mono Icc_subset_Ici_self).neg).sub
      ((X.hjc.mul ((continuousOn_id.add continuousOn_const).mul (X.continuousOn_q ha hT.le))).mul
        (X.continuousOn_r.mono Icc_subset_Ici_self))
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hT.le hPc (fun s hs => by
      have h := (X.hasDerivAt_q ha hs.1).mul (X.hasDerivAt_Ψ (a := a) hs)
      convert h using 1
      unfold QΨ; ring)
    (hdc.intervalIntegrable_of_Icc hT.le)
  rw [X.q_zero, zero_mul, sub_zero, X.Ψ_tail le_rfl] at hFTC
  have hQi : IntervalIntegrable (X.QΨ a) volume 0 X.T :=
    ((X.continuousOn_QΨ ha).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  have hji : IntervalIntegrable (fun s => X.j s * ((s + a) * X.q a s) * X.r s) volume 0 X.T :=
    ((X.hjc.mul ((continuousOn_id.add continuousOn_const).mul (X.continuousOn_q ha hT.le))).mul
      (X.continuousOn_r.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT.le
  rw [intervalIntegral.integral_sub (f := fun s => -X.QΨ a s)
    (g := fun s => X.j s * ((s + a) * X.q a s) * X.r s) hQi.neg hji,
    intervalIntegral.integral_neg] at hFTC
  -- the tail piece: `(f/g²)Ψ² = -(a - u) q'`
  have hq'int : IntegrableOn (fun s => -(s / (s + a) ^ 3 * X.Ψ a s)) (Ioi X.T) := by
    obtain ⟨B, hB0, hB⟩ := X.exists_bound_Ψ (a := a)
    have hc : ContinuousOn (fun s => -(s / (s + a) ^ 3 * X.Ψ a s)) (Ioi 0) := by
      intro s hs
      have hsa : (0:ℝ) < s + a := by have : (0:ℝ) < s := hs; linarith
      exact (((continuousAt_id.div (by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 3) s)
        (pow_pos hsa 3).ne').continuousWithinAt).mul
        ((X.continuousOn_Ψ (a := a)).mono Ioi_subset_Ici_self s hs)).neg
    refine (integrableOn_of_le_inv_sq ha (hc.aestronglyMeasurable measurableSet_Ioi)
      (B := B) fun s hs => ?_).mono_set (Ioi_subset_Ioi hT.le)
    have hs0 : (0:ℝ) < s := hs
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ s / (s + a) ^ 3), mul_comm]
    exact mul_le_mul (hB s hs0.le) (s_div_cube_le ha hs0.le) (by positivity) hB0
  have htail := integral_Ioi_of_hasDerivAt_of_tendsto
    (X.hasDerivAt_q ha hT).continuousAt.continuousWithinAt
    (fun s hs => X.hasDerivAt_q ha (lt_trans hT hs)) hq'int (X.tendsto_q ha)
  have hQtail : ∫ s in Ioi X.T, X.QΨ a s =
      -(a - X.u) * ∫ s in Ioi X.T, -(s / (s + a) ^ 3 * X.Ψ a s) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    unfold QΨ; rw [X.Ψ_tail (le_of_lt hs)]; ring
  have hsplitQ := intervalIntegral.integral_interval_add_Ioi (X.integrableOn_QΨ ha)
    ((X.integrableOn_QΨ ha).mono_set (Ioi_subset_Ioi hT.le))
  have hjint : IntegrableOn (fun s => X.j s * ((s + a) * X.q a s) * X.r s) (Ioi 0) := by
    refine (X.integrableOn_jx ha (X.Tmom a - 1)).congr_fun (fun s hs => ?_) measurableSet_Ioi
    simp only [vh]; rw [X.pq_eq, sub_self, zero_mul, sub_zero]
  have hsplitJ := intervalIntegral.integral_interval_add_Ioi hjint
    (hjint.mono_set (Ioi_subset_Ioi hT.le))
  have hjtail : ∫ s in Ioi X.T, X.j s * ((s + a) * X.q a s) * X.r s = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ)) fun s hs => by
      simp only; rw [X.hjtail s hs]; ring]
    simp
  rw [← hsplitQ, ← hsplitJ, hQtail, htail, hjtail]
  linarith

/-! ### The improper Picone identity (`eq:far`) -/

section PiconeRay

open NullPenrose.Picone

/-- The test field `Y₀ = √ϖ v̂ = v̂` (here `ϖ = 1`). -/
def Yc (a ζ s : ℝ) : ℂ := (X.vh a ζ s : ℂ)

/-- `Y₀'`. -/
def Yc' (a ζ s : ℝ) : ℂ := (X.vh' a ζ s : ℂ)

/-- The Picone bulk with the matter term (`j|Y₀|²/f` included). -/
def bulkJ (a ζ s : ℝ) : ℝ :=
  bulk a 0 (R0 a) X.r X.r₁ X.j (fun _ => 0) (X.Yc a ζ) (X.Yc' a ζ) s

/-- The non-matter Picone bulk `(h₀²/f)|(Y₀/h₀)'|² + (3/4)(f'/f)²|Y₀|²/f`. -/
def bulkNM (a ζ s : ℝ) : ℝ :=
  bulk a 0 (R0 a) X.r X.r₁ (fun _ => 0) (fun _ => 0) (X.Yc a ζ) (X.Yc' a ζ) s

/-- The Picone flux `δ|Y₀|²/f`. -/
def pflux (a ζ s : ℝ) : ℝ := flux a 0 (R0 a) X.r X.r₁ (X.Yc a ζ) s

lemma hasDerivAt_Yc (ha : 0 < a) (ζ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (X.Yc a ζ) (X.Yc' a ζ s) s :=
  (X.hasDerivAt_vh ha ζ hs).ofReal_comp

lemma lhs_eq_Qint (ha : 0 < a) (ζ : ℝ) {s : ℝ} (hs : 0 < s) :
    lhs a 0 (R0 a) (fun _ => 0) (fun _ => 0) (X.Yc a ζ) (X.Yc' a ζ) s = X.Qint a ζ s := by
  have hsa : s + a ≠ 0 := by linarith
  unfold lhs Yc Yc'
  rw [G1_R0, G_R0, F_R0 ha hs.le]
  have hsa' : (s : ℂ) + a ≠ 0 := by exact_mod_cast hsa
  have e : (X.vh' a ζ s : ℂ) - Complex.I * ((0:ℝ) : ℂ) * (X.vh a ζ s : ℂ) -
      ((1 / (s + a) : ℝ) : ℂ) * (X.vh a ζ s : ℂ) = (((s + a) * X.pqd a ζ s : ℝ) : ℂ) := by
    unfold vh vh'; push_cast; field_simp; ring
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
  rw [show ((1:ℝ) / (s + a) : ℝ) = 1 / (s + a) from rfl] at e
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero] at e
  rw [e, Complex.normSq_ofReal]
  unfold Qint
  field_simp

lemma bulkJ_eq (ha : 0 < a) (ζ : ℝ) {s : ℝ} (hs : 0 < s) :
    X.bulkJ a ζ s = X.bulkNM a ζ s + X.j s * X.vh a ζ s ^ 2 / (s / (s + a)) := by
  unfold bulkJ bulkNM bulk Yc
  rw [F_R0 ha hs.le, Complex.normSq_ofReal]
  ring

lemma bulkJ_nonneg (ha : 0 < a) (ζ : ℝ) {s : ℝ} (hs : 0 < s) : 0 ≤ X.bulkJ a ζ s :=
  bulk_nonneg (F_R0_pos ha hs) (X.hj0 s)

lemma pflux_zero (ha : 0 < a) (ζ : ℝ) : X.pflux a ζ 0 = 0 := by
  unfold pflux flux
  have : F a (R0 a) 0 = 0 := by
    unfold F R0 f
    rw [zero_add, div_self ha.ne', sub_self]
  rw [this, div_zero, zero_mul]

lemma hasDerivAt_pflux_inner (ha : 0 < a) (ζ : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 X.T) :
    HasDerivAt (X.pflux a ζ) (X.Qint a ζ s - X.bulkJ a ζ s) s := by
  have h := picone_total_at (a := a) (d := 0) (R := R0 a) (r := X.r) (r₁ := X.r₁)
    (r₂ := fun s => -(X.j s * X.r s)) (σ2 := fun _ => 0) (j := X.j) (ω := fun _ => 0)
    (Y := X.Yc a ζ) (Y' := X.Yc' a ζ) ha le_rfl (dc_pos ha) (R0_ge hs.1.le) (R0_deriv a s)
    (X.hr s hs.1.le) (X.hfocus s hs) (F_R0_pos ha hs.1) (X.hpos s hs.1.le) (by ring)
    (X.hasDerivAt_Yc ha ζ hs.1)
  rw [X.lhs_eq_Qint ha ζ hs.1] at h
  exact h

lemma hasDerivAt_pflux_outer (ha : 0 < a) (ζ : ℝ) {s : ℝ} (hs : X.T < s) :
    HasDerivAt (X.pflux a ζ) (X.Qint a ζ s - X.bulkJ a ζ s) s := by
  have hs0 : 0 < s := lt_trans X.hT hs
  have hr1 : HasDerivAt X.r₁ 0 s := by
    refine (hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact X.r₁_tail ht.le
  have h := picone_total_at (a := a) (d := 0) (R := R0 a) (r := X.r) (r₁ := X.r₁)
    (r₂ := fun _ => 0) (σ2 := fun _ => 0) (j := X.j) (ω := fun _ => 0)
    (Y := X.Yc a ζ) (Y' := X.Yc' a ζ) ha le_rfl (dc_pos ha) (R0_ge hs0.le) (R0_deriv a s)
    (X.hr s hs0.le) hr1 (F_R0_pos ha hs0) (X.hpos s hs0.le) (by rw [X.hjtail s hs]; ring)
    (X.hasDerivAt_Yc ha ζ hs0)
  rw [X.lhs_eq_Qint ha ζ hs0] at h
  exact h

lemma continuousAt_pflux (ha : 0 < a) (ζ : ℝ) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (X.pflux a ζ) s := by
  have hsub : Icc (s / 2) (s + 1) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le (by linarith) ht.1
  have hc := continuousOn_flux (a := a) (d := 0) (R := R0 a) (r := X.r) (r₁ := X.r₁)
    (Y := X.Yc a ζ) (Y' := X.Yc' a ζ) ha le_rfl (dc_pos ha)
    (fun t ht => R0_ge (hsub ht).le) (fun t _ => R0_deriv a t)
    (fun t ht => X.hr t (hsub ht).le) (X.hr₁c.mono fun t ht => (hsub ht).le)
    (fun t ht => F_R0_pos ha (hsub ht)) (fun t ht => X.hpos t (hsub ht).le)
    (fun t ht => X.hasDerivAt_Yc ha ζ (hsub ht))
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- The flux vanishes at the vertex: `δ = O(1/s)`, `Y₀ = O(s²)`, `f ≍ s`. -/
lemma tendsto_pflux_zero (ha : 0 < a) (ζ : ℝ) :
    Tendsto (X.pflux a ζ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B₁, hB₁⟩ := X.exists_bound_r₁
  obtain ⟨m, hm0, hm⟩ := X.exists_lower_r
  obtain ⟨C, hC0, hC⟩ := X.exists_bound_pq ha ζ
  have hB₁0 : 0 ≤ B₁ := le_trans (abs_nonneg _) (hB₁ 0 le_rfl)
  set K := max (max (B₁ / m + 1 / 2 + 1 / a) ((1 + a) ^ 2 * C ^ 2)) (1 + a) with hK
  have hK1 : 1 + a ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le (by linarith) hK1
  have h := flux_tendsto_zero (δf := δ a 0 (R0 a) X.r X.r₁) (Ff := F a (R0 a))
    (P := fun s => Complex.normSq (X.Yc a ζ s)) hKpos one_pos ?_
    (fun s => Complex.normSq_nonneg _) ?_ ?_
  · exact h
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hsa : 0 < s + a := by linarith
    unfold δ
    rw [F1_R0, F_R0 ha hs0.le, G1_R0, G_R0]
    have e1 : |X.r₁ s / X.r s| ≤ B₁ / m := by
      rw [abs_div, abs_of_pos (X.hpos s hs0.le)]
      exact div_le_div₀ hB₁0 (hB₁ s hs0.le) hm0 (hm s hs0.le)
    have e2 : a / (s + a) ^ 2 / (2 * (s / (s + a))) ≤ 1 / (2 * s) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : a * (s + a) ≤ (s + a) ^ 2 := by nlinarith
      field_simp
      nlinarith
    have e2' : 0 ≤ a / (s + a) ^ 2 / (2 * (s / (s + a))) := by positivity
    have e3 : 1 / (s + a) ≤ 1 / a := one_div_le_one_div_of_le ha (by linarith)
    have hs1 : s < 1 := hs.2
    calc |X.r₁ s / X.r s + a / (s + a) ^ 2 / (2 * (s / (s + a))) - 1 / (s + a)|
        ≤ |X.r₁ s / X.r s| + |a / (s + a) ^ 2 / (2 * (s / (s + a)))| + |1 / (s + a)| :=
          le_trans (abs_sub _ _) (add_le_add_left (abs_add_le _ _) _)
      _ ≤ B₁ / m + 1 / (2 * s) + 1 / a := by
          rw [abs_of_nonneg e2', abs_of_pos (by positivity : (0:ℝ) < 1 / (s + a))]
          linarith
      _ ≤ (B₁ / m + 1 / 2 + 1 / a) / s := by
          rw [le_div_iff₀ hs0]
          have : 1 / (2 * s) * s = 1 / 2 := by field_simp
          nlinarith [div_nonneg hB₁0 hm0.le, one_div_pos.2 ha]
      _ ≤ K / s := div_le_div_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_left _ _)) hs0.le
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hsa : 0 < s + a := by linarith
    simp only [Yc, Complex.normSq_ofReal, vh]
    have hpq := hC s hs0.le
    have hpq2 : X.pq a ζ s ^ 2 ≤ (C * s ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpq 2
    have hsa2 : (s + a) ^ 2 ≤ (1 + a) ^ 2 := pow_le_pow_left₀ hsa.le (by linarith [hs.2]) 2
    calc (s + a) * X.pq a ζ s * ((s + a) * X.pq a ζ s) = (s + a) ^ 2 * X.pq a ζ s ^ 2 := by ring
      _ ≤ (1 + a) ^ 2 * (C * s ^ 2) ^ 2 := mul_le_mul hsa2 hpq2 (sq_nonneg _) (by positivity)
      _ = (1 + a) ^ 2 * C ^ 2 * s ^ 4 := by ring
      _ ≤ K * s ^ 4 := mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity)
  · intro s hs
    have hs0 : 0 < s := hs.1
    rw [F_R0 ha hs0.le]
    exact div_le_div_of_nonneg_left hs0.le (by linarith) (by linarith [hs.2])

/-- **`eq:far` at infinity.** On the tail, `δ|Y₀|²/f → (c - u + a/2)|ζ|²` with `c = a`. -/
lemma tendsto_pflux_atTop (ha : 0 < a) (ζ : ℝ) :
    Tendsto (X.pflux a ζ) atTop (𝓝 ((a - X.u + a / 2) * ζ ^ 2)) := by
  have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero
  have h1 : Tendsto (fun s : ℝ => s / (s + X.u)) atTop (𝓝 1) := by
    have := ((hinv.const_mul X.u).const_add 1).inv₀ (by norm_num)
    simp only [mul_zero, add_zero, inv_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp
  have h2 : Tendsto (fun s : ℝ => (s + a) / s) atTop (𝓝 1) := by
    have := (hinv.const_mul a).const_add 1
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp
  have hmain := ((((h1.const_mul (a - X.u)).add_const (a / 2)).mul (h2.pow 2)).mul
    ((X.tendsto_pq ha ζ).pow 2))
  simp only [mul_one, one_pow] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop X.T, eventually_gt_atTop 0] with s hs hs0
  have hsu : 0 < s + X.u := by have := X.hpos s hs0.le; rwa [X.htail s hs.le] at this
  have hsa : s + a ≠ 0 := by linarith
  unfold pflux flux δ Yc
  rw [F1_R0, F_R0 ha hs0.le, G1_R0, G_R0, X.r₁_tail hs.le, X.htail s hs.le,
    Complex.normSq_ofReal]
  unfold vh
  field_simp
  ring

lemma hasDerivAt_primQ (ha : 0 < a) (ζ : ℝ) {c s : ℝ} (hc : 0 ≤ c) (hcs : c ≤ s) (hs : 0 < s) :
    HasDerivAt (fun x => ∫ t in c..x, X.Qint a ζ t) (X.Qint a ζ s) s := by
  have hint : IntervalIntegrable (X.Qint a ζ) volume c s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcs]
    exact (X.integrableOn_Qint ha ζ).mono_set fun t (ht : t ∈ Ioc c s) =>
      show t ∈ Ioi (0:ℝ) from lt_of_le_of_lt hc ht.1
  exact intervalIntegral.integral_hasDerivAt_right hint
    ((X.continuousOn_Qint ha ζ).stronglyMeasurableAtFilter isOpen_Ioi s hs)
    ((X.continuousOn_Qint ha ζ s hs).continuousAt (Ioi_mem_nhds hs))

/-- **The improper two-piece Picone identity** (`thm:squares`, "the remaining endpoint"):
`𝒬(v̂) = ∫_0^∞ (Picone bulk) + (c - u + a/2)|ζ|²`, with the bulk integrable on `(0, ∞)`. Both
pieces `(0, T]` and `[T, ∞)` are integrated through the break, where `r` and `r'` are continuous
but the source `j` jumps; the vertex flux vanishes and the far flux is `(a - u + a/2)ζ²`. -/
theorem picone_improper (ha : 0 < a) (ζ : ℝ) :
    IntegrableOn (X.bulkJ a ζ) (Ioi 0) ∧
      ∫ s in Ioi (0:ℝ), X.Qint a ζ s =
        (∫ s in Ioi (0:ℝ), X.bulkJ a ζ s) + (a - X.u + a / 2) * ζ ^ 2 := by
  have hT := X.hT
  set Φ := (a - X.u + a / 2) * ζ ^ 2 with hΦ
  -- the inner piece `[0, T]`
  set H : ℝ → ℝ := fun x => (∫ t in (0:ℝ)..x, X.Qint a ζ t) - X.pflux a ζ x with hHdef
  have hQc : IntegrableOn (X.Qint a ζ) (uIcc 0 X.T) := by
    rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (X.integrableOn_Qint ha ζ).mono_set Ioc_subset_Ioi_self
  have hprimc : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, X.Qint a ζ t) (Icc 0 X.T) := by
    have := intervalIntegral.continuousOn_primitive_interval hQc
    rwa [uIcc_of_le hT.le] at this
  have hfluxc : ContinuousOn (X.pflux a ζ) (Icc 0 X.T) := by
    intro s hs
    rcases hs.1.lt_or_eq with hs0 | hs0
    · exact (X.continuousAt_pflux ha ζ hs0).continuousWithinAt
    · subst hs0
      have h1 : ContinuousWithinAt (X.pflux a ζ) (Ioi 0) 0 := by
        rw [ContinuousWithinAt, X.pflux_zero ha]; exact X.tendsto_pflux_zero ha ζ
      exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
  have hHc : ContinuousOn H (Icc 0 X.T) := hprimc.sub hfluxc
  have hHd : ∀ s ∈ Ioo 0 X.T, HasDerivAt H (X.bulkJ a ζ s) s := fun s hs => by
    have := (X.hasDerivAt_primQ ha ζ le_rfl hs.1.le hs.1).sub
      (X.hasDerivAt_pflux_inner ha ζ hs)
    convert this using 1; ring
  have hpos1 : ∀ s ∈ Ioo 0 X.T, 0 ≤ X.bulkJ a ζ s := fun s hs => X.bulkJ_nonneg ha ζ hs.1
  have hint1 : IntegrableOn (X.bulkJ a ζ) (Ioc 0 X.T) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hHc hHd hpos1
  have hval1 := integral_eq_sub_of_hasDerivAt_of_le hT.le hHc hHd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hint1)
  have hH0 : H 0 = 0 := by simp [hHdef, X.pflux_zero ha]
  rw [hH0, sub_zero] at hval1
  -- the outer piece `[T, ∞)`
  set H₂ : ℝ → ℝ := fun x => (∫ t in X.T..x, X.Qint a ζ t) - X.pflux a ζ x with hH₂def
  have hcont2 : ContinuousWithinAt H₂ (Ici X.T) X.T :=
    ((X.hasDerivAt_primQ ha ζ hT.le le_rfl hT).continuousAt.sub
      (X.continuousAt_pflux ha ζ hT)).continuousWithinAt
  have hderiv2 : ∀ s ∈ Ioi X.T, HasDerivAt H₂ (X.bulkJ a ζ s) s := fun s hs => by
    have := (X.hasDerivAt_primQ ha ζ hT.le (le_of_lt hs) (lt_trans hT hs)).sub
      (X.hasDerivAt_pflux_outer ha ζ hs)
    convert this using 1; ring
  have hpos2 : ∀ s ∈ Ioi X.T, 0 ≤ X.bulkJ a ζ s := fun s hs =>
    X.bulkJ_nonneg ha ζ (lt_trans hT hs)
  have hlim2 : Tendsto H₂ atTop (𝓝 ((∫ s in Ioi X.T, X.Qint a ζ s) - Φ)) :=
    (intervalIntegral_tendsto_integral_Ioi X.T
      ((X.integrableOn_Qint ha ζ).mono_set (Ioi_subset_Ioi hT.le)) tendsto_id).sub
      (X.tendsto_pflux_atTop ha ζ)
  have hint2 := integrableOn_Ioi_deriv_of_nonneg hcont2 hderiv2 hpos2 hlim2
  have hval2 := integral_Ioi_of_hasDerivAt_of_nonneg hcont2 hderiv2 hpos2 hlim2
  have hH₂T : H₂ X.T = -X.pflux a ζ X.T := by simp [hH₂def]
  rw [hH₂T] at hval2
  have hintB : IntegrableOn (X.bulkJ a ζ) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT.le]; exact hint1.union hint2
  refine ⟨hintB, ?_⟩
  have hsplitB := intervalIntegral.integral_interval_add_Ioi hintB hint2
  have hsplitQ := intervalIntegral.integral_interval_add_Ioi (X.integrableOn_Qint ha ζ)
    ((X.integrableOn_Qint ha ζ).mono_set (Ioi_subset_Ioi hT.le))
  rw [← hsplitB, ← hsplitQ, hval1, hval2]
  simp only [hHdef]
  ring

end PiconeRay

end IsoRay

/-! ## 6. The sky: a zero-impact shear-free cone and the derivation of `SquaresHyp` -/

open NullPenrose.Matrix2x2 NullPenrose.Squares NullPenrose.SphereCalculus
  NullPenrose.CoframeTransport

/-- Two-dimensional Euclidean fibre for the normalized connection `𝔴` and the current `J_m`. -/
abbrev V2 := EuclideanSpace ℝ (Fin 2)

/-- **A zero-impact, shear-free one-break cone with its appended tail.** Each sky direction
carries an `IsoRay` (focusing `r'' = -j r` up to the break, the tail `r = s + u` beyond it); the
normalized connection `𝔴 = w`, the energy density `e ≥ 0` and the current `J_m` obey the dominant
energy cone `|J_m|² ≤ 4 j e` (`eq:cone`). The comparison is `b = 0` with length `a`, and the only
fitting hypotheses are the two equations of `eq:fit`: `⟨c⟩ = ⟨u⟩` (with `c(a, 0) = a`) and
`M⁺ = ζ` (with `M = 𝒯 - Id`, `𝒯 = (∫ k r) Id`). The remaining fields are integrability in `s`
and in the sky direction. -/
structure IsoCone where
  a : ℝ
  ha : 0 < a
  ζ : ℝ
  ray : Sky → IsoRay
  p0 : Sky → ℝ
  w : Sky → ℝ → V2
  e : Sky → ℝ → ℝ
  Jm : Sky → ℝ → V2
  he : ∀ ω s, 0 ≤ e ω s
  hcone : ∀ ω s, ‖Jm ω s‖ ^ 2 ≤ 4 * (ray ω).j s * e ω s
  int_C : ∀ ω, IntegrableOn (fun s => ‖w ω s‖ ^ 2 + (ray ω).r s ^ 2 * e ω s) (Ioi 0)
  /-- `eq:fit`, first equation: `⟨c⟩ = ⟨u⟩` -/
  fit_mean : ∫ _ω, intercept a 0 ∂skyProb = ∫ ω, (ray ω).u ∂skyProb
  /-- `eq:fit`, second equation: `M⁺ = ζ` -/
  fit_plus : ∀ ω, (ray ω).Tmom a - 1 = ζ
  int_u : Integrable (fun ω => (ray ω).u) skyProb
  int_ri : Integrable (fun ω => (ray ω).r 0 ^ 2) skyProb
  int_p0 : Integrable (fun ω => (ray ω).r 0 ^ 2 * p0 ω) skyProb
  int_Cm : Integrable
    (fun ω => ∫ s in Ioi (0:ℝ), (‖w ω s‖ ^ 2 + (ray ω).r s ^ 2 * e ω s)) skyProb

namespace IsoCone

variable (C : IsoCone)

/-- The current-square energy `𝒞 = ∫ (|𝔴 - 𝔴_*|² + r²(e - J_m(V) + j|V|²))` (`eq:first`), with
`X = 0`, hence `V = 0`, `𝔴_* = 0`. -/
def Cm (ω : Sky) : ℝ := ∫ s in Ioi (0:ℝ), (‖C.w ω s‖ ^ 2 + (C.ray ω).r s ^ 2 * C.e ω s)

/-- The integrand of `𝒞` is the current square of `eq:first` at `V = 0`, `𝔴_* = 0`. -/
lemma Cint_eq (ω : Sky) (s : ℝ) :
    ‖C.w ω s‖ ^ 2 + (C.ray ω).r s ^ 2 * C.e ω s =
      ‖C.w ω s - 0‖ ^ 2 + (C.ray ω).r s ^ 2 *
        (C.e ω s - inner ℝ (C.Jm ω s) (0 : V2) + (C.ray ω).j s * ‖(0 : V2)‖ ^ 2) := by
  simp

lemma Cm_nonneg (ω : Sky) : 0 ≤ C.Cm ω :=
  setIntegral_nonneg measurableSet_Ioi fun s _ => by
    rw [C.Cint_eq]
    exact C_integrand_nonneg ((C.ray ω).hj0 s) (C.he ω s) (C.hcone ω s)

/-- The initial radius `r_i = r(0)`. -/
def ri (ω : Sky) : ℝ := (C.ray ω).r 0

/-- `a∘ = ⟨r_i²⟩^{1/2}`. -/
def aC : ℝ := Real.sqrt (∫ ω, C.ri ω ^ 2 ∂skyProb)

/-- **`eq:flat`**: `2𝓔_* = ⟨u + r_i² p₀ + ∫_0^∞ (|w|_h² + r² e)⟩`. -/
def Estar2 : ℝ := ∫ ω, ((C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω) ∂skyProb

/-- The moment matrix `M = L H + 𝒯 - Id = (𝒯 - 1) Id` at zero impact (`eq:M`). -/
def M (ω : Sky) : M2 := ((C.ray ω).Tmom C.a - 1) • (1 : M2)

/-- The non-matter Picone bulk of each ray. -/
def PicBulk (ω : Sky) : ℝ := ∫ s in Ioi (0:ℝ), (C.ray ω).bulkNM C.a C.ζ s

/-- The per-ray Dirichlet data. -/
def rayD (ω : Sky) : RayDirichlet := (C.ray ω).dir C.a C.ha C.ζ

lemma aC_sq : C.aC ^ 2 = ∫ ω, C.ri ω ^ 2 ∂skyProb :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma mean_u : ∫ ω, (C.ray ω).u ∂skyProb = C.a := by
  rw [← C.fit_mean, intercept_zero]; simp

/-! ### The per-ray identities -/

lemma Qvhat_eq (ω : Sky) :
    (C.rayD ω).Qvhat (C.ζ : ℂ) = ∫ s in Ioi (0:ℝ), (C.ray ω).QΨ C.a s := by
  rw [rayD, IsoRay.dir_Qvhat]
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs =>
    (C.ray ω).QΨ_eq_Qint C.ha (C.fit_plus ω) s hs

lemma Qv_eq (ω : Sky) :
    (C.rayD ω).Qv = (C.rayD ω).Qvhat (C.ζ : ℂ) - 2 * C.a * C.ζ ^ 2 := by
  have h := (C.rayD ω).capacity (C.ζ : ℂ)
  have hL : (C.rayD ω).Lc = 1 / (2 * C.a) := rfl
  rw [hL, Complex.normSq_ofReal] at h
  have := C.ha
  field_simp at h ⊢
  linarith

/-- `prop:green` on each ray: `𝒫(E) = -𝒬(v̂)`. -/
lemma Pp_eq (ω : Sky) : (C.ray ω).Ppoly C.a = -(C.rayD ω).Qvhat (C.ζ : ℂ) := by
  rw [C.Qvhat_eq, (C.ray ω).Ppoly_green C.ha]

/-- `prop:first` on each ray: `𝒫(E) + ∫ f j r² = u - a/2 - r_i²/(2a)`. -/
lemma first_ray (ω : Sky) :
    (C.ray ω).Ppoly C.a + (C.rayD ω).frj = (C.ray ω).u - C.a / 2 - C.ri ω ^ 2 / (2 * C.a) := by
  rw [(C.ray ω).Ppoly_first C.ha, rayD, IsoRay.dir_frj, ri]; ring

/-- `eq:crossG` on each ray: `Re 𝒬(μv̂, z) - Re∫ j v̂̄ ϖ α - 𝒬(v̂) = -ζ(u - a)`. -/
lemma cross_ray (ω : Sky) :
    (C.rayD ω).ReQmuz - (C.rayD ω).jcross - (C.rayD ω).Qvhat (C.ζ : ℂ) =
      -(C.ζ * ((C.ray ω).u - C.a)) := by
  have hR := ((C.ray ω).dir_zero C.ha C.ζ).2.2.1
  rw [rayD, hR, IsoRay.dir_jcross, ← rayD, C.Qvhat_eq, (C.ray ω).QΨ_ibp C.ha, C.fit_plus ω]
  have e : ∫ s in Ioi (0:ℝ), (C.ray ω).j s * (C.ray ω).vh C.a C.ζ s * (C.ray ω).r s =
      ∫ s in Ioi (0:ℝ), (C.ray ω).j s * ((s + C.a) * (C.ray ω).q C.a s) * (C.ray ω).r s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [IsoRay.vh]
    rw [(C.ray ω).pq_eq, C.fit_plus ω, sub_self, zero_mul, sub_zero]
  rw [e]; ring

/-- The integrated Picone identity on each ray, with far flux `(c - u + a/2)|ζ|²`. -/
lemma picone_ray (ω : Sky) :
    (C.rayD ω).Qvhat (C.ζ : ℂ) - (C.rayD ω).Qmuvhat =
      C.PicBulk ω + (C.rayD ω).PicJ + (C.a - (C.ray ω).u + C.a / 2) * C.ζ ^ 2 := by
  have hQm := ((C.ray ω).dir_zero C.ha C.ζ).2.1
  obtain ⟨hint, hP⟩ := (C.ray ω).picone_improper C.ha C.ζ
  have hJ := (C.ray ω).integrableOn_J C.ha C.ζ
  have hNM : IntegrableOn ((C.ray ω).bulkNM C.a C.ζ) (Ioi 0) :=
    (hint.sub hJ).congr_fun (fun s hs => by
      simp only [Pi.sub_apply]; rw [(C.ray ω).bulkJ_eq C.ha C.ζ hs]; ring) measurableSet_Ioi
  have hsplit : ∫ s in Ioi (0:ℝ), (C.ray ω).bulkJ C.a C.ζ s =
      C.PicBulk ω + ∫ s in Ioi (0:ℝ),
        (C.ray ω).j s * (C.ray ω).vh C.a C.ζ s ^ 2 / (s / (s + C.a)) := by
    rw [PicBulk, ← integral_add hNM hJ]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs => (C.ray ω).bulkJ_eq C.ha C.ζ hs
  rw [rayD, IsoRay.dir_Qvhat, hQm, IsoRay.dir_PicJ, sub_zero, hP, hsplit]

/-- The sky integrand of `eq:squares` on each ray, in terms of the measured quantities. -/
lemma integrand_ray (ω : Sky) :
    C.ri ω ^ 2 * C.p0 ω + C.Cm ω +
        ((C.rayD ω).QzMu + C.PicBulk ω + (C.rayD ω).MatSq) +
        Complex.normSq (minus (C.M ω)) / (C.rayD ω).Lc =
      C.ri ω ^ 2 * C.p0 ω + C.Cm ω + 2 * C.ζ * ((C.ray ω).u - C.a) -
        (3 * C.a / 2 - (C.ray ω).u) * C.ζ ^ 2 + ((C.ray ω).u - C.a / 2 -
          C.ri ω ^ 2 / (2 * C.a)) := by
  have hQzMu : (C.rayD ω).QzMu = 0 := ((C.ray ω).dir_zero C.ha C.ζ).2.2.2
  have hminus : minus (C.M ω) = 0 := by
    rw [M, minus_smul]
    have : minus (1 : M2) = 0 := by apply Complex.ext <;> simp [minus]
    rw [this, mul_zero]
  have hmat := (C.rayD ω).matter
  have hpic := C.picone_ray ω
  have hcross := C.cross_ray ω
  have hfirst := C.first_ray ω
  have hgreen := C.Pp_eq ω
  have hQm : (C.rayD ω).Qmuvhat = 0 := ((C.ray ω).dir_zero C.ha C.ζ).2.1
  have hR : (C.rayD ω).ReQmuz = 0 := ((C.ray ω).dir_zero C.ha C.ζ).2.2.1
  rw [hQzMu, hminus, map_zero, zero_div, add_zero, ← hmat]
  rw [hQm, sub_zero] at hpic
  rw [hR] at hcross
  linarith

/-- **`prop:first` averaged over the sky** (`eq:first`, with `⟨r_i²⟩ = a∘²`). -/
lemma first_sky :
    C.Estar2 - (C.a ^ 2 + C.aC ^ 2) / (2 * C.a) =
      ∫ ω, (C.ri ω ^ 2 * C.p0 ω + C.Cm ω + (C.ray ω).Ppoly C.a + (C.rayD ω).frj) ∂skyProb := by
  have hpt : ∀ ω, C.ri ω ^ 2 * C.p0 ω + C.Cm ω + (C.ray ω).Ppoly C.a + (C.rayD ω).frj =
      ((C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω) - C.a / 2 -
        C.ri ω ^ 2 / (2 * C.a) := fun ω => by
    have h := C.first_ray ω
    generalize (C.ray ω).Ppoly C.a = P at h ⊢
    generalize (C.rayD ω).frj = Q at h ⊢
    linarith
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  have i1 : Integrable (fun ω => (C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω) skyProb :=
    (C.int_u.add C.int_p0).add C.int_Cm
  have i2 : Integrable (fun ω => C.ri ω ^ 2 / (2 * C.a)) skyProb := C.int_ri.div_const _
  have i3 : Integrable (fun ω => (C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω - C.a / 2)
      skyProb := i1.sub (integrable_const (C.a / 2))
  have e1 := integral_sub i3 i2
  have e2 := integral_sub i1 (integrable_const (μ := skyProb) (C.a / 2))
  have e3 : ∫ ω, C.ri ω ^ 2 / (2 * C.a) ∂skyProb = C.aC ^ 2 / (2 * C.a) := by
    rw [MeasureTheory.integral_div, C.aC_sq]
  have e4 : ∫ _ω : Sky, C.a / 2 ∂skyProb = C.a / 2 := by simp
  rw [e1, e2, e3, e4]
  have hE : C.Estar2 = ∫ ω, ((C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω) ∂skyProb := rfl
  rw [hE]
  have := C.ha
  field_simp
  ring

/-- **Every field of `FittedCone` is derived** for a zero-impact shear-free cone: `first`
(`prop:first`, `Ppoly_first`), `green` (`prop:green`, `Ppoly_green`), `cross` (`eq:crossG`,
`QΨ_ibp` and `⟨u⟩ = a`), `picone` (the improper Picone identity, `picone_improper`), and the
integrability of the sky integrand (from the per-ray identities). -/
def toFittedCone : FittedCone where
  a := C.a
  ha := C.ha
  b := fun _ => 0
  hb := contDiff_const
  htan := fun x _ => by simp
  hsub := fun θ φ => by rw [(zero_field_sky θ φ).1]; exact SkyDivergence.dc_sq_pos C.ha
  ζ := (C.ζ : ℂ)
  aC := C.aC
  Estar2 := C.Estar2
  u := fun ω => (C.ray ω).u
  ri := C.ri
  p0 := C.p0
  Cm := C.Cm
  Pp := fun ω => (C.ray ω).Ppoly C.a
  PicBulk := C.PicBulk
  M := C.M
  ray := C.rayD
  hLc := fun ω => by
    rw [(zero_field_sky ω.1 ω.2).1, Real.sqrt_zero, BochnerFit.Lker_zero C.ha]; rfl
  first := C.first_sky
  green := fun ω => by
    have hQz : (C.rayD ω).Qz = 0 := ((C.ray ω).dir_zero C.ha C.ζ).1
    show (C.ray ω).Ppoly C.a = (C.rayD ω).Qz - (C.rayD ω).Qv - (C.M ω).det / (C.rayD ω).Lc +
      (intercept C.a (Real.sqrt (sqS (fun _ => 0) ω.1 ω.2)) - C.a -
        divS (fun _ => 0) ω.1 ω.2 + Lker C.a (Real.sqrt (sqS (fun _ => 0) ω.1 ω.2)) *
          detS (fun _ => 0) ω.1 ω.2)
    rw [(zero_field_sky ω.1 ω.2).1, (zero_field_sky ω.1 ω.2).2.1,
      (zero_field_sky ω.1 ω.2).2.2, Real.sqrt_zero, intercept_zero]
    rw [hQz, C.Pp_eq ω, C.Qv_eq ω]
    have hdet : (C.M ω).det = C.ζ ^ 2 := by
      rw [M, Matrix.det_smul, Matrix.det_one, C.fit_plus ω]; simp
    rw [hdet]
    have hL : (C.rayD ω).Lc = 1 / (2 * C.a) := rfl
    rw [hL]
    have := C.ha
    field_simp
    ring
  fit_mean := by
    simp_rw [(zero_field_sky _ _).1, Real.sqrt_zero]
    exact C.fit_mean
  fit_plus := fun ω => by
    rw [M, plus_smul, C.fit_plus ω]
    have : plus (1 : M2) = 1 := by apply Complex.ext <;> simp [plus]
    rw [this, mul_one]
  cross := by
    show ∫ ω, ((C.rayD ω).ReQmuz - (C.rayD ω).jcross - (C.rayD ω).Qvhat (C.ζ : ℂ)) ∂skyProb = 0
    simp_rw [C.cross_ray]
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_const_mul,
      integral_sub C.int_u (integrable_const C.a), C.mean_u, MeasureTheory.integral_const]
    simp
  picone := fun ω => by
    rw [C.picone_ray ω, (zero_field_sky ω.1 ω.2).1, Real.sqrt_zero, intercept_zero,
      Complex.normSq_ofReal]
    ring
  int_integrand := by
    simp_rw [C.integrand_ray]
    exact ((((C.int_p0.add C.int_Cm).add ((C.int_u.sub (integrable_const _)).const_mul _)).sub
      (((integrable_const _).sub C.int_u).mul_const _)).add
      ((C.int_u.sub (integrable_const _)).sub (C.int_ri.div_const _)))
  int_cross := by
    simp_rw [C.cross_ray]
    exact ((C.int_u.sub (integrable_const _)).const_mul _).neg
  int_u := C.int_u

/-- **`SquaresHyp` from the physical equations and the two fitting equations** (zero impact,
shear-free inner region, appended tail): no analytic field is postulated. -/
theorem squaresHyp :
    SquaresHyp skyProb C.toFittedCone.toRayData C.a C.aC (C.ζ : ℂ) C.Estar2 :=
  C.toFittedCone.squaresHyp

/-- **`eq:squares`** for a zero-impact shear-free cone. -/
theorem thm_squares :
    C.Estar2 - C.aC = (C.a - C.aC) ^ 2 / (2 * C.a) + C.a / 2 * Complex.normSq (C.ζ : ℂ) +
      ∫ ω, C.toFittedCone.toRayData.integrand ω ∂skyProb :=
  Squares.thm_squares C.squaresHyp

lemma PicBulk_nonneg (ω : Sky) : 0 ≤ C.PicBulk ω :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs =>
    Picone.bulk_nonneg (F_R0_pos C.ha hs) le_rfl

/-- **`2𝓔_* ≥ a∘`** whenever `p₀ ≥ 0`. -/
theorem energy_ge (hp0 : ∀ ω, 0 ≤ C.p0 ω) : C.aC ≤ C.Estar2 :=
  C.toFittedCone.energy_ge hp0 C.Cm_nonneg C.PicBulk_nonneg fun ω s _ => (C.ray ω).hj0 s

end IsoCone

/-! ## A strict witness

All rays coincide: on `[0,1]` the inner radius `r = s + 1 - (1-s)²/2` focuses with
`j = 1/r > 0` (so `r'' = -j r`), and on `[1,∞)` it is the tail `r = s + 1`. Then `u = 1 = a = c`
fits `⟨c⟩ = ⟨u⟩`, `r_i = 1/2`, `a∘ = 1/2` and `2𝓔_* = ⟨u⟩ = 1`, so the inequality is strict. -/

/-- `(x₊)²` is differentiable with derivative `2 x₊`. -/
lemma hasDerivAt_maxsq (x : ℝ) : HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h : (fun y : ℝ => max y 0 ^ 2) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [max_eq_right hy.le]; ring
    rw [max_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h
  · have h1 : HasDerivWithinAt (fun y : ℝ => max y 0 ^ 2) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Iic 0) (0:ℝ)).congr
        (fun y hy => by rw [max_eq_right hy]; ring) (by simp)
    have h2 : HasDerivWithinAt (fun y : ℝ => max y 0 ^ 2) 0 (Ici 0) 0 := by
      have h : HasDerivWithinAt (fun y : ℝ => y ^ 2) 0 (Ici 0) 0 := by
        simpa using (hasDerivAt_pow 2 (0:ℝ)).hasDerivWithinAt (s := Ici 0)
      exact h.congr (f₁ := fun y : ℝ => max y 0 ^ 2)
        (fun y hy => by rw [max_eq_left hy]) (by simp)
    have h := h1.union h2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    simpa using h
  · have h : (fun y : ℝ => max y 0 ^ 2) =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [max_eq_left (le_of_lt hy)]
    rw [max_eq_left hx.le]
    convert ((hasDerivAt_id' x).fun_pow 2).congr_of_eventuallyEq h using 1
    simp

/-- The witness inner radius `r = s + 1 - ((1-s)₊)²/2`. -/
def wr (s : ℝ) : ℝ := s + 1 - max (1 - s) 0 ^ 2 / 2

/-- Its derivative `r' = 1 + (1-s)₊`. -/
def wr₁ (s : ℝ) : ℝ := 1 + max (1 - s) 0

/-- The witness focusing density `j = 1/r` on `[0,1]`, zero elsewhere. -/
def wj : ℝ → ℝ := Set.indicator (Icc 0 1) fun s => 1 / wr s

lemma hasDerivAt_wr (s : ℝ) : HasDerivAt wr (wr₁ s) s := by
  have h := (hasDerivAt_maxsq (1 - s)).comp s ((hasDerivAt_id' s).const_sub 1)
  have h2 := ((hasDerivAt_id' s).add_const 1).sub (h.div_const 2)
  convert h2 using 1
  · funext t
    simp only [wr, Pi.sub_apply, Function.comp_apply]
  · simp only [wr₁]; ring

lemma wr_ge {s : ℝ} (hs : 0 ≤ s) : s + 1 / 2 ≤ wr s := by
  unfold wr
  have h0 : 0 ≤ max (1 - s) 0 := le_max_right _ _
  have h1 : max (1 - s) 0 ≤ 1 := max_le (by linarith) zero_le_one
  nlinarith

lemma wr_zero : wr 0 = 1 / 2 := by norm_num [wr]

/-- The witness ray: focusing on `[0,1]`, tail `r = s + 1` beyond. -/
def witnessRay : IsoRay where
  T := 1
  hT := one_pos
  u := 1
  r := wr
  r₁ := wr₁
  j := wj
  hr := fun s _ => hasDerivAt_wr s
  hr₁c := by unfold wr₁; fun_prop
  hfocus := fun s hs => by
    have hev : wr₁ =ᶠ[𝓝 s] fun t => 2 - t := by
      filter_upwards [Iio_mem_nhds hs.2] with t ht
      simp only [wr₁]; rw [max_eq_left (by rw [mem_Iio] at ht; linarith)]; ring
    have hpos : 0 < wr s := by linarith [wr_ge hs.1.le, hs.1]
    have hj : wj s * wr s = 1 := by
      rw [wj, Set.indicator_of_mem (Ioo_subset_Icc_self hs)]
      field_simp
    rw [hj]
    exact ((hasDerivAt_id' s).const_sub 2).congr_of_eventuallyEq hev
  hjc := by
    have hc : ContinuousOn (fun s => 1 / wr s) (Icc 0 1) :=
      continuousOn_const.div (fun s _ => (hasDerivAt_wr s).continuousAt.continuousWithinAt)
        fun s hs => by linarith [wr_ge hs.1, hs.1]
    exact hc.congr fun s hs => Set.indicator_of_mem hs _
  hj0 := Set.indicator_nonneg fun t ht => div_nonneg zero_le_one (by linarith [wr_ge ht.1, ht.1])
  hjtail := fun s hs => Set.indicator_of_notMem (fun h => by linarith [h.2]) _
  htail := fun s hs => by simp only [wr]; rw [max_eq_right (by linarith)]; ring
  hpos := fun s hs => by linarith [wr_ge hs]

/-- The witness cone: every ray is `witnessRay`, `a = 1`, no transverse data. -/
def witnessCone : IsoCone where
  a := 1
  ha := one_pos
  ζ := witnessRay.Tmom 1 - 1
  ray := fun _ => witnessRay
  p0 := fun _ => 0
  w := fun _ _ => 0
  e := fun _ _ => 0
  Jm := fun _ _ => 0
  he := fun _ _ => le_rfl
  hcone := fun _ _ => by simp
  int_C := fun _ => by simp
  fit_mean := by
    show ∫ _ω, intercept 1 0 ∂skyProb = ∫ _ω, (1:ℝ) ∂skyProb
    rw [intercept_zero]
  fit_plus := fun _ => rfl
  int_u := integrable_const _
  int_ri := integrable_const _
  int_p0 := integrable_const _
  int_Cm := integrable_const _

lemma witnessCone_aC : witnessCone.aC = 1 / 2 := by
  show Real.sqrt (∫ _ω, wr 0 ^ 2 ∂skyProb) = 1 / 2
  rw [wr_zero]
  simp only [MeasureTheory.integral_const, probReal_univ, one_smul]
  exact Real.sqrt_sq (by norm_num)

lemma witnessCone_Estar2 : witnessCone.Estar2 = 1 := by
  show ∫ _ω, ((1:ℝ) + wr 0 ^ 2 * 0 +
    ∫ s in Ioi (0:ℝ), (‖(0:V2)‖ ^ 2 + wr s ^ 2 * 0)) ∂skyProb = 1
  simp

/-- **Strict non-vacuity witness.** A zero-impact cone whose inner region genuinely focuses
(`j(1/2) > 0`, `r_i = 1/2 ≠ a`) meets every hypothesis of `IsoCone`; `SquaresHyp` is derived for it
by `IsoCone.squaresHyp`, `p₀ ≥ 0` holds, and `2𝓔_* = 1 > 1/2 = a∘` strictly. -/
theorem exists_isoCone_strict :
    ∃ C : IsoCone, (∀ ω, 0 ≤ C.p0 ω) ∧ (∀ ω, 0 < (C.ray ω).j (1 / 2)) ∧
      (∀ ω, C.ri ω ≠ C.a) ∧ C.aC < C.Estar2 := by
  refine ⟨witnessCone, fun _ => le_rfl, fun _ => ?_, fun _ => ?_, ?_⟩
  · show 0 < wj (1 / 2)
    rw [wj, Set.indicator_of_mem (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)]
    exact one_div_pos.mpr (by linarith [wr_ge (by norm_num : (0:ℝ) ≤ 1 / 2)])
  · show wr 0 ≠ 1
    rw [wr_zero]; norm_num
  · rw [witnessCone_aC, witnessCone_Estar2]; norm_num

end

end NullPenrose.PerRayDerivations
