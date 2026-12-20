module

public import NullPenrose.SharpnessAndBochner

/-!
# Lemma 10 (`lem:apriori`) with uniform constants from the raw `eq:crit2` bound

`SharpnessAndBochner.fixed_point_apriori` derives the scale bound `A_*` and the subcritical gap
`δ_*` of Lemma 10 from a **sky-constant** moment bound `|𝒯⁺ - 1|/L ≤ 1/L + κ`. The manuscript
instead has only the pointwise `eq:crit2` bound `|𝒯⁺ - 1|/L ≤ 1/L + C₂ a N_c + C₁ C_E`, whose
right side varies over the sky through `N_c = 1 + |log Δ_c|`, and it confines `ζ` by averaging
(`DelayAndDegree.apriori_confinement_of_crit2`). This module closes that gap.

* `delta_max_ge`: the photon-sphere argument of `lem:apriori` (`eq:crit3`, the trace source at
  the maximum, the Bochner bound `|F| ≤ 3M_E`) gives `Δ_c(a, d_max) ≥ Δ_Z(ū, M_E, Z)` from **any**
  bound `|ζ| ≤ Z`; `a_le_amax_of_fit` gives `a ≤ a_max(ū, M_E)` from the Bochner record alone.
* `RawFitData`: the fixed-point record of `BochnerFit.FitData` with the sky-constant `κ` replaced
  by the raw pointwise `eq:crit2` bound; `RawFitData.confinement` gives `ū ≤ a ≤ A_*`,
  `|ζ| ≤ Z_*`, `d ≤ 3M_E` and the uniform gap `Δ_c ≥ δ_*` in every direction.
* `fixed_point_apriori_from_raw_crit2`: for a `C²` tangent fixed-point field with the hypotheses
  of `SharpnessAndBochner.fixed_point_apriori` but **no** `κ` — only the raw `eq:crit2` bound with
  `C₂ = 6000`, `C₁ = 700` of Lemma 9 — every fixed point satisfies `ū ≤ a ≤ A_*(ū, C_E)`,
  `|ζ| ≤ Z_*(ū, C_E)` and `Δ_c(a, |b|) ≥ δ_*(ū, C_E) > 0` on the whole sky. The constants depend
  only on `ū` and `C_E`. `fixed_point_apriori_from_coframe` and
  `fixed_point_apriori_from_coframe_M2` derive the `eq:crit2` input from coframe bounds
  `|E - s Id| ≤ C_E` (diagonal and general `2 × 2` coframes).
* `crit2_moment_bounds_measurable` (and `_M2`): for `AEStronglyMeasurable` bounded perturbations
  the integrands of the coframe moments are genuinely `IntegrableOn (Ioi a)`, so the Bochner
  integrals defining `Tcof`/`TcofM` are not junk values, and the `eq:crit2` bound holds.
-/

@[expose] public section

namespace NullPenrose.Lemma10Uniformity

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.DelayAndDegree NullPenrose.BochnerFit
  NullPenrose.SphereCalculus

/-! ## 1. The gap `δ_*` from a bound on `ζ`, and the scale `A_*` -/

/-- The uniform subcritical gap for a bound `|ζ| ≤ Z`. -/
def ΔZ (ubar ME Z : ℝ) : ℝ := min (1 / 1000) (Real.exp (-(3 * (1 + Z) + 128 * ME / ubar)))

lemma ΔZ_pos (ubar ME Z : ℝ) : 0 < ΔZ ubar ME Z := lt_min (by norm_num) (Real.exp_pos _)

/-- **The subcritical gap at the maximum from any bound on `ζ`** (the photon-sphere step of
`lem:apriori`): if `Δ_c(a, d_max) < 1/1000` then `eq:crit3` makes the moment
`∫ K s/(DL) ≥ (a/32) log(1/Δ_c)`, while the trace source at the maximum and the Bochner bound
`F ≥ -3M_E` cap it by `2(1 + Z)(343a/8000) + 4M_E`. -/
theorem delta_max_ge {a ubar ME Z dmax F C nF mC Fθ Cθ mkm err : ℝ} {ζ : ℂ}
    (hu : 0 < ubar) (hua : ubar ≤ a) (hsub : Subcrit a dmax)
    (hB : BochnerMax dmax F C nF mC Fθ Cθ ME) (hz : ‖ζ‖ ≤ Z)
    (htrace : F = 2 * (1 + ζ.re) / Lker a dmax - (momentK a dmax + mkm) + err)
    (hmk : 0 ≤ mkm) (herr : |err| ≤ ME) : ΔZ ubar ME Z ≤ Δc a dmax := by
  have ha := hsub.ha
  have hΔp := hsub.Δpos
  by_contra hlt
  push Not at hlt
  have hthr : Δc a dmax ≤ 1 / 1000 := le_trans hlt.le (min_le_left _ _)
  have hmom := hsub.momentK_ge hthr
  have hL := hsub.Lker_ge_crit (by linarith)
  have hLp := hsub.Lker_pos
  have hF := bochner_FC_le hB
  have hre : 1 + ζ.re ≤ 1 + Z := by
    have := Complex.re_le_norm ζ; linarith
  have hZ0 : 0 ≤ 1 + Z := by
    have := norm_nonneg ζ; linarith
  have hinvL : 1 / Lker a dmax ≤ 343 * a / 8000 := by
    rw [div_le_iff₀ hLp]
    have h1 : 1 ≤ 343 * a * Δc a dmax / 8 * Lker a dmax := by
      rw [div_le_iff₀ (by positivity)] at hL
      nlinarith
    nlinarith
  have hbound : momentK a dmax ≤ 2 * (1 + Z) * (343 * a / 8000) + 4 * ME := by
    have h1 : 2 * (1 + ζ.re) / Lker a dmax ≤ 2 * (1 + Z) * (343 * a / 8000) := by
      calc 2 * (1 + ζ.re) / Lker a dmax = 2 * (1 + ζ.re) * (1 / Lker a dmax) := by ring
        _ ≤ 2 * (1 + Z) * (1 / Lker a dmax) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 2 * (1 + Z) * (343 * a / 8000) :=
            mul_le_mul_of_nonneg_left hinvL (by linarith)
    have : err ≤ ME := le_trans (le_abs_self _) herr
    linarith [neg_abs_le F, abs_nonneg C]
  have hME : 0 ≤ ME := le_trans (abs_nonneg _) herr
  have hlog : Real.log (1 / Δc a dmax) ≤ 3 * (1 + Z) + 128 * ME / ubar := by
    have h1 : a / 32 * Real.log (1 / Δc a dmax) ≤
        2 * (1 + Z) * (343 * a / 8000) + 4 * ME := le_trans hmom hbound
    have h2 : Real.log (1 / Δc a dmax) ≤
        (2 * (1 + Z) * (343 * a / 8000) + 4 * ME) / (a / 32) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : (2 * (1 + Z) * (343 * a / 8000) + 4 * ME) / (a / 32) =
        2744 / 1000 * (1 + Z) + 128 * ME / a := by
      field_simp; ring
    have h4 : 128 * ME / a ≤ 128 * ME / ubar :=
      div_le_div_of_nonneg_left (by positivity) hu hua
    nlinarith
  have hexp : Real.exp (-(3 * (1 + Z) + 128 * ME / ubar)) ≤ Δc a dmax := by
    rw [one_div, Real.log_inv] at hlog
    calc Real.exp (-(3 * (1 + Z) + 128 * ME / ubar))
        ≤ Real.exp (Real.log (Δc a dmax)) := Real.exp_le_exp.2 (by linarith)
      _ = Δc a dmax := Real.exp_log hΔp
  have : ΔZ ubar ME Z ≤ Δc a dmax := le_trans (min_le_right _ _) hexp
  linarith

/-- The gap is monotone: a smaller impact has a larger gap. -/
lemma Δc_anti {a d dmax : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d ≤ dmax) :
    Δc a dmax ≤ Δc a d := by
  have hsq : d ^ 2 ≤ dmax ^ 2 := pow_le_pow_left₀ hd0 hd 2
  unfold Δc
  have : 0 < dc a ^ 2 := by have := dc_pos ha; positivity
  have : d ^ 2 / dc a ^ 2 ≤ dmax ^ 2 / dc a ^ 2 := div_le_div_of_nonneg_right hsq this.le
  linarith

section Sky

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `ū ≤ a` from `⟨c⟩ = ū`, since `c ≤ a` on every ray. -/
theorem ubar_le_of_fit {a ubar : ℝ} {d : Ω → ℝ} (sub : ∀ ω, Subcrit a (d ω))
    (int_c : Integrable (fun ω => intercept a (d ω)) P)
    (fit : ∫ ω, intercept a (d ω) ∂P = ubar) : ubar ≤ a := by
  rw [← fit]
  have : ∫ ω, intercept a (d ω) ∂P ≤ ∫ _ω, a ∂P :=
    integral_mono int_c (integrable_const _) (fun ω => (sub ω).intercept_le)
  simpa using this

/-- **The scale bound `a ≤ a_max(ū, M_E)`** from the Bochner record at the maximum: either
`d_max > a` (then `a < d_max ≤ 3M_E`) or the quadratic delay bound and `⟨c⟩ = ū` give
`a ≤ ū + 18M_E²/ū`. No moment bound is used. -/
theorem a_le_amax_of_fit {a ubar ME dmax F C nF mC Fθ Cθ : ℝ} {d : Ω → ℝ} (hu : 0 < ubar)
    (sub : ∀ ω, Subcrit a (d ω)) (int_c : Integrable (fun ω => intercept a (d ω)) P)
    (fit : ∫ ω, intercept a (d ω) ∂P = ubar) (hmax : ∀ ω, d ω ≤ dmax)
    (hB : BochnerMax dmax F C nF mC Fθ Cθ ME) : a ≤ amax ubar ME := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have ha := (sub ω₀).ha
  have hd := bochner_d_le hB
  have hME : 0 ≤ ME := by linarith [hB.hd]
  have hua := ubar_le_of_fit sub int_c fit
  unfold amax
  by_cases hda : dmax ≤ a
  · apply le_max_of_le_right
    have hpt : ∀ ω, a - intercept a (d ω) ≤ 18 * ME ^ 2 / a := fun ω => by
      have hdo := hmax ω
      have hd0 := (sub ω).hd0
      have h1 := (sub ω).delay_quadratic (le_trans hdo hda)
      have h2 : d ω ^ 2 ≤ (3 * ME) ^ 2 := pow_le_pow_left₀ hd0 (le_trans hdo hd) 2
      calc a - intercept a (d ω) ≤ 2 * d ω ^ 2 / a := h1
        _ ≤ 2 * (3 * ME) ^ 2 / a := by gcongr
        _ = 18 * ME ^ 2 / a := by ring
    have hint : ∫ ω, (a - intercept a (d ω)) ∂P ≤ ∫ _ω, 18 * ME ^ 2 / a ∂P :=
      integral_mono ((integrable_const _).sub int_c) (integrable_const _) hpt
    rw [integral_sub (integrable_const _) int_c, fit] at hint
    simp at hint
    have : 18 * ME ^ 2 / a ≤ 18 * ME ^ 2 / ubar :=
      div_le_div_of_nonneg_left (by positivity) hu hua
    linarith
  · apply le_max_of_le_left
    push Not at hda
    linarith

end Sky

/-! ## 2. Fixed-point records with the raw `eq:crit2` bound -/

/-- **A homotopy fixed point with the raw pointwise `eq:crit2` bound**: the record
`BochnerFit.FitData` with its sky-constant moment bound `κ` replaced by
`|𝒯⁺ - 1|/L ≤ 1/L + C₂ a N_c + C₁ C_E`, whose right side varies over the sky. -/
structure RawFitData (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) where
  a : ℝ
  ubar : ℝ
  ME : ℝ
  C₁ : ℝ
  C₂ : ℝ
  CE : ℝ
  d : Ω → ℝ
  ζ : ℂ
  Tplus : Ω → ℂ
  dmax : ℝ
  F : ℝ
  C : ℝ
  nF : ℝ
  mC : ℝ
  Fθ : ℝ
  Cθ : ℝ
  mkm : ℝ
  err : ℝ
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
  /-- the raw pointwise `eq:crit2` bound -/
  crit2 : ∀ ω, ‖(Tplus ω - 1) / (Lker a (d ω) : ℂ)‖ ≤
    1 / Lker a (d ω) + (C₂ * a * Nc a (d ω) + C₁ * CE)
  hmax : ∀ ω, d ω ≤ dmax
  sub_max : Subcrit a dmax
  bochner : BochnerMax dmax F C nF mC Fθ Cθ ME
  /-- the trace source at the maximum -/
  trace : F = 2 * (1 + ζ.re) / Lker a dmax - (momentK a dmax + mkm) + err
  hmk : 0 ≤ mkm
  herr : |err| ≤ ME

/-- The `ζ`-bound `1 + 10e⁹C₂ + 2e⁹C₁C_E/ū` of `apriori_confinement_of_crit2`. -/
def Zcrit (C₁ C₂ ubar CE : ℝ) : ℝ := 1 + 10 * Real.exp 9 * C₂ + 2 * Real.exp 9 * C₁ * CE / ubar

namespace RawFitData

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : RawFitData Ω P)

/-- The `CritFit` record underlying `X`. -/
def toCritFit : CritFit Ω P where
  a := X.a
  ubar := X.ubar
  C₁ := X.C₁
  C₂ := X.C₂
  CE := X.CE
  d := X.d
  ζ := X.ζ
  Tplus := X.Tplus
  sub := X.sub
  hu := X.hu
  hC₁ := X.hC₁
  hC₂ := X.hC₂
  hCE := X.hCE
  meas_c := X.meas_c
  int_c := X.int_c
  int_invL := X.int_invL
  int_T := X.int_T
  fit := X.fit
  homotopy := X.homotopy
  crit2 := X.crit2

variable [IsProbabilityMeasure P]

/-- `|ζ| ≤ Z_crit`, by averaging the raw `eq:crit2` bound. -/
theorem zeta_le : ‖X.ζ‖ ≤ Zcrit X.C₁ X.C₂ X.ubar X.CE :=
  apriori_confinement_of_crit2 X.toCritFit

theorem ubar_le_a : X.ubar ≤ X.a := ubar_le_of_fit X.sub X.int_c X.fit

theorem a_le_amax : X.a ≤ amax X.ubar X.ME :=
  a_le_amax_of_fit X.hu X.sub X.int_c X.fit X.hmax X.bochner

theorem Δ_max_ge : ΔZ X.ubar X.ME (Zcrit X.C₁ X.C₂ X.ubar X.CE) ≤ Δc X.a X.dmax :=
  delta_max_ge X.hu X.ubar_le_a X.sub_max X.bochner X.zeta_le X.trace X.hmk X.herr

/-- **Lemma 10 from the raw `eq:crit2` bound.** Every fixed point is confined to
`ū ≤ a ≤ a_max(ū, M_E)`, has `|ζ| ≤ Z_crit`, `d ≤ 3M_E`, and the uniform subcritical gap
`Δ_c(a, d(ω)) ≥ Δ_Z(ū, M_E, Z_crit) > 0` in every direction. -/
theorem confinement :
    X.ubar ≤ X.a ∧ X.a ≤ amax X.ubar X.ME ∧ ‖X.ζ‖ ≤ Zcrit X.C₁ X.C₂ X.ubar X.CE ∧
      (∀ ω, X.d ω ≤ 3 * X.ME) ∧
      ∀ ω, ΔZ X.ubar X.ME (Zcrit X.C₁ X.C₂ X.ubar X.CE) ≤ Δc X.a (X.d ω) :=
  ⟨X.ubar_le_a, X.a_le_amax, X.zeta_le, fun ω => le_trans (X.hmax ω) (bochner_d_le X.bochner),
    fun ω => le_trans X.Δ_max_ge (Δc_anti X.sub_max.ha (X.sub ω).hd0 (X.hmax ω))⟩

end RawFitData

/-! ## 3. Lemma 10 at a fixed point, with constants depending only on `ū` and `C_E` -/

/-- The upper scale `A_*(ū, C_E) = a_max(ū, C_E)`. -/
def Astar (ubar CE : ℝ) : ℝ := amax ubar CE

/-- The `ζ`-bound `Z_*(ū, C_E) = 1 + 6·10⁴ e⁹ + 1400 e⁹ C_E/ū` (`C₂ = 6000`, `C₁ = 700`). -/
def Zstar (ubar CE : ℝ) : ℝ := Zcrit 700 6000 ubar CE

/-- The uniform subcritical gap `δ_*(ū, C_E)`. -/
def deltaStar (ubar CE : ℝ) : ℝ := ΔZ ubar CE (Zstar ubar CE)

lemma Astar_pos {ubar : ℝ} (hu : 0 < ubar) (CE : ℝ) : 0 < Astar ubar CE := by
  unfold Astar amax
  exact lt_of_lt_of_le (by positivity : 0 < ubar + 18 * CE ^ 2 / ubar) (le_max_right _ _)

lemma Zstar_pos {ubar CE : ℝ} (hu : 0 < ubar) (hCE : 0 ≤ CE) : 0 < Zstar ubar CE := by
  unfold Zstar Zcrit; positivity

lemma deltaStar_pos (ubar CE : ℝ) : 0 < deltaStar ubar CE := ΔZ_pos _ _ _

section FixedPoint

variable {b : V3 → V3} (hb : ContDiff ℝ 2 b) (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
include hb htan

/-- **Lemma 10 at a fixed point from the raw `eq:crit2` bound, general constants.** The
hypotheses of `SharpnessAndBochner.fixed_point_apriori` with the sky-constant `κ` replaced by
`|𝒯⁺ - 1|/L ≤ 1/L + C₂ a N_c + C₁ C_E`. -/
theorem fixed_point_apriori_of_crit2 {Sd Sc : V3 × V3 → ℝ} {CE C₁ C₂ : ℝ}
    (hSd : ∀ p, DifferentiableAt ℝ Sd p) (hSc : ∀ p, DifferentiableAt ℝ Sc p)
    (hfixd : ∀ x ∈ S2, divA b x = Sd (x, b x)) (hfixc : ∀ x ∈ S2, curlA b x = Sc (x, b x))
    (hCE : ∀ x ∈ S2, ∀ e₁ e₂ : V3, Frame e₁ e₂ x → ∀ d : ℝ, 0 ≤ d →
      |fderiv ℝ Sd (x, d • e₁) (e₁, -d • x)| + |fderiv ℝ Sc (x, d • e₁) (e₂, 0)| +
        |fderiv ℝ Sd (x, d • e₁) (0, d • e₂)| + |fderiv ℝ Sc (x, d • e₁) (0, d • e₂)| ≤ CE)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCE0 : 0 ≤ CE)
    {a ubar mkm err : ℝ} {ζ : ℂ} {Tplus : ℝ × ℝ → ℂ}
    (ha : 0 < a) (hsub : ∀ x ∈ S2, Real.sqrt (b x ⬝ᵥ b x) < dc a) (hu : 0 < ubar)
    (meas_c : Measurable fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2)))
    (int_c : Integrable (fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_invL : Integrable (fun ω : ℝ × ℝ => 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_T : Integrable
      (fun ω : ℝ × ℝ => (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)) skyProb)
    (fit : ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb = ubar)
    (homotopy : ((∫ ω : ℝ × ℝ, 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb : ℝ) : ℂ) * ζ =
      ∫ ω : ℝ × ℝ, (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ) ∂skyProb)
    (crit2 : ∀ ω : ℝ × ℝ,
      ‖(Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)‖ ≤
        1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) +
          (C₂ * a * Nc a (Real.sqrt (sqS b ω.1 ω.2)) + C₁ * CE))
    (htrace : ∀ n₀ ∈ S2, (∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) →
      divA b n₀ = 2 * (1 + ζ.re) / Lker a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) -
        (momentK a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) + mkm) + err)
    (hmk : 0 ≤ mkm) (herr : |err| ≤ CE) :
    ubar ≤ a ∧ a ≤ amax ubar CE ∧ ‖ζ‖ ≤ Zcrit C₁ C₂ ubar CE ∧
      (∀ ω : ℝ × ℝ, Real.sqrt (sqS b ω.1 ω.2) ≤ 3 * CE) ∧
      ∀ ω : ℝ × ℝ, ΔZ ubar CE (Zcrit C₁ C₂ ubar CE) ≤ Δc a (Real.sqrt (sqS b ω.1 ω.2)) := by
  obtain ⟨n₀, hn₀, hmax, e₁, e₂, -, -, hB⟩ :=
    SharpnessAndBochner.exists_bochnerMax_of_fixed_point hb htan hSd hSc hfixd hfixc hCE
  have hdle : ∀ ω : ℝ × ℝ, Real.sqrt (sqS b ω.1 ω.2) ≤ Real.sqrt (b n₀ ⬝ᵥ b n₀) := fun ω =>
    Real.sqrt_le_sqrt (hmax _ (nVec_dot_self _ _))
  let X : RawFitData (ℝ × ℝ) skyProb := {
      a := a, ubar := ubar, ME := CE, C₁ := C₁, C₂ := C₂, CE := CE,
      d := fun ω => Real.sqrt (sqS b ω.1 ω.2), ζ := ζ, Tplus := Tplus,
      dmax := Real.sqrt (b n₀ ⬝ᵥ b n₀), F := divA b n₀, C := curlA b n₀, nF := _, mC := _,
      Fθ := _, Cθ := _, mkm := mkm, err := err,
      sub := fun ω => ⟨ha, Real.sqrt_nonneg _, lt_of_le_of_lt (hdle ω) (hsub n₀ hn₀)⟩,
      hu := hu, hC₁ := hC₁, hC₂ := hC₂, hCE := hCE0, meas_c := meas_c, int_c := int_c,
      int_invL := int_invL, int_T := int_T, fit := fit, homotopy := homotopy, crit2 := crit2,
      hmax := hdle, sub_max := ⟨ha, Real.sqrt_nonneg _, hsub n₀ hn₀⟩, bochner := hB,
      trace := htrace n₀ hn₀ hmax, hmk := hmk, herr := herr }
  exact X.confinement

/-- **`fixed_point_apriori_from_raw_crit2` (Lemma 10 with the constants of Lemma 9).** Under the
hypotheses of `SharpnessAndBochner.fixed_point_apriori` with **no** sky-constant moment bound —
only the raw `eq:crit2` bound `|𝒯⁺ - 1|/L ≤ 1/L + 6000 a N_c + 700 C_E` — every fixed point
satisfies `ū ≤ a ≤ A_*(ū, C_E)`, `|ζ| ≤ Z_*(ū, C_E)`, `|b| ≤ 3C_E` and
`Δ_c(a, |b|) ≥ δ_*(ū, C_E)` in every direction; `A_*, Z_*, δ_* > 0` depend only on `ū`, `C_E`. -/
theorem fixed_point_apriori_from_raw_crit2 {Sd Sc : V3 × V3 → ℝ} {CE : ℝ}
    (hSd : ∀ p, DifferentiableAt ℝ Sd p) (hSc : ∀ p, DifferentiableAt ℝ Sc p)
    (hfixd : ∀ x ∈ S2, divA b x = Sd (x, b x)) (hfixc : ∀ x ∈ S2, curlA b x = Sc (x, b x))
    (hCE : ∀ x ∈ S2, ∀ e₁ e₂ : V3, Frame e₁ e₂ x → ∀ d : ℝ, 0 ≤ d →
      |fderiv ℝ Sd (x, d • e₁) (e₁, -d • x)| + |fderiv ℝ Sc (x, d • e₁) (e₂, 0)| +
        |fderiv ℝ Sd (x, d • e₁) (0, d • e₂)| + |fderiv ℝ Sc (x, d • e₁) (0, d • e₂)| ≤ CE)
    (hCE0 : 0 ≤ CE) {a ubar mkm err : ℝ} {ζ : ℂ} {Tplus : ℝ × ℝ → ℂ}
    (ha : 0 < a) (hsub : ∀ x ∈ S2, Real.sqrt (b x ⬝ᵥ b x) < dc a) (hu : 0 < ubar)
    (meas_c : Measurable fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2)))
    (int_c : Integrable (fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_invL : Integrable (fun ω : ℝ × ℝ => 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_T : Integrable
      (fun ω : ℝ × ℝ => (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)) skyProb)
    (fit : ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb = ubar)
    (homotopy : ((∫ ω : ℝ × ℝ, 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb : ℝ) : ℂ) * ζ =
      ∫ ω : ℝ × ℝ, (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ) ∂skyProb)
    (crit2 : ∀ ω : ℝ × ℝ,
      ‖(Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)‖ ≤
        1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) +
          (6000 * a * Nc a (Real.sqrt (sqS b ω.1 ω.2)) + 700 * CE))
    (htrace : ∀ n₀ ∈ S2, (∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) →
      divA b n₀ = 2 * (1 + ζ.re) / Lker a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) -
        (momentK a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) + mkm) + err)
    (hmk : 0 ≤ mkm) (herr : |err| ≤ CE) :
    ubar ≤ a ∧ a ≤ Astar ubar CE ∧ ‖ζ‖ ≤ Zstar ubar CE ∧
      (∀ ω : ℝ × ℝ, Real.sqrt (sqS b ω.1 ω.2) ≤ 3 * CE) ∧
      ∀ ω : ℝ × ℝ, deltaStar ubar CE ≤ Δc a (Real.sqrt (sqS b ω.1 ω.2)) :=
  fixed_point_apriori_of_crit2 hb htan hSd hSc hfixd hfixc hCE (by norm_num) (by norm_num) hCE0
    ha hsub hu meas_c int_c int_invL int_T fit homotopy crit2 htrace hmk herr

/-- **Lemma 10 from diagonal coframe bounds.** If on every ray the trace moment is the coframe
moment `𝒯⁺ = Tcof(a, |b|, e₁, e₂)` of `E = s Id + diag(e₁, e₂)` with `|e₁|, |e₂| ≤ C_E`, the raw
`eq:crit2` bound is derived (`kernel_moment_of_crit2`) and the conclusions of
`fixed_point_apriori_from_raw_crit2` hold. -/
theorem fixed_point_apriori_from_coframe {Sd Sc : V3 × V3 → ℝ} {CE : ℝ}
    (hSd : ∀ p, DifferentiableAt ℝ Sd p) (hSc : ∀ p, DifferentiableAt ℝ Sc p)
    (hfixd : ∀ x ∈ S2, divA b x = Sd (x, b x)) (hfixc : ∀ x ∈ S2, curlA b x = Sc (x, b x))
    (hCE : ∀ x ∈ S2, ∀ e₁ e₂ : V3, Frame e₁ e₂ x → ∀ d : ℝ, 0 ≤ d →
      |fderiv ℝ Sd (x, d • e₁) (e₁, -d • x)| + |fderiv ℝ Sc (x, d • e₁) (e₂, 0)| +
        |fderiv ℝ Sd (x, d • e₁) (0, d • e₂)| + |fderiv ℝ Sc (x, d • e₁) (0, d • e₂)| ≤ CE)
    (hCE0 : 0 ≤ CE) {a ubar mkm err : ℝ} {ζ : ℂ} {e₁ e₂ : ℝ × ℝ → ℝ → ℝ}
    (he₁ : ∀ ω R, a < R → |e₁ ω R| ≤ CE) (he₂ : ∀ ω R, a < R → |e₂ ω R| ≤ CE)
    (ha : 0 < a) (hsub : ∀ x ∈ S2, Real.sqrt (b x ⬝ᵥ b x) < dc a) (hu : 0 < ubar)
    (meas_c : Measurable fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2)))
    (int_c : Integrable (fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_invL : Integrable (fun ω : ℝ × ℝ => 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_T : Integrable (fun ω : ℝ × ℝ =>
      ((Tcof a (Real.sqrt (sqS b ω.1 ω.2)) (e₁ ω) (e₂ ω) : ℂ) - 1) /
        (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)) skyProb)
    (fit : ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb = ubar)
    (homotopy : ((∫ ω : ℝ × ℝ, 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb : ℝ) : ℂ) * ζ =
      ∫ ω : ℝ × ℝ, ((Tcof a (Real.sqrt (sqS b ω.1 ω.2)) (e₁ ω) (e₂ ω) : ℂ) - 1) /
        (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ) ∂skyProb)
    (htrace : ∀ n₀ ∈ S2, (∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) →
      divA b n₀ = 2 * (1 + ζ.re) / Lker a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) -
        (momentK a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) + mkm) + err)
    (hmk : 0 ≤ mkm) (herr : |err| ≤ CE) :
    ubar ≤ a ∧ a ≤ Astar ubar CE ∧ ‖ζ‖ ≤ Zstar ubar CE ∧
      (∀ ω : ℝ × ℝ, Real.sqrt (sqS b ω.1 ω.2) ≤ 3 * CE) ∧
      ∀ ω : ℝ × ℝ, deltaStar ubar CE ≤ Δc a (Real.sqrt (sqS b ω.1 ω.2)) := by
  have hsubω : ∀ ω : ℝ × ℝ, Subcrit a (Real.sqrt (sqS b ω.1 ω.2)) := fun ω =>
    ⟨ha, Real.sqrt_nonneg _, hsub _ (nVec_dot_self _ _)⟩
  exact fixed_point_apriori_from_raw_crit2 hb htan hSd hSc hfixd hfixc hCE hCE0 ha hsub hu
    meas_c int_c int_invL int_T fit homotopy
    (fun ω => kernel_moment_of_crit2 (hsubω ω) (he₁ ω) (he₂ ω)) htrace hmk herr

open NullPenrose.Matrix2x2 in
/-- **Lemma 10 from general `2 × 2` coframe bounds** (`𝒯⁺ = TcofM`, every entry of `E - s Id`
bounded by `C_E`): the raw `eq:crit2` bound holds with `C₁ = 1400`
(`kernel_moment_of_crit2_M2`), and the same confinement follows with `Z = Z_crit(1400, 6000)`. -/
theorem fixed_point_apriori_from_coframe_M2 {Sd Sc : V3 × V3 → ℝ} {CE : ℝ}
    (hSd : ∀ p, DifferentiableAt ℝ Sd p) (hSc : ∀ p, DifferentiableAt ℝ Sc p)
    (hfixd : ∀ x ∈ S2, divA b x = Sd (x, b x)) (hfixc : ∀ x ∈ S2, curlA b x = Sc (x, b x))
    (hCE : ∀ x ∈ S2, ∀ e₁ e₂ : V3, Frame e₁ e₂ x → ∀ d : ℝ, 0 ≤ d →
      |fderiv ℝ Sd (x, d • e₁) (e₁, -d • x)| + |fderiv ℝ Sc (x, d • e₁) (e₂, 0)| +
        |fderiv ℝ Sd (x, d • e₁) (0, d • e₂)| + |fderiv ℝ Sc (x, d • e₁) (0, d • e₂)| ≤ CE)
    (hCE0 : 0 ≤ CE) {a ubar mkm err : ℝ} {ζ : ℂ} {N : ℝ × ℝ → ℝ → M2}
    (hN : ∀ ω R, a < R → ∀ i j, |N ω R i j| ≤ CE)
    (ha : 0 < a) (hsub : ∀ x ∈ S2, Real.sqrt (b x ⬝ᵥ b x) < dc a) (hu : 0 < ubar)
    (meas_c : Measurable fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2)))
    (int_c : Integrable (fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_invL : Integrable (fun ω : ℝ × ℝ => 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_T : Integrable (fun ω : ℝ × ℝ =>
      (SharpnessAndBochner.TcofM a (Real.sqrt (sqS b ω.1 ω.2)) (N ω) - 1) /
        (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)) skyProb)
    (fit : ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb = ubar)
    (homotopy : ((∫ ω : ℝ × ℝ, 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb : ℝ) : ℂ) * ζ =
      ∫ ω : ℝ × ℝ, (SharpnessAndBochner.TcofM a (Real.sqrt (sqS b ω.1 ω.2)) (N ω) - 1) /
        (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ) ∂skyProb)
    (htrace : ∀ n₀ ∈ S2, (∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) →
      divA b n₀ = 2 * (1 + ζ.re) / Lker a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) -
        (momentK a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) + mkm) + err)
    (hmk : 0 ≤ mkm) (herr : |err| ≤ CE) :
    ubar ≤ a ∧ a ≤ Astar ubar CE ∧ ‖ζ‖ ≤ Zcrit 1400 6000 ubar CE ∧
      (∀ ω : ℝ × ℝ, Real.sqrt (sqS b ω.1 ω.2) ≤ 3 * CE) ∧
      ∀ ω : ℝ × ℝ, ΔZ ubar CE (Zcrit 1400 6000 ubar CE) ≤ Δc a (Real.sqrt (sqS b ω.1 ω.2)) := by
  have hsubω : ∀ ω : ℝ × ℝ, Subcrit a (Real.sqrt (sqS b ω.1 ω.2)) := fun ω =>
    ⟨ha, Real.sqrt_nonneg _, hsub _ (nVec_dot_self _ _)⟩
  exact fixed_point_apriori_of_crit2 hb htan hSd hSc hfixd hfixc hCE (by norm_num) (by norm_num)
    hCE0 ha hsub hu meas_c int_c int_invL int_T fit homotopy
    (fun ω => SharpnessAndBochner.kernel_moment_of_crit2_M2 (hsubω ω) (hN ω)) htrace hmk herr

end FixedPoint

/-! ## 4. The coframe moment integrands are genuinely integrable -/

section Measurable

variable {a d : ℝ}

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

/-- **`crit2_moment_bounds_measurable`.** For `AEStronglyMeasurable` perturbations
`|e₁|, |e₂| ≤ C_E` the integrand of `Tcof` is `IntegrableOn (Ioi a)` — so `Tcof` is the integral of
an integrable function, not a junk value — and the `eq:crit2` bound holds. -/
theorem crit2_moment_bounds_measurable (h : Subcrit a d) {CE : ℝ} {e₁ e₂ : ℝ → ℝ}
    (hm₁ : AEStronglyMeasurable e₁ (volume.restrict (Ioi a)))
    (hm₂ : AEStronglyMeasurable e₂ (volume.restrict (Ioi a)))
    (he₁ : ∀ R, a < R → |e₁ R| ≤ CE) (he₂ : ∀ R, a < R → |e₂ R| ≤ CE) :
    IntegrableOn (tcofDens a d e₁ e₂) (Ioi a) ∧
      Tcof a d e₁ e₂ = 1 / 2 * ∫ R in Ioi a, tcofDens a d e₁ e₂ R ∧
      ‖((Tcof a d e₁ e₂ : ℂ) - 1) / (Lker a d : ℂ)‖ ≤
        1 / Lker a d + (6000 * a * Nc a d + 700 * CE) := by
  have ha := h.ha
  have hCE : 0 ≤ CE := le_trans (abs_nonneg _) (he₁ (a + 1) (by linarith))
  have hk := (continuousOn_k h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hK := (continuousOn_Kker h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have htr := (continuousOn_travel h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hD := (continuousOn_D h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (tcofDens a d e₁ e₂) (volume.restrict (Ioi a)) :=
    (((hk.aemeasurable.mul (htr.aemeasurable.add hm₁.aemeasurable)).add
      (hK.aemeasurable.mul (htr.aemeasurable.add hm₂.aemeasurable))).div
        hD.aemeasurable).aestronglyMeasurable
  have hg : IntegrableOn (fun R => Lker a d * (critDens a d R * travel a d R + CE * critDens a d R))
      (Ioi a) := ((integrableOn_critDens_travel h).add
        ((integrableOn_critDens h).const_mul CE)).const_mul _
  refine ⟨hg.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun R hR => ?_), rfl,
    kernel_moment_of_crit2 h he₁ he₂⟩
  have hRa : a ≤ R := le_of_lt hR
  have hR0 : 0 < R := lt_of_lt_of_le ha hRa
  have hDp := h.Dpos hRa
  have hk0 : 0 ≤ k a R := by unfold k; positivity
  have hK0 := h.Kker_nonneg hRa
  have ht := h.travel_nonneg hRa
  have h1 := abs_le.1 (he₁ R hR)
  have h2 := abs_le.1 (he₂ R hR)
  unfold tcofDens
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
  have hL := h.Lker_pos
  have e : Lker a d * (critDens a d R * travel a d R + CE * critDens a d R) * D a d R =
      (k a R + Kker a d R) * (travel a d R + CE) := by
    unfold critDens; field_simp
  rw [e, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hk0, mul_le_mul_of_nonneg_left h1.2 hk0,
    mul_le_mul_of_nonneg_left h2.1 hK0, mul_le_mul_of_nonneg_left h2.2 hK0]

open NullPenrose.Matrix2x2 in
/-- The integrand of the rotational (imaginary) part of `TcofM`. -/
def tcofImDens (a d : ℝ) (N : ℝ → M2) (R : ℝ) : ℝ :=
  (Kker a d R * N R 1 0 - k a R * N R 0 1) / D a d R

open NullPenrose.Matrix2x2 in
/-- **`crit2_moment_bounds_measurable` for general `2 × 2` coframes.** For `AEStronglyMeasurable`
entries of `N = E - s Id` bounded by `C_E`, both integrands of `TcofM` are `IntegrableOn (Ioi a)`
and the `eq:crit2` bound holds with `C₁ = 1400`. -/
theorem crit2_moment_bounds_measurable_M2 (h : Subcrit a d) {CE : ℝ} {N : ℝ → M2}
    (hm : ∀ i j, AEStronglyMeasurable (fun R => N R i j) (volume.restrict (Ioi a)))
    (hN : ∀ R, a < R → ∀ i j, |N R i j| ≤ CE) :
    IntegrableOn (tcofDens a d (fun R => N R 0 0) (fun R => N R 1 1)) (Ioi a) ∧
      IntegrableOn (tcofImDens a d N) (Ioi a) ∧
      ‖(SharpnessAndBochner.TcofM a d N - 1) / (Lker a d : ℂ)‖ ≤
        1 / Lker a d + (6000 * a * Nc a d + 1400 * CE) := by
  have ha := h.ha
  have hCE : 0 ≤ CE := le_trans (abs_nonneg _) (hN (a + 1) (by linarith) 0 0)
  obtain ⟨hre, -, -⟩ := crit2_moment_bounds_measurable h (hm 0 0) (hm 1 1)
    (fun R hR => hN R hR 0 0) (fun R hR => hN R hR 1 1)
  have hk := (continuousOn_k h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hK := (continuousOn_Kker h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hD := (continuousOn_D h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (tcofImDens a d N) (volume.restrict (Ioi a)) :=
    (((hK.aemeasurable.mul (hm 1 0).aemeasurable).sub
      (hk.aemeasurable.mul (hm 0 1).aemeasurable)).div hD.aemeasurable).aestronglyMeasurable
  have hg : IntegrableOn (fun R => CE * Lker a d * critDens a d R) (Ioi a) :=
    (integrableOn_critDens h).const_mul _
  refine ⟨hre, hg.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun R hR => ?_),
    SharpnessAndBochner.kernel_moment_of_crit2_M2 h hN⟩
  have hRa : a ≤ R := le_of_lt hR
  have hDp := h.Dpos hRa
  have hk0 : 0 ≤ k a R := by unfold k; have : 0 < R := lt_of_lt_of_le ha hRa; positivity
  have hK0 := h.Kker_nonneg hRa
  have h1 := abs_le.1 (hN R hR 1 0)
  have h2 := abs_le.1 (hN R hR 0 1)
  unfold tcofImDens
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
  have hL := h.Lker_pos
  have e : CE * Lker a d * critDens a d R * D a d R = CE * (k a R + Kker a d R) := by
    unfold critDens; field_simp
  rw [e, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hK0,
    mul_le_mul_of_nonneg_left h1.2 hK0, mul_le_mul_of_nonneg_left h2.1 hk0,
    mul_le_mul_of_nonneg_left h2.2 hk0]

end Measurable

end

end NullPenrose.Lemma10Uniformity
