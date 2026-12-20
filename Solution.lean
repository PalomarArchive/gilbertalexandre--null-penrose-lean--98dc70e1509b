module

public import Mathlib
public import NullPenrose

/-!
# Proofs of the flagship statements

Each declaration below repeats, verbatim, a definition or statement of `Challenge.lean` and proves
it from the library `NullPenrose`. The Challenge vocabulary is definitionally equal to the
library's (`skyProb` to `SphereCalculus.skyProb`, `skyRect` to `SphereCalculus.skyDomain`,
`RoundFit` to the fields of `SkyTransport.RoundSkyCone`, `ShearedFit` to those of
`GeneralCoframeReduction.ShearCone`, `RadialEMCone` to `NullConstraints.RadialEMCone`, the Section 6
definitions to those of `SharpnessAndBochner` and `ShearedComplete`, `gradA`, `lapS`, `tgradA`,
`chDensity` to those of `Characteristic.SkyFields` and `Characteristic.ChargedResolution`,
`greenK` to `SphereGreenOperator.gK`), so the bridges instantiate the library records
(`Theorem12Fit.RoundDatum` for the unconditional round-generator theorem) and apply their theorems.
Three short bridges are not definitional: `sphProb` is the library's `skyMeasure` (comap of a map
along a measurable embedding), the comparison ray `invFunOn (travel a √y)` is `RayFamily.rayY a y`,
and `κ⟨Db(Jb), Jb⟩|b|⁻²b` is `κĤ₂₂b` in the adapted frame. `lake comparator` checks that every
statement matches `Challenge.lean` exactly and uses only `propext`, `Classical.choice` and
`Quot.sound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Complex Matrix Metric Function
open scoped Real
set_option maxSynthPendingDepth 1
set_option relaxedAutoImplicit true

namespace NullPenrose.Challenge

/-! ## Vocabulary -/

/-- `D(R) = √(1 - f(R) d²/R²)`, `Δ_c = 1 - d²/d_c²` and `N_c = 1 + |log Δ_c|`. -/
def rayD (a d R : ℝ) : ℝ := Real.sqrt (1 - (1 - a / R) * d ^ 2 / R ^ 2)
def critGap (a d : ℝ) : ℝ := 1 - d ^ 2 / (3 * Real.sqrt 3 / 2 * a) ^ 2
def critLog (a d : ℝ) : ℝ := 1 + |Real.log (critGap a d)|

/-- Intercept `c = a - ∫_a^∞ (1/D - 1)`, travel time `s(R) = ∫_a^R dt/D`, kernel primitive
`l(R) = ∫_a^R f/(t²D³)`, its limit `L = l(∞)` and trace kernel `K = k + 3ad²Dl/R⁴`. -/
def intercept (a d : ℝ) : ℝ := a - ∫ R in Ioi a, (1 / rayD a d R - 1)
def travel (a d R : ℝ) : ℝ := ∫ t in a..R, 1 / rayD a d t
def lker (a d R : ℝ) : ℝ := ∫ t in a..R, (1 - a / t) / (t ^ 2 * rayD a d t ^ 3)
def Lker (a d : ℝ) : ℝ := ∫ R in Ioi a, (1 - a / R) / (R ^ 2 * rayD a d R ^ 3)
def Kker (a d R : ℝ) : ℝ := a / R ^ 3 + 3 * a * d ^ 2 * rayD a d R * lker a d R / R ^ 4

/-- Trace moment `𝒯⁺ = ½ ∫_a^∞ (k(s + e₁) + K(s + e₂)) dR/D` of the coframe
`s Id + diag(e₁, e₂)`. -/
def Tcof (a d : ℝ) (e₁ e₂ : ℝ → ℝ) : ℝ :=
  1 / 2 * ∫ R in Ioi a,
    (a / R ^ 3 * (travel a d R + e₁ R) + Kker a d R * (travel a d R + e₂ R)) / rayD a d R

abbrev V3 := Fin 3 → ℝ
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Spherical frame of `𝕊² ⊂ ℝ³`: unit normal `n(θ, φ)` and orthonormal tangents `e_θ, e_φ`. -/
def nS (θ φ : ℝ) : V3 := ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]
def eθ (θ φ : ℝ) : V3 := ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
def eφ (_θ φ : ℝ) : V3 := ![-Real.sin φ, Real.cos φ, 0]

/-- Spherical divergence, curl and Jacobian `⟨n, Db e_θ ⨯ Db e_φ⟩` of an ambient field `b`. -/
def divS (b : V3 → V3) (θ φ : ℝ) : ℝ :=
  fderiv ℝ b (nS θ φ) (eθ θ φ) ⬝ᵥ eθ θ φ + fderiv ℝ b (nS θ φ) (eφ θ φ) ⬝ᵥ eφ θ φ
def curlS (b : V3 → V3) (θ φ : ℝ) : ℝ :=
  fderiv ℝ b (nS θ φ) (eθ θ φ) ⬝ᵥ eφ θ φ - fderiv ℝ b (nS θ φ) (eφ θ φ) ⬝ᵥ eθ θ φ
def detS (b : V3 → V3) (θ φ : ℝ) : ℝ :=
  nS θ φ ⬝ᵥ (fderiv ℝ b (nS θ φ) (eθ θ φ) ⨯₃ fderiv ℝ b (nS θ φ) (eφ θ φ))

/-- Ambient divergence `tr Db(x) - ⟨Db(x) x, x⟩` and normal curl `⟨∇ × b, x⟩` at `x ∈ 𝕊²`. -/
def divA (b : V3 → V3) (x : V3) : ℝ :=
  (∑ i, fderiv ℝ b x (Pi.single i 1) i) - fderiv ℝ b x x ⬝ᵥ x
def curlA (b : V3 → V3) (x : V3) : ℝ :=
  ![fderiv ℝ b x (Pi.single 1 1) 2 - fderiv ℝ b x (Pi.single 2 1) 1,
    fderiv ℝ b x (Pi.single 2 1) 0 - fderiv ℝ b x (Pi.single 0 1) 2,
    fderiv ℝ b x (Pi.single 0 1) 1 - fderiv ℝ b x (Pi.single 1 1) 0] ⬝ᵥ x

/-- The normalized round sky measure `sin θ dθ dφ/(4π)` on `[0, π] × [0, 2π]` (a probability
measure; all sky means `⟨·⟩` below are integrals against it). -/
def skyProb : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc 0 π ×ˢ Icc 0 (2 * π))).withDensity
    fun p => ENNReal.ofReal (Real.sin p.1 / (4 * π))

/-- The closed coordinate rectangle of the sky (the support of `skyProb`). -/
abbrev skyRect : Set (ℝ × ℝ) := Icc 0 π ×ˢ Icc 0 (2 * π)

/-- Tangential gradient `∇u = Du(e_θ)e_θ + Du(e_φ)e_φ` at a sky point. -/
def gradS (u : V3 → ℝ) (θ φ : ℝ) : V3 :=
  fderiv ℝ u (nS θ φ) (eθ θ φ) • eθ θ φ + fderiv ℝ u (nS θ φ) (eφ θ φ) • eφ θ φ

/-! ## 1. Schwarzschild comparison rays and the photon-sphere delay (Section 4.1, Lemma 9) -/

/-- **Comparison rays and the photon-sphere delay (eqs. (28), (33), (60)–(62), Lemma 9).** For
`0 ≤ d < d_c(a)`: the photon sphere `R = 3a/2` maximizes `f/R²` on `R ≥ a` (with value
`1/d_c²`); a global ray `R' = D(R)` leaves the horizon and escapes; `Δ_c, D, L > 0` and every
improper kernel integral below converges; the intercept and the delay are logarithmic in `Δ_c`:
`c ≤ a`, `(a/2)log(1/Δ_c) ≤ s(2a) ≤ 8aN_c`, `log(1/Δ_c)/2 ≤ 1 + (a - c)/a ≤ 20N_c`; the kernel
is two-sided, `1/(2a) ≤ L ≤ 78/(aΔ_c)`, `1/L ≤ 43aΔ_c`, `L ≥ 8/(343aΔ_c)` when `Δ_c ≤ 3/4`; the
`eq:crit2` moments are uniform, `∫(k + K)/(LD) ≤ 1400` and `∫(k + K)s/(LD) ≤ 12000aN_c`;
`eq:crit3` diverges logarithmically when `Δ_c ≤ 1/1000`; and every coframe `s Id + diag(e₁, e₂)`
with a.e.-strongly measurable perturbations `|e_i| ≤ C_E` has an integrable `𝒯⁺` integrand (so
`Tcof` is a genuine Lebesgue integral) and `|𝒯⁺ - 1|/L ≤ 1/L + 6000aN_c + 700C_E`. -/
theorem comparison_rays_and_photon_sphere_delay {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d)
    (hd : d < 3 * Real.sqrt 3 / 2 * a) :
    ((∀ R : ℝ, a ≤ R → (1 - a / R) / R ^ 2 ≤ 4 / (27 * a ^ 2)) ∧
      (1 - a / (3 * a / 2)) / (3 * a / 2) ^ 2 = 4 / (27 * a ^ 2)) ∧
    (∃ R : ℝ → ℝ, R 0 = a ∧ (∀ s, 0 ≤ s → a ≤ R s) ∧ (∀ s, 0 < s → a < R s) ∧
      (∀ s, 0 ≤ s → HasDerivAt R (rayD a d (R s)) s) ∧ Tendsto R atTop atTop) ∧
    0 < critGap a d ∧ (∀ R, a ≤ R → 0 < rayD a d R) ∧ 0 < Lker a d ∧
    IntegrableOn (fun R => 1 / rayD a d R - 1) (Ioi a) ∧
    IntegrableOn (fun R => (1 - a / R) / (R ^ 2 * rayD a d R ^ 3)) (Ioi a) ∧
    IntegrableOn (fun R => (a / R ^ 3 + Kker a d R) / (Lker a d * rayD a d R)) (Ioi a) ∧
    IntegrableOn (fun R => (a / R ^ 3 + Kker a d R) / (Lker a d * rayD a d R) * travel a d R)
      (Ioi a) ∧
    IntegrableOn (fun R => Kker a d R * travel a d R / (rayD a d R * Lker a d)) (Ioi a) ∧
    (∀ R, a ≤ R → IntervalIntegrable (fun t => 1 / rayD a d t) volume a R ∧
      IntervalIntegrable (fun t => (1 - a / t) / (t ^ 2 * rayD a d t ^ 3)) volume a R) ∧
    intercept a d ≤ a ∧ a / 2 * Real.log (1 / critGap a d) ≤ travel a d (2 * a) ∧
      travel a d (2 * a) ≤ 8 * a * critLog a d ∧
      Real.log (1 / critGap a d) / 2 ≤ 1 + (a - intercept a d) / a ∧
      1 + (a - intercept a d) / a ≤ 20 * critLog a d ∧
    1 / (2 * a) ≤ Lker a d ∧ Lker a d ≤ 78 / (a * critGap a d) ∧
      1 / Lker a d ≤ 43 * a * critGap a d ∧
      (critGap a d ≤ 3 / 4 → 8 / (343 * a * critGap a d) ≤ Lker a d) ∧
    ∫ R in Ioi a, (a / R ^ 3 + Kker a d R) / (Lker a d * rayD a d R) ≤ 1400 ∧
      ∫ R in Ioi a, (a / R ^ 3 + Kker a d R) / (Lker a d * rayD a d R) * travel a d R ≤
        12000 * a * critLog a d ∧
    (critGap a d ≤ 1 / 1000 → a / 32 * Real.log (1 / critGap a d) ≤
      ∫ R in Ioi a, Kker a d R * travel a d R / (rayD a d R * Lker a d)) ∧
    ∀ (CE : ℝ) (e₁ e₂ : ℝ → ℝ), AEStronglyMeasurable e₁ (volume.restrict (Ioi a)) →
      AEStronglyMeasurable e₂ (volume.restrict (Ioi a)) →
      (∀ R, a < R → |e₁ R| ≤ CE) → (∀ R, a < R → |e₂ R| ≤ CE) →
      IntegrableOn (fun R => (a / R ^ 3 * (travel a d R + e₁ R) +
        Kker a d R * (travel a d R + e₂ R)) / rayD a d R) (Ioi a) ∧
      ‖((Tcof a d e₁ e₂ : ℂ) - 1) / (Lker a d : ℂ)‖ ≤
        1 / Lker a d + (6000 * a * critLog a d + 700 * CE) := by
  have h : NullPenrose.Schwarzschild.Subcrit a d := ⟨ha, hd0, hd⟩
  exact ⟨⟨fun R hR => NullPenrose.Schwarzschild.photon_sphere ha hR,
      NullPenrose.Schwarzschild.photon_sphere_attained ha⟩,
    NullPenrose.Schwarzschild.comparison_ray_exists ha hd0 hd,
    NullPenrose.Schwarzschild.Δc_pos ha hd0 hd,
    fun R hR => NullPenrose.Schwarzschild.D_pos ha hd0 hd hR,
    h.Lker_pos, h.integrableOn_delay, h.integrableOn_lDens,
    NullPenrose.DelayAndDegree.integrableOn_critDens h,
    NullPenrose.DelayAndDegree.integrableOn_critDens_travel h,
    h.integrableOn_momentDens,
    fun R hR => ⟨(h.continuousOn_invD'.mono fun t ht => lt_of_lt_of_le ha
        (by rw [uIcc_of_le hR] at ht; exact ht.1)).intervalIntegrable,
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
        (h.integrableOn_lDens.mono_set Ioc_subset_Ioi_self)⟩,
    h.intercept_le, h.travel_two_log, NullPenrose.DelayAndDegree.travel_two_le h,
    h.delay_ratio_log, NullPenrose.DelayAndDegree.delay_ratio_le h,
    h.Lker_ge, NullPenrose.DelayAndDegree.Lker_le_crit h, NullPenrose.DelayAndDegree.invL_le h,
    h.Lker_ge_crit, NullPenrose.DelayAndDegree.crit2_first h,
    NullPenrose.DelayAndDegree.crit2_second h, fun hΔ => h.momentK_ge hΔ,
    fun CE e₁ e₂ hm₁ hm₂ h₁ h₂ =>
      let r := NullPenrose.Lemma10Uniformity.crit2_moment_bounds_measurable h hm₁ hm₂ h₁ h₂
      ⟨r.1, r.2.2⟩⟩

/-! ## 2. The comparison identity at nonzero impact (Sections 4.2–4.3) -/

/-- **`eq:moment` at every impact and the Picone factorization.** (i) Along a ray from the
horizon with `|b| = d`, for a one-break path (`C²` on `[0, T]`, then `s Id + A_∞`), with
`H₀ = gl/L`, `Λ_b = (3a/(2R⁵))(d² - 2b⊗b)` and `𝒦 = (k + 3ad²Dl/R⁴) - (3aDl/R⁴)b⊗b`, both improper
integrals converge and `∫H₀(E'' + Λ_bE) + H₀(T)[E'](T) = (∫𝒦E - Id)/L + c Id - A_∞`, the jump
`[E'](T) = Id - E'(T⁻)` being the atom at the break. (ii) With ground state `h₀ = r√f`,
`δ = r'/r + f'/(2f) - g'/g` and focusing `r'' = -(σ² + j)r` on `[s₀, s₁]` where `f, r > 0`, for
a differentiable `Y` whose two quadratic densities `lhs` and `bulk` are assumed interval
integrable on `[s₀, s₁]` (these two `IntervalIntegrable` hypotheses are not implied by the others:
a singular angular coefficient `ω` makes both diverge), the Picone identity
`∫ lhs = ∫ bulk + [δ|Y|²/f]` holds, `bulk` being a sum of squares when `j ≥ 0`. Neither part
assumes the coframe equations `eq:parallel`, `eq:twist`. -/
theorem comparison_identity_at_nonzero_impact :
    (∀ (a d T : ℝ) (R : ℝ → ℝ) (b : Fin 2 → ℝ) (A : M2) (E E₁ E₂ : ℝ → M2),
      0 < a → 0 ≤ d → d < 3 * Real.sqrt 3 / 2 * a →
      (∀ s, 0 ≤ s → a ≤ R s) → (∀ s, 0 ≤ s → HasDerivAt R (rayD a d (R s)) s) →
      R 0 = a → d ^ 2 = b 0 ^ 2 + b 1 ^ 2 → 0 < T →
      (∀ s ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun t => E t i j) (E₁ s i j) s) →
      (∀ s ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun t => E₁ t i j) (E₂ s i j) s) →
      (∀ i j, ContinuousOn (fun t => E t i j) (Icc 0 T) ∧
        ContinuousOn (fun t => E₁ t i j) (Icc 0 T) ∧ ContinuousOn (fun t => E₂ t i j) (Icc 0 T)) →
      (∀ s, T ≤ s → E s = s • (1 : M2) + A) → ∀ i j : Fin 2,
      let H : ℝ → ℝ := fun s => R s * rayD a d (R s) * lker a d (R s) / Lker a d
      let bb : M2 := !![b 0 * b 0, b 0 * b 1; b 1 * b 0, b 1 * b 1]
      let Λ : ℝ → M2 := fun s =>
        (3 * a / (2 * R s ^ 5)) • ((b 0 ^ 2 + b 1 ^ 2) • (1 : M2) - (2 : ℝ) • bb)
      let kp : ℝ → ℝ := fun s => -3 * a * rayD a d (R s) / R s ^ 4
      let K : ℝ → M2 := fun s =>
        (a / R s ^ 3 - d ^ 2 * kp s * lker a d (R s)) • (1 : M2) + (kp s * lker a d (R s)) • bb
      IntegrableOn (fun s => H s * (Λ s * E s) i j) (Ioi T) ∧
      IntegrableOn (fun s => (K s * E s) i j) (Ioi 0) ∧
      (∫ s in (0:ℝ)..T, H s * (E₂ s i j + (Λ s * E s) i j)) +
          (∫ s in Ioi T, H s * (Λ s * E s) i j) + H T * ((1 : M2) i j - E₁ T i j) =
        1 / Lker a d * ((∫ s in Ioi (0:ℝ), (K s * E s) i j) - (1 : M2) i j) +
          intercept a d * (1 : M2) i j - A i j) ∧
    (∀ (a d s₀ s₁ : ℝ) (R r r₁ r₂ σ2 j ω : ℝ → ℝ) (Y Y' : ℝ → ℂ),
      0 < a → 0 ≤ d → d < 3 * Real.sqrt 3 / 2 * a → s₀ ≤ s₁ →
      (∀ s ∈ Icc s₀ s₁, a ≤ R s) → (∀ s ∈ Icc s₀ s₁, HasDerivAt R (rayD a d (R s)) s) →
      (∀ s ∈ Icc s₀ s₁, HasDerivAt r (r₁ s) s) → (∀ s ∈ Icc s₀ s₁, HasDerivAt r₁ (r₂ s) s) →
      let F : ℝ → ℝ := fun s => 1 - a / R s
      let G : ℝ → ℝ := fun s => R s * rayD a d (R s)
      let k : ℝ → ℝ := fun s => a / R s ^ 3
      let F1 : ℝ → ℝ := fun s => k s * G s
      let G1 : ℝ → ℝ := fun s => 1 - k s * d ^ 2 / 2
      let h0 : ℝ → ℝ := fun s => r s * Real.sqrt (F s)
      let h0' : ℝ → ℝ := fun s =>
        r₁ s * Real.sqrt (F s) + r s * (F1 s / (2 * Real.sqrt (F s)))
      let δ : ℝ → ℝ := fun s => r₁ s / r s + F1 s / (2 * F s) - G1 s / G s
      let lhs : ℝ → ℝ := fun s =>
        (Complex.normSq (Y' s - I * ω s * Y s - ((G1 s / G s : ℝ) : ℂ) * Y s) -
          σ2 s * Complex.normSq (Y s)) / F s
      let bulk : ℝ → ℝ := fun s =>
        h0 s ^ 2 / F s *
            Complex.normSq ((Y' s - ((h0' s / h0 s : ℝ) : ℂ) * Y s) / (h0 s : ℂ) -
              I * ω s * Y s / (h0 s : ℂ)) +
          Complex.normSq (Y s) / F s * (j s + 3 / 4 * ((F1 s / F s) ^ 2 + d ^ 2 * k s ^ 2 / F s))
      let flux : ℝ → ℝ := fun s => δ s / F s * Complex.normSq (Y s)
      (∀ s ∈ Icc s₀ s₁, 0 < F s) → (∀ s ∈ Icc s₀ s₁, 0 < r s) →
        (∀ s ∈ Icc s₀ s₁, r₂ s = (-σ2 s - j s) * r s) →
        (∀ s ∈ Icc s₀ s₁, HasDerivAt Y (Y' s) s) →
        IntervalIntegrable lhs volume s₀ s₁ → IntervalIntegrable bulk volume s₀ s₁ →
        ∫ s in s₀..s₁, lhs s = (∫ s in s₀..s₁, bulk s) + (flux s₁ - flux s₀)) := by
  refine ⟨fun a d T R b A E E₁ E₂ ha hd0 hd hge hR hR0 hb hT hE hE₁ hc htail i j => ?_,
    fun a d s₀ s₁ R r r₁ r₂ σ2 j ω Y Y' ha hd0 hd hle hge hR hr0 hr1 => ?_⟩
  · intro H bb Λ kp K
    have hr : NullPenrose.Schwarzschild.IsRay a d R := ⟨ha, hd0, hd, hge, hR⟩
    let P : NullPenrose.NonzeroImpactAndBalance.BreakPath :=
      ⟨T, hT, A, E, E₁, E₂, hE, fun i j => (hc i j).1, hE₁, fun i j => (hc i j).2.1,
        fun i j => (hc i j).2.2, htail⟩
    exact ⟨P.integrableOn_H0LE hr hR0 hb i j, P.integrableOn_KE hr hR0 hb i j,
      P.moment_entry hr hR0 hb i j⟩
  · intro F G k F1 G1 h0 h0' δ lhs bulk flux hf hrs hfocus hY hL hB
    exact NullPenrose.Picone.picone_integrated (σ2 := σ2) (j := j) (ω := ω)
      ha hd0 hd hle hge hR hr0 hr1 hf hrs hfocus hY hL hB

/-! ## 3. Fitting on the sky: `prop:green`, Lemma 10 and Lemma 11 (Section 5) -/

/-- The unit sphere of `E³ = EuclideanSpace ℝ (Fin 3)`, its normalized area measure `σ/(4π)` (the
image of `skyProb` under `(θ, φ) ↦ n(θ, φ)`), the spherical Green kernel
`K(x, y) = ((x·y)x - y)/(1 - x·y)` (the negative tangential gradient in `x` of the Green function
`-log(1 - x·y)` of `-Δ` on `𝕊²`) and the `ℓ = 1` field `B_w(x) = -(w - (w·x)x)/2`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Sph := Metric.sphere (0 : E3) 1
def sphProb : Measure Sph :=
  (skyProb.map fun ω => (WithLp.toLp 2 (nS ω.1 ω.2) : E3)).comap Subtype.val
def greenK (x y : E3) : E3 :=
  (1 - WithLp.ofLp x ⬝ᵥ WithLp.ofLp y)⁻¹ • ((WithLp.ofLp x ⬝ᵥ WithLp.ofLp y) • x - y)
def greenB (w x : V3) : V3 := (-(1 / 2 : ℝ)) • (w - (w ⬝ᵥ x) • x)

instance : IsProbabilityMeasure skyProb :=
  inferInstanceAs (IsProbabilityMeasure NullPenrose.SphereCalculus.skyProb)

open NullPenrose.SphereCalculus (S2 isCompact_S2 north_mem_S2 frame_of_tangent
  exists_unit_tangent bochner_at_max hasDerivAt_divA_gc hasDerivAt_curlA_gc dot_self_nonneg'
  eq_zero_of_dot_self_le) in
/-- Lemma 10 with the source bound required only at the maximum points of `|b|`. -/
private theorem bochner_bound_at_max {b : V3 → V3} (hb : ContDiff ℝ 2 b)
    (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) {ME : ℝ}
    (hME : ∀ x₀ : V3, x₀ ⬝ᵥ x₀ = 1 → (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ b x ≤ b x₀ ⬝ᵥ b x₀) →
      ∀ e₁ e₂ : V3, e₁ ⬝ᵥ e₁ = 1 → e₂ ⬝ᵥ e₂ = 1 → x₀ ⬝ᵥ e₁ = 0 → x₀ ⬝ᵥ e₂ = 0 →
      ∀ F' C' : ℝ, HasDerivAt (fun t => divA b (Real.cos t • x₀ + Real.sin t • e₁)) F' 0 →
        HasDerivAt (fun t => curlA b (Real.cos t • x₀ + Real.sin t • e₂)) C' 0 →
          |F'| + |C'| ≤ ME) :
    ∀ x : V3, x ⬝ᵥ x = 1 → Real.sqrt (b x ⬝ᵥ b x) ≤ 3 * ME := by
  have hcont : ContinuousOn (fun x => b x ⬝ᵥ b x) S2 :=
    (hb.continuous.dotProduct hb.continuous).continuousOn
  obtain ⟨n₀, hn₀, hmax⟩ := isCompact_S2.exists_isMaxOn ⟨_, north_mem_S2⟩ hcont
  have hmax' : ∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀ := fun x hx => hmax hx
  have hn : n₀ ⬝ᵥ n₀ = 1 := hn₀
  set d := Real.sqrt (b n₀ ⬝ᵥ b n₀) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hsq : b n₀ ⬝ᵥ b n₀ = d * d := by
    rw [hd, Real.mul_self_sqrt (dot_self_nonneg' _)]
  obtain ⟨e₁, he₁, hne₁, hbe⟩ : ∃ e₁ : V3, e₁ ⬝ᵥ e₁ = 1 ∧ n₀ ⬝ᵥ e₁ = 0 ∧ b n₀ = d • e₁ := by
    rcases hd0.lt_or_eq with hdpos | hdz
    · refine ⟨d⁻¹ • b n₀, ?_, ?_, ?_⟩
      · rw [smul_dotProduct, dotProduct_smul, hsq, smul_eq_mul, smul_eq_mul]; field_simp
      · rw [dotProduct_smul, dotProduct_comm, htan _ hn, smul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
    · obtain ⟨u, hu, hxu⟩ := exists_unit_tangent hn
      refine ⟨u, hu, hxu, ?_⟩
      rw [← hdz, zero_smul]
      apply eq_zero_of_dot_self_le
      rw [hsq, ← hdz, mul_zero]
  have F := frame_of_tangent hn he₁ hne₁
  have hB : NullPenrose.BochnerFit.BochnerMax d (NullPenrose.SphereCalculus.divA b n₀)
      (NullPenrose.SphereCalculus.curlA b n₀)
      (NullPenrose.SphereCalculus.ddivA b n₀ e₁)
      (NullPenrose.SphereCalculus.dcurlA b n₀ (n₀ ⨯₃ e₁)) 0 0 ME := by
    refine ⟨hd0, ?_, ?_⟩
    · have := bochner_at_max hb htan hn₀ hmax' F hbe hd0
      linarith
    · have hne₂ : n₀ ⬝ᵥ (n₀ ⨯₃ e₁) = 0 := dot_self_cross n₀ e₁
      have := hME n₀ hn (fun x hx => hmax' x hx) e₁ (n₀ ⨯₃ e₁) he₁ F.hv hne₁ hne₂ _ _
        (hasDerivAt_divA_gc hb n₀ e₁) (hasDerivAt_curlA_gc hb n₀ (n₀ ⨯₃ e₁))
      simpa using this
  intro x hx
  exact le_trans (Real.sqrt_le_sqrt (hmax' x hx)) (NullPenrose.BochnerFit.bochner_d_le hB)

/-- The normalized sphere measure is the library's `skyMeasure`. -/
private theorem sphProb_eq : sphProb = NullPenrose.SphereGreenOperator.skyMeasure := by
  have hemb : MeasurableEmbedding (Subtype.val : Sph → E3) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  have hm : Measurable NullPenrose.Fit.skyPt := NullPenrose.Fit.continuous_skyPt.measurable
  have e : (fun ω : ℝ × ℝ => (WithLp.toLp 2 (nS ω.1 ω.2) : E3)) =
      Subtype.val ∘ NullPenrose.Fit.skyPt := rfl
  unfold sphProb NullPenrose.SphereGreenOperator.skyMeasure
  rw [e, ← Measure.map_map hemb.measurable hm, hemb.comap_map]
  rfl

/-- Lemmas 10–11 for finite families of moving seams. D + ∑ (T − s)₊ E is the perturbation of the adjugate coframe from (s + u) Id. -/
def SkyContinuation : Prop := ∀ (n : ℕ) (u : V3 → ℝ) (D : ℝ × V3 → V3 →L[ℝ] V3) (T : Fin n → V3 → ℝ) (E : Fin n → ℝ → V3 → V3 →L[ℝ] V3),
    ContDiff ℝ 2 u → (∀ x, x ⬝ᵥ x = 1 → 0 < u x) → ContDiff ℝ 2 D →
    (∀ K : Set V3, IsCompact K → ∃ B : ℝ, ∀ s : ℝ, 0 ≤ s → ∀ x ∈ K, ‖D (s,x)‖ ≤ B ∧ ‖fderiv ℝ (fun y => D (s,y)) x‖ ≤ B ∧
      ∀ a b : V3, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ (fun y => D (s,y))) x a b‖ ≤ B) →
    (∀ i, ContDiff ℝ 2 (T i) ∧ (∀ x, x ⬝ᵥ x = 1 → 0 < T i x) ∧ ContDiff ℝ 2 (E i).uncurry) →
    let X := ℝ × C(Sph,E3); let p := fun x : Sph => WithLp.ofLp (x:E3); let U := ∫ x, u (p x) ∂sphProb; let Ω := {z : X | 0 < z.1 ∧ ∀ x, ‖z.2 x‖ < 3 * Real.sqrt 3 / 2 * z.1}
    ∃ F : ℝ → X → X, ContDiffOn ℝ 1 F.uncurry (univ ×ˢ Ω) ∧ HasFDerivAt (F 0) (0 : X →L[ℝ] X) (U,0) ∧
      (∀ z ∈ Ω, F 0 z = z ↔ z = (U,0)) ∧ (∀ l A r : ℝ, 0 < l → 0 ≤ r → r < 27/4 → ∃ K, IsCompact K ∧
        ∀ t ∈ Icc (0:ℝ) 1, ∀ z : X, z.1 ∈ Icc l A → (∀ x, ‖z.2 x‖^2 ≤ r*z.1^2) → F t z ∈ K) ∧
      ∃ A r Z : ℝ, 0 < r ∧ r < 27/4 ∧ ∀ t ∈ Icc (0:ℝ) 1, (∃ z ∈ Ω, F t z = z) ∧ ∀ z ∈ Ω,
        let c := fun x => intercept z.1 ‖z.2 x‖; let L := fun x => Lker z.1 ‖z.2 x‖; let C := ∫ x, c x ∂sphProb
        let w := fun (x : Sph) (s : ℝ) => let a := z.1; let d := ‖z.2 x‖; let b := WithLp.ofLp (z.2 x); let y := p x
          let M := D (s,y) + ∑ i, max 0 (T i y - s) • E i s y; let R := Function.invFun (fun R => travel a d (max (20*a/21) R)) s
          let k := a/R^3; let h := 3*a*rayD a d R*lker a d R/R^4; (k*divA M y + h*(M b ⬝ᵥ b), k*(-curlA M y) + h*(-(M b ⬝ᵥ (y ⨯₃ b))))
        let q := fun x => (U + t*(u (p x)-U) - c x,0) + (t / (2*L x)) • ∫ s in Ioi (0:ℝ), w x s
        let ζ := (∫ x, 1/L x ∂sphProb)⁻¹ • ∫ x, q x ∂sphProb; let g := fun x => (2:ℝ) • ((1/L x) • ζ - q x)
        let G := fun (i : ℝ × ℝ → ℝ) (x : Sph) => ∫ y : Sph, i (g y) • greenK x y ∂sphProb
        (∀ x, IntegrableOn (w x) (Ioi 0) ∧ 0 < L x) ∧ Continuous q ∧ Continuous c ∧ Continuous L ∧
        (F t z).1 = z.1 - C + U ∧ (∀ x, (F t z).2 x = G Prod.fst x + WithLp.toLp 2 (p x ⨯₃ WithLp.ofLp (G Prod.snd x))) ∧
        (F t z = z → z.1 ∈ Ico U A ∧ ‖z.2‖^2 ≤ r*z.1^2 ∧ ‖ζ‖ ≤ Z*t) ∧
        (F t z = z ↔ C = U ∧ ∃ b : V3 → V3, ContDiff ℝ 2 b ∧ ∀ x : Sph, WithLp.toLp 2 (b (p x)) = z.2 x ∧ b (p x) ⬝ᵥ p x = 0 ∧ (divA b (p x),curlA b (p x)) = g x)

private theorem sky_continuation : SkyContinuation := by
  intro n u D T E hu hp hD hb hT
  rw [sphProb_eq]
  exact NullPenrose.ShearedFit.RN.BanachFit.SkyInput.continuation
    ⟨u,hu,hp,⟨⟨D,hD,hb⟩,n,fun i => ⟨T i,E i,(hT i).1,(hT i).2.1,(hT i).2.2⟩⟩⟩
/-- Global conformal relabeling for every positive tangential metric on the sphere. -/
def GlobalUniformization : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ q : V3 → V3 →L[ℝ] V3, ContDiff ℝ (k+5 : ℕ) q →
    (∀ x, x ⬝ᵥ x = 1 → ∀ u v, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 → q x u ⬝ᵥ v = q x v ⬝ᵥ u) →
    (∀ x, x ⬝ᵥ x = 1 → ∀ u, u ⬝ᵥ x = 0 → u ≠ 0 → 0 < q x u ⬝ᵥ u) →
    ∃ φ : V3 → V3, ContDiff ℝ (k+2 : ℕ) φ ∧ Set.BijOn φ {x | x ⬝ᵥ x = 1} {x | x ⬝ᵥ x = 1} ∧
      ∀ x, x ⬝ᵥ x = 1 → ∃ c : ℝ, 0 < c ∧ ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
        q (φ x) (fderiv ℝ φ x u) ⬝ᵥ fderiv ℝ φ x v = c * (u ⬝ᵥ v)
/-- **Non-zonal uniformization of the sphere (Lemma 13, Hölder scale).**
A small symmetric perturbation of the round metric admits a normalized
exponential uniformization `F(Y)` by an orientation-preserving diffeomorphism.
`B` bounds the supremum and the Hölder seminorm in chord distance for the
function and each partial derivative of its radial extension through order `k`.
The displacement is perpendicular in round L² to all six conformal Killing
fields. We compare radial extensions, whose derivatives kill the normal.
The uniformization is unique on the sphere in a fixed neighborhood. -/
def ClassicalUniformization : Prop :=
    ∀ α : Ioo (0:ℝ) 1, ∀ k : ℕ,
    let μ := sphProb
    let p : Sph → V3 := fun x => WithLp.ofLp (x : E3)
    let P (x : Sph) (u : V3) := u - (p x ⬝ᵥ u) • p x
    let R (q : E3) : Sph :=
      if h : q = 0 then
        ⟨WithLp.toLp 2 (nS 0 0), by
          rw [mem_sphere_zero_iff_norm]
          simp [EuclideanSpace.norm_eq, nS, Fin.sum_univ_three]⟩
      else ⟨‖q‖⁻¹ • q, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    let D (f : Sph → ℝ) (i : Fin 3) (x : Sph) :=
      fderiv ℝ (fun q => f (R q)) x (WithLp.toLp 2 (Pi.single i 1))
    let B := Nat.rec (motive := fun _ => ℝ → (Sph → ℝ) → Prop)
      (fun r f => (∀ x, ‖f x‖ ≤ r) ∧ ∀ x y, ‖f x - f y‖ ≤ r * ‖(x : E3) - y‖ ^ α.val)
      (fun _ b r f => b r f ∧ ContDiffOn ℝ 1 (fun q => f (R q)) {q | q ≠ 0} ∧
        ∀ i, b r (D f i)) k
    let F (Y : V3 → V3) (q : V3) :=
      let R := Real.sqrt (Y q ⬝ᵥ Y q)
      Real.cos R • q + Real.sinc R • Y q
    let fits (r : ℝ) (h : Sph → V3 →L[ℝ] V3) (a : Sph → ℝ) (Y : V3 → V3) :=
      B r a ∧
      (∀ x, ContDiffAt ℝ 1 Y (p x) ∧ p x ⬝ᵥ Y (p x) = 0 ∧ fderiv ℝ Y (p x) (p x) = 0) ∧
      (∀ i, B r (fun x => Y (p x) i)) ∧
      (∀ i j, B r (fun x => fderiv ℝ Y (p x) (Pi.single j 1) i)) ∧
      (∀ ω w : V3, ∫ x, Y (p x) ⬝ᵥ (ω ⨯₃ p x + (w - (w ⬝ᵥ p x) • p x)) ∂μ = 0) ∧
      ∀ x u v, p x ⬝ᵥ u = 0 → p x ⬝ᵥ v = 0 →
        h x u ⬝ᵥ v = Real.exp (2 * a x) *
          (fderiv ℝ (F Y) (p x) u ⬝ᵥ fderiv ℝ (F Y) (p x) v)
    ∃ ε > 0, ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → r < ε →
      ∀ h : Sph → V3 →L[ℝ] V3, (∀ x, h x (p x) = 0) →
      (∀ x u v, h x u ⬝ᵥ v = h x v ⬝ᵥ u) →
      (∀ i j, B r (fun x => h x (Pi.single j 1) i - P x (Pi.single j 1) i)) →
      ∃ a : Sph → ℝ, ∃ Y : V3 → V3,
        fits (C * r) h a Y ∧ fits δ h a Y ∧
        (∀ x, ContDiffAt ℝ (k+1 : ℕ) (F Y) (p x)) ∧
        (∃ φ : Sph ≃ₜ Sph, ∃ G : V3 → V3, ContDiff ℝ (k+1 : ℕ) G ∧
          (∀ x, p (φ x) = F Y (p x)) ∧ ∀ x, p (φ.symm x) = G (p x)) ∧
        (∀ x u v, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 → u ⨯₃ v = p x →
          0 < fderiv ℝ (F Y) (p x) u ⬝ᵥ (fderiv ℝ (F Y) (p x) v ⨯₃ F Y (p x))) ∧
        ∀ b Z, fits δ h b Z → b = a ∧ ∀ x, Z (p x) = Y (p x)

/-- The sky equation and continuation estimates. ClassicalUniformization gives the
non-zonal near-round chart. The identity for divergence, curl and Jacobian leads
to Bochner's maximum principle. The impact estimates of Lemma 10 use uniform
constants at a fixed point. The remaining clauses give the full continuation,
the compact Green operator, its divergence and curl, and its Hölder bound. -/
theorem sky_fit_apriori_and_degree_one :
    GlobalUniformization ∧ ClassicalUniformization ∧
    (∀ (a : ℝ) (b : V3 → V3), 0 < a → ContDiff ℝ 2 b →
      (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) →
      (∀ θ φ, b (nS θ φ) ⬝ᵥ b (nS θ φ) < (3 * Real.sqrt 3 / 2 * a) ^ 2) →
      let F : ℝ × ℝ → ℝ := fun ω =>
        intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2))) - a - divS b ω.1 ω.2 +
          Lker a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2))) * detS b ω.1 ω.2
      Integrable F skyProb ∧ ∫ ω, F ω ∂skyProb = 0) ∧
    (∀ (b : V3 → V3) (ME : ℝ), ContDiff ℝ 2 b → (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) →
      (∀ x₀ : V3, x₀ ⬝ᵥ x₀ = 1 → (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ b x ≤ b x₀ ⬝ᵥ b x₀) →
        ∀ e₁ e₂ : V3, e₁ ⬝ᵥ e₁ = 1 → e₂ ⬝ᵥ e₂ = 1 → x₀ ⬝ᵥ e₁ = 0 → x₀ ⬝ᵥ e₂ = 0 →
        ∀ F' C' : ℝ, HasDerivAt (fun t => divA b (Real.cos t • x₀ + Real.sin t • e₁)) F' 0 →
          HasDerivAt (fun t => curlA b (Real.cos t • x₀ + Real.sin t • e₂)) C' 0 →
            |F'| + |C'| ≤ ME) →
      (∀ x : V3, x ⬝ᵥ x = 1 → Real.sqrt (b x ⬝ᵥ b x) ≤ 3 * ME) ∧
      (ME = 0 → ∀ a ubar : ℝ,
        ∫ ω, intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2))) ∂skyProb = ubar →
          (∀ x : V3, x ⬝ᵥ x = 1 → b x = 0) ∧ a = ubar)) ∧
    SkyContinuation ∧
    ∃ G : C(Sph, ℝ) →L[ℝ] C(Sph, E3), IsCompactOperator G ∧ ‖G‖ ≤ 4 ∧
      (∀ (f : C(Sph, ℝ)) (x : Sph), Integrable (fun y : Sph => f y • greenK x y) sphProb ∧
        G f x = ∫ y, f y • greenK x y ∂sphProb) ∧
      (∀ f x, WithLp.ofLp (G f x) ⬝ᵥ WithLp.ofLp (x : E3) = 0) ∧
      (∀ (f : C(Sph, ℝ)) (x x' : Sph),
        ‖G f x - G f x'‖ ≤ 14 * ‖f‖ * Real.sqrt ‖(x : E3) - (x' : E3)‖) ∧
      (∀ (k : ℕ∞) (F : V3 → ℝ), 1 ≤ k → ContDiff ℝ k F → ∀ f : C(Sph, ℝ),
        (∀ y, f y = F (WithLp.ofLp (y : E3))) →
        ∃ B : V3 → V3, ContDiff ℝ k B ∧ (∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0) ∧
          (∀ x, WithLp.ofLp (G f x) = B (WithLp.ofLp (x : E3))) ∧
          Integrable (fun ω => F (nS ω.1 ω.2)) skyProb ∧
          ∀ θ φ, divS B θ φ = F (nS θ φ) - ∫ ω, F (nS ω.1 ω.2) ∂skyProb ∧ curlS B θ φ = 0) ∧
      ∀ w : V3, (∀ f : C(Sph, ℝ), (∀ y, f y = w ⬝ᵥ WithLp.ofLp (y : E3)) →
          ∀ x, WithLp.ofLp (G f x) = greenB w (WithLp.ofLp (x : E3))) ∧
        ∀ θ φ, divS (greenB w) θ φ = w ⬝ᵥ nS θ φ ∧ curlS (greenB w) θ φ = 0 := by
  refine ⟨fun _ hk _ hq hs hp => NullPenrose.Uniformization.Global.uniformization hk hq ⟨hs,hp⟩,
    ?_, ?_⟩
  · unfold ClassicalUniformization
    intro α k
    rw [sphProb_eq]
    have h := NullPenrose.Uniformization.Sky.lemma13_classical α k
    rw [NullPenrose.Uniformization.Sky.classic_rec] at h
    exact h
  refine ⟨fun a b ha hb htan hsub => ?_, fun b ME hb htan hME => ?_, sky_continuation, ?_⟩
  · intro F
    exact ⟨NullPenrose.SphereCalculus.integrable_skyProb
      (NullPenrose.SkyDivergence.continuous_div_sky ha hb hsub).continuousOn,
      NullPenrose.SkyDivergence.sky_divergence_zero ha hb hsub htan⟩
  · have hbd := bochner_bound_at_max hb htan hME
    refine ⟨hbd, fun hME0 a ubar hfit => ?_⟩
    have hz : ∀ x : V3, x ⬝ᵥ x = 1 → b x = 0 := fun x hx => by
      have h1 := hbd x hx
      rw [hME0, mul_zero] at h1
      exact NullPenrose.SphereCalculus.eq_zero_of_dot_self_le
        (Real.sqrt_eq_zero'.1 (le_antisymm h1 (Real.sqrt_nonneg _)))
    refine ⟨hz, ?_⟩
    have hpt : ∀ ω : ℝ × ℝ,
        intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2))) = a := fun ω => by
      have hn : b (nS ω.1 ω.2) = 0 := hz _ (NullPenrose.SphereCalculus.nVec_dot_self ω.1 ω.2)
      rw [hn, dotProduct_zero, Real.sqrt_zero]
      exact NullPenrose.Schwarzschild.intercept_zero a
    rw [integral_congr_ae (Eventually.of_forall hpt)] at hfit
    simpa using hfit

  · refine ⟨NullPenrose.SphereGreenOperator.greenOp,
      NullPenrose.SphereGreenOperator.greenOp_isCompact,
      NullPenrose.SphereGreenOperator.norm_greenOp_le, fun f x => ⟨?_, ?_⟩,
      fun f x => NullPenrose.SphereGreenOperator.greenOp_tangent f x,
      fun f x x' => NullPenrose.Potential.Schauder.greenOp_holder f x x',
      fun k F hk hF f hf => ?_, fun w => ⟨fun f hf x => ?_,
        fun θ φ => ⟨NullPenrose.SphereGreenOperator.divS_greenAmb w θ φ,
          NullPenrose.SphereGreenOperator.curlS_greenAmb w θ φ⟩⟩⟩
    · rw [sphProb_eq]
      exact NullPenrose.SphereGreenOperator.integrable_smul_kernel f
        (NullPenrose.SphereGreenOperator.integrable_gK x)
    · rw [sphProb_eq]
      rfl
    · obtain ⟨hB, htan, htr, hdiv, hcurl⟩ := NullPenrose.Potential.greenOp_inverts F hF hk
      rw [show f = NullPenrose.Potential.trace F hF.continuous from ContinuousMap.ext hf]
      refine ⟨_, hB, htan, fun x => ?_, NullPenrose.SphereCalculus.integrable_skyProb
        (hF.continuous.comp NullPenrose.SphereCalculus.continuous_nVec).continuousOn,
        fun θ φ => ⟨hdiv θ φ, hcurl θ φ⟩⟩
      rw [← htr x]
    · rw [show f = NullPenrose.SphereGreenOperator.linF w from ContinuousMap.ext hf]
      exact NullPenrose.SphereGreenOperator.greenOp_linF w x

/-! ## 4. Leray–Schauder continuation (the topological engine of Theorem 12) -/

/-- **Leray–Schauder continuation with index one, and a non-contractive witness.** Let `O` be a
bounded open subset of a real Banach space, star-shaped about `x₀ ∈ O`, and
`H : [0, 1] × closure O → X` a compact homotopy (continuous, with values in one compact set) with
no fixed point on `frontier O`. If `x₀` is the only fixed point of `H 0` in `O` and
`D(Id - H 0)(x₀) = Id`, then `H 1` has a fixed point in `O`. This is the form used in Theorem 12
(`𝒪_*` convex, `lem:apriori` excludes boundary fixed points, `lem:degree` gives the seed). The
witness `g(x, y) = (sin(3y)/2, cos(3x)/2)` on `ℝ²` is not `1`-Lipschitz, so the contraction
principle does not apply, yet it has a fixed point in the unit ball. -/
theorem leraySchauder_continuation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    (∀ (O : Set X) (x₀ : X) (H : ℝ → X → X), IsOpen O → Bornology.IsBounded O → x₀ ∈ O →
      StarConvex ℝ x₀ O → ContinuousOn (uncurry H) (Icc 0 1 ×ˢ closure O) →
      (∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (closure O) K) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier O, H t x ≠ x) → H 0 x₀ = x₀ →
      (∀ x ∈ O, H 0 x = x → x = x₀) →
      HasFDerivAt (fun x => x - H 0 x) (ContinuousLinearMap.id ℝ X) x₀ →
      ∃ x ∈ O, H 1 x = x) ∧
    ∃ p ∈ ball (0 : ℝ × ℝ) 1,
      (Real.sin (3 * p.2) / 2, Real.cos (3 * p.1) / 2) = p ∧
      ¬ LipschitzWith 1 (fun q : ℝ × ℝ => (Real.sin (3 * q.2) / 2, Real.cos (3 * q.1) / 2)) := by
  refine ⟨fun O x₀ H hO hOb hx₀ hstar hH hHK hbd hfix huniq hderiv =>
    NullPenrose.Degree.leraySchauder_continuation hO hOb hx₀ hstar hH hHK hbd hfix huniq hderiv,
    ?_⟩
  obtain ⟨p, hp, hfp⟩ := NullPenrose.Degree.witnessMap_exists_fixedPoint
  exact ⟨p, hp, hfp, NullPenrose.Degree.witnessMap_not_lipschitzWith_one⟩

/-! ## 5. Theorem 8 for round generators at an arbitrary impact field -/

/-- **A fitted round-generator triple.** `a > 0`; a `C²` impact field `b` tangent to `𝕊²` with
`|b| < d_c(a)`; a `C¹` function `u > 0` on the sky (the generators are round, `E = (s + u) Id`);
and the two fitting equations `eq:fit`: `⟨c(a, |b|)⟩ = ⟨u⟩`, and `M⁺ = ζ` on every ray, where for
round generators `M⁺ = L(a, |b|)(div b/2 + u - c(a, |b|) + i curl b/2)` (`eq:moment`). -/
def RoundFit (a : ℝ) (b : V3 → V3) (u : V3 → ℝ) (ζ : ℂ) : Prop :=
  0 < a ∧ ContDiff ℝ 2 b ∧ (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) ∧
    (∀ θ φ, b (nS θ φ) ⬝ᵥ b (nS θ φ) < (3 * Real.sqrt 3 / 2 * a) ^ 2) ∧
    ContDiff ℝ 1 u ∧ (∀ θ φ, 0 < u (nS θ φ)) ∧
    ∫ ω, intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2))) ∂skyProb =
      ∫ ω, u (nS ω.1 ω.2) ∂skyProb ∧
    ∀ θ φ, (Lker a (Real.sqrt (b (nS θ φ) ⬝ᵥ b (nS θ φ))) : ℂ) *
      (((divS b θ φ / 2 + (u (nS θ φ) - intercept a (Real.sqrt (b (nS θ φ) ⬝ᵥ b (nS θ φ)))) :
        ℝ) : ℂ) + ((curlS b θ φ / 2 : ℝ) : ℂ) * Complex.I) = ζ

/-- The normal connection of round generators, `w(s) = (C + (u - s)∇u)/(s + u)²`: the general
solution of the momentum constraint `(r²w)' = -du` (eq. (12) with `q = (s + u)²γ`, no matter),
with integration constant `C(ω)`. -/
def roundCurrent (u : V3 → ℝ) (Cv : ℝ × ℝ → V3) (ω : ℝ × ℝ) (s : ℝ) : V3 :=
  ((s + u (nS ω.1 ω.2)) ^ 2)⁻¹ • (Cv ω + (u (nS ω.1 ω.2) - s) • gradS u ω.1 ω.2)

/-- The current energy of a round generator converges on every ray. -/
private theorem roundCurrent_integrableOn {u : V3 → ℝ} (hupos : ∀ θ φ, 0 < u (nS θ φ))
    (Cv : ℝ × ℝ → V3) (ω : ℝ × ℝ) :
    IntegrableOn (fun s => roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s) (Ioi 0) := by
  have hU := hupos ω.1 ω.2
  have hw : Continuous fun s : ℝ => roundCurrent u Cv ω (max s 0) := by
    unfold roundCurrent
    have hne : ∀ s : ℝ, (max s 0 + u (nS ω.1 ω.2)) ^ 2 ≠ 0 := fun s =>
      pow_ne_zero 2 (by have := le_max_right s 0; linarith)
    exact (Continuous.inv₀ (by fun_prop) hne).smul (by fun_prop)
  have hdot : Continuous fun s : ℝ =>
      roundCurrent u Cv ω (max s 0) ⬝ᵥ roundCurrent u Cv ω (max s 0) := hw.dotProduct hw
  have hc : ContinuousOn (fun s => roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s) (Ici 0) :=
    hdot.continuousOn.congr fun s hs => by
      simp only [max_eq_left (show (0:ℝ) ≤ s from hs)]
  have hdc : (0:ℝ) < NullPenrose.Schwarzschild.dc 1 ^ 2 := by
    have := NullPenrose.Schwarzschild.dc_pos (a := 1) one_pos
    positivity
  have hN := NullPenrose.RoundRay.isRound_roundRay one_pos le_rfl hdc hU (0 : M2)
  exact NullPenrose.RoundRay.integrableOn_of_le_inv_sq hU hc fun s hs =>
    hN.wv2_le (Cv ω) (gradS u ω.1 ω.2) hs

/-- Part (i) of `round_generator_penrose`: Theorem 8 and Schwarzschild rigidity for a given fit. -/
private theorem round_fit_penrose :
    ∀ (a : ℝ) (b : V3 → V3) (u : V3 → ℝ) (ζ : ℂ) (Cv : ℝ × ℝ → V3) (p₀ : ℝ × ℝ → ℝ),
      RoundFit a b u ζ → Continuous Cv → (∀ ω, 0 ≤ p₀ ω) → ContinuousOn p₀ skyRect →
      let aC : ℝ := Real.sqrt (∫ ω, u (nS ω.1 ω.2) ^ 2 ∂skyProb)
      let flat : ℝ × ℝ → ℝ := fun ω =>
        ∫ s in Ioi (0:ℝ), roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s
      let E2 : ℝ := ∫ ω, (u (nS ω.1 ω.2) + u (nS ω.1 ω.2) ^ 2 * p₀ ω + flat ω) ∂skyProb
      (∀ ω, IntegrableOn (fun s => roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s) (Ioi 0)) ∧
      Integrable (fun ω => intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2)))) skyProb ∧
      Integrable (fun ω => u (nS ω.1 ω.2) + u (nS ω.1 ω.2) ^ 2 * p₀ ω + flat ω) skyProb ∧
      Integrable (fun ω => u (nS ω.1 ω.2) ^ 2) skyProb ∧
      aC ≤ E2 ∧ (E2 = aC → a = aC ∧ ζ = 0 ∧ (∀ x : V3, x ⬝ᵥ x = 1 → b x = 0) ∧
        (∀ ω : ℝ × ℝ, u (nS ω.1 ω.2) = aC) ∧ ∀ ω ∈ skyRect,
          p₀ ω = 0 ∧ Cv ω = 0 ∧ ∀ s, roundCurrent u Cv ω s = 0) := by
  intro a b u ζ Cv p₀ hfit hCv hp0 hp0c
  obtain ⟨ha, hb, htan, hsub, hu, hupos, hmean, hplus⟩ := hfit
  let C : NullPenrose.SkyTransport.RoundSkyCone :=
    { a := a, ha := ha, b := b, hb := hb, htan := htan, hsub := hsub, u := u, hu := hu,
      hupos := hupos, Cv := Cv, hCv := hCv, p0 := p₀, hp0 := hp0, hp0c := hp0c, ζ := ζ,
      fit_mean := hmean,
      fit_plus := fun ω => by
        rw [NullPenrose.NonzeroImpactWitness.skyRay_ζr ha hsub hupos ω]
        exact hplus ω.1 ω.2 }
  intro aC flat E2
  have hr0 : ∀ ω : ℝ × ℝ, (C.ray ω).X.r 0 = u (nS ω.1 ω.2) := fun ω =>
    NullPenrose.SkyTransport.skyRay_r0 ha hsub hupos ω
  have hE : C.toSolved.toFitted.Estar2 = E2 := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show (C.ray ω).X.u + (C.ray ω).X.r 0 ^ 2 * p₀ ω + C.Cflat ω = _
    rw [hr0 ω]
    rfl
  have hA : C.toSolved.toFitted.aC = aC := by
    show Real.sqrt (∫ ω, (C.ray ω).X.r 0 ^ 2 ∂NullPenrose.SphereCalculus.skyProb) = _
    simp_rw [hr0]
    rfl
  have hun := C.cont_un
  have i1 : Integrable (fun ω : ℝ × ℝ => u (nS ω.1 ω.2)) skyProb :=
    NullPenrose.SphereCalculus.integrable_skyProb hun.continuousOn
  have i2 : Integrable (fun ω : ℝ × ℝ => u (nS ω.1 ω.2) ^ 2 * p₀ ω) skyProb :=
    NullPenrose.SphereCalculus.integrable_skyProb ((hun.pow 2).continuousOn.mul hp0c)
  have i3 : Integrable flat skyProb := C.int_Cflat
  refine ⟨roundCurrent_integrableOn hupos Cv, NullPenrose.SphereCalculus.integrable_skyProb
    (NullPenrose.SkyDivergence.continuous_intercept_sky ha hb hsub).continuousOn,
    (i1.add i2).add i3,
    NullPenrose.SphereCalculus.integrable_skyProb (hun.pow 2).continuousOn, ?_, fun heq => ?_⟩
  · rw [← hA, ← hE]
    exact C.energy_ge
  · have h := NullPenrose.ShearedNonzeroImpactComplete.schwarzschild_rigidity C
      (by rw [hE, hA]; exact heq)
    rw [hA] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := h
    exact ⟨h1, h2, h3, h4, fun ω hω => ⟨h5 ω hω, h6 ω hω, h8 ω hω⟩⟩

/-- An ambient `C¹` field vanishing on `𝕊²` has vanishing tangential derivatives there. -/
private theorem fderiv_eq_zero_of_vanish {b : V3 → V3} (hb : ContDiff ℝ 1 b)
    (hz : ∀ x : V3, x ⬝ᵥ x = 1 → b x = 0) {x e : V3} (hx : x ⬝ᵥ x = 1) (he : e ⬝ᵥ e = 1)
    (hxe : x ⬝ᵥ e = 0) : fderiv ℝ b x e = 0 := by
  have h1 : HasDerivAt (b ∘ NullPenrose.SphereCalculus.gc x e) (fderiv ℝ b x e) 0 :=
    ((hb.differentiable one_ne_zero) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (NullPenrose.SphereCalculus.hasDerivAt_gc_zero x e)
      (NullPenrose.SphereCalculus.gc_zero x e).symm
  have h2 : HasDerivAt (b ∘ NullPenrose.SphereCalculus.gc x e) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0 : V3)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hz _ (NullPenrose.SphereCalculus.gc_unit hx he hxe t))
  exact h1.unique h2

/-- Theorem 12 and Theorem 8 for round generators. The fitting equations have
a subcritical solution for every positive C² delay. Every fit gives the bound,
and equality is equivalent to the stated Schwarzschild data. -/
theorem round_generator_penrose :
    (∀ (a : ℝ) (b : V3 → V3) (u : V3 → ℝ) (ζ : ℂ) (Cv : ℝ × ℝ → V3) (p₀ : ℝ × ℝ → ℝ),
      RoundFit a b u ζ → Continuous Cv → (∀ ω, 0 ≤ p₀ ω) → ContinuousOn p₀ skyRect →
      let aC : ℝ := Real.sqrt (∫ ω, u (nS ω.1 ω.2) ^ 2 ∂skyProb)
      let flat : ℝ × ℝ → ℝ := fun ω =>
        ∫ s in Ioi (0:ℝ), roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s
      let E2 : ℝ := ∫ ω, (u (nS ω.1 ω.2) + u (nS ω.1 ω.2) ^ 2 * p₀ ω + flat ω) ∂skyProb
      (∀ ω, IntegrableOn (fun s => roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s) (Ioi 0)) ∧
      Integrable (fun ω => intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2)))) skyProb ∧
      Integrable (fun ω => u (nS ω.1 ω.2) + u (nS ω.1 ω.2) ^ 2 * p₀ ω + flat ω) skyProb ∧
      Integrable (fun ω => u (nS ω.1 ω.2) ^ 2) skyProb ∧
      aC ≤ E2 ∧ (E2 = aC → a = aC ∧ ζ = 0 ∧ (∀ x : V3, x ⬝ᵥ x = 1 → b x = 0) ∧
        (∀ ω : ℝ × ℝ, u (nS ω.1 ω.2) = aC) ∧ ∀ ω ∈ skyRect,
          p₀ ω = 0 ∧ Cv ω = 0 ∧ ∀ s, roundCurrent u Cv ω s = 0)) ∧
    (∀ (u : V3 → ℝ) (Cv : ℝ × ℝ → V3) (p₀ : ℝ × ℝ → ℝ), ContDiff ℝ 2 u →
      (∀ x : V3, x ⬝ᵥ x = 1 → 0 < u x) → Continuous Cv → (∀ ω, 0 ≤ p₀ ω) →
      ContinuousOn p₀ skyRect →
      let aC : ℝ := Real.sqrt (∫ ω, u (nS ω.1 ω.2) ^ 2 ∂skyProb)
      let flat : ℝ × ℝ → ℝ := fun ω =>
        ∫ s in Ioi (0:ℝ), roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s
      let E2 : ℝ := ∫ ω, (u (nS ω.1 ω.2) + u (nS ω.1 ω.2) ^ 2 * p₀ ω + flat ω) ∂skyProb
      (∃ (a : ℝ) (b : V3 → V3), RoundFit a b u 0 ∧ (∀ θ φ, curlS b θ φ = 0) ∧
        Integrable (fun ω => intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2)))) skyProb)
      ∧ (∀ ω, IntegrableOn (fun s => roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s) (Ioi 0)) ∧
      Integrable (fun ω => u (nS ω.1 ω.2) + u (nS ω.1 ω.2) ^ 2 * p₀ ω + flat ω) skyProb ∧
      Integrable (fun ω => u (nS ω.1 ω.2) ^ 2) skyProb ∧
      aC ≤ E2 ∧ (E2 = aC ↔ (∀ ω : ℝ × ℝ, u (nS ω.1 ω.2) = aC) ∧ ∀ ω ∈ skyRect,
          p₀ ω = 0 ∧ Cv ω = 0 ∧ ∀ s, roundCurrent u Cv ω s = 0)) ∧
    ∀ (a : ℝ) (b : V3 → V3) (ζ : ℂ), RoundFit a b (fun x => 1 + x 2 / 2) ζ →
      ∃ x : V3, x ⬝ᵥ x = 1 ∧ b x ≠ 0 := by
  refine ⟨round_fit_penrose, fun u Cv p₀ h2 hpos hCv hp0 hp0c => ?_,
    fun a b ζ hfit => ?_⟩
  · intro aC flat E2
    obtain ⟨a, B, ha, hB, htan, hsub, hfit, hdiv, hcurl⟩ :=
      NullPenrose.Potential.Unconditional.thm_fit_unconditional_solved h2 hpos
    have hcS : ∀ θ φ, curlS B θ φ = 0 := fun θ φ =>
      (NullPenrose.SphereCalculus.curlS_eq_curlA B θ φ).trans
        (hcurl _ (NullPenrose.SphereCalculus.nVec_dot_self θ φ))
    have hfitR : RoundFit a B u 0 := by
      refine ⟨ha, hB, htan, fun θ φ => ?_, h2.of_le (by norm_num),
        fun θ φ => hpos _ (NullPenrose.SphereCalculus.nVec_dot_self θ φ), hfit, fun θ φ => ?_⟩
      · exact (Real.sqrt_lt' (NullPenrose.Schwarzschild.dc_pos ha)).1
          (hsub _ (NullPenrose.SphereCalculus.nVec_dot_self θ φ))
      · have e1 : divS B θ φ =
            2 * (intercept a (Real.sqrt (B (nS θ φ) ⬝ᵥ B (nS θ φ))) - u (nS θ φ)) :=
          (NullPenrose.SphereCalculus.divS_eq_divA B θ φ).trans
            (hdiv _ (NullPenrose.SphereCalculus.nVec_dot_self θ φ))
        have e3 : 2 * (intercept a (Real.sqrt (B (nS θ φ) ⬝ᵥ B (nS θ φ))) - u (nS θ φ)) / 2 +
            (u (nS θ φ) - intercept a (Real.sqrt (B (nS θ φ) ⬝ᵥ B (nS θ φ)))) = 0 := by ring
        rw [e1, hcS θ φ, e3]
        simp
    obtain ⟨hray, hic, hint, hu2, hle, -⟩ := round_fit_penrose a B u 0 Cv p₀ hfitR hCv hp0 hp0c
    let Dt : NullPenrose.Theorem12Fit.RoundDatum :=
      { uA := u, huA := h2.of_le (by norm_num), huApos := hpos, Cv := Cv, hCv := hCv, p0 := p₀,
        hp0 := hp0, hp0c := hp0c, A := ∫ ω, u (nS ω.1 ω.2) ∂skyProb,
        κ := NullPenrose.Schwarzschild.dc 1 / 2,
        hκ0 := by have := NullPenrose.Schwarzschild.dc_pos (a := 1) one_pos; positivity,
        hκ := by have := NullPenrose.Schwarzschild.dc_pos (a := 1) one_pos; linarith,
        hA := le_rfl }
    have hiff := NullPenrose.Potential.Unconditional.round_penrose_unconditional_iff Dt h2
    refine ⟨⟨a, B, hfitR, hcS, hic⟩, hray, hint, hu2, hle, fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2', h3, h4⟩ := hiff.1 h
      exact ⟨h1, fun ω hω => ⟨h2' ω hω, h3 ω hω, h4 ω hω⟩⟩
    · exact hiff.2 ⟨h.1, fun ω hω => (h.2 ω hω).1, fun ω hω => (h.2 ω hω).2.1,
        fun ω hω => (h.2 ω hω).2.2⟩
  · obtain ⟨ha, hb, htan, -, -, -, -, hplus⟩ := hfit
    by_contra hz
    push Not at hz
    have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
    have hval : ∀ θ φ : ℝ, (Lker a 0 : ℂ) *
        (((1 + nS θ φ 2 / 2 - a : ℝ) : ℂ)) = ζ := fun θ φ => by
      have hn := NullPenrose.SphereCalculus.nVec_dot_self θ φ
      have hθ := fderiv_eq_zero_of_vanish hb1 hz hn (NullPenrose.SphereCalculus.eθ_dot_self θ φ)
        (NullPenrose.SphereCalculus.nVec_dot_eθ θ φ)
      have hφ := fderiv_eq_zero_of_vanish hb1 hz hn (NullPenrose.SphereCalculus.eφ_dot_self θ φ)
        (NullPenrose.SphereCalculus.nVec_dot_eφ θ φ)
      have hd : divS b θ φ = 0 := by
        show fderiv ℝ b (nS θ φ) (eθ θ φ) ⬝ᵥ eθ θ φ + fderiv ℝ b (nS θ φ) (eφ θ φ) ⬝ᵥ eφ θ φ = 0
        rw [show fderiv ℝ b (nS θ φ) (eθ θ φ) = 0 from hθ,
          show fderiv ℝ b (nS θ φ) (eφ θ φ) = 0 from hφ]
        simp
      have hc : curlS b θ φ = 0 := by
        show fderiv ℝ b (nS θ φ) (eθ θ φ) ⬝ᵥ eφ θ φ - fderiv ℝ b (nS θ φ) (eφ θ φ) ⬝ᵥ eθ θ φ = 0
        rw [show fderiv ℝ b (nS θ φ) (eθ θ φ) = 0 from hθ,
          show fderiv ℝ b (nS θ φ) (eφ θ φ) = 0 from hφ]
        simp
      have h := hplus θ φ
      rw [hd, hc, show b (nS θ φ) = 0 from hz _ hn, dotProduct_zero, Real.sqrt_zero,
        show intercept a 0 = a from NullPenrose.Schwarzschild.intercept_zero a] at h
      rw [← h]
      push_cast
      ring
    have hN := hval 0 0
    have hS := hval π 0
    rw [← hS] at hN
    have hL0 : Lker a 0 = 1 / (2 * a) := NullPenrose.BochnerFit.Lker_zero ha
    have hL : (Lker a 0 : ℂ) ≠ 0 := by
      rw [hL0]
      exact_mod_cast (show (0:ℝ) < 1 / (2 * a) by positivity).ne'
    have h3 := mul_left_cancel₀ hL hN
    simp [nS, Real.cos_zero, Real.cos_pi] at h3
    norm_num at h3

/-! ## 6. Theorem 8 for sheared one-break cones at zero impact, and a sheared cone at `b ≠ 0` -/

/-- `det E = |α|² - |β|² = r²` for the coframe with complex-linear part `α = E⁺` and antilinear
part `β = E⁻`. -/
def shearDet (α β : ℝ × ℝ → ℝ → ℂ) (ω : ℝ × ℝ) (s : ℝ) : ℝ :=
  Complex.normSq (α ω s) - Complex.normSq (β ω s)

/-- The area radius `a∘ = ⟨r_i²⟩^{1/2}` and the energy `2𝓔_* = ⟨u + r_i²p₀ + ∫_0^∞ (|w|² + r²e)⟩`
of `eq:flat`, with `r² = det E`. -/
def shearAC (α β : ℝ × ℝ → ℝ → ℂ) : ℝ := Real.sqrt (∫ ω, shearDet α β ω 0 ∂skyProb)
def shearEnergy (u : ℝ × ℝ → ℝ) (α β : ℝ × ℝ → ℝ → ℂ) (p₀ : ℝ × ℝ → ℝ)
    (w : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ × ℝ → ℝ → ℝ) : ℝ :=
  ∫ ω, (u ω + shearDet α β ω 0 * p₀ ω +
    ∫ s in Ioi (0:ℝ), (‖w ω s‖ ^ 2 + shearDet α β ω s * e ω s)) ∂skyProb

/-- **A fitted zero-impact sheared one-break cone with matter.** On each ray `ω`: a break
`T > 0` with `T + u > 0`. The regularity of the coframe `E ≅ (α, β)` is stated separately before
and after the break: `α` is differentiable on `[0, ∞)` with `α'` continuous there (so `α` is `C¹`
across the break), and `α'` is differentiable on the open interval `(0, T)` (continuity of `α''`
is not assumed); `β` is continuous on `[0, T]` and differentiable on `[0, T)`, `β'` is continuous
on `[0, T]` and differentiable on `(0, T)`. On the tail `s ≥ T` the coframe is `(s + u) Id`
(eq. (10): `α = s + u`, `β = 0`, and `β' = 0` for `s > T`), so `β'` may jump at `T` (`β'(T)` is
the left derivative) and `E` is not assumed globally `C¹`. Further `det E > 0` for `s ≥ 0`;
`E'E⁻¹` is symmetric (`eq:parallel`), `E''E⁻¹` is symmetric of trace `-2j` (`eq:twist`) with null
energy `j ≥ 0` vanishing on the tail and, as an explicit hypothesis, continuous on the closed
interval `[0, T]` of every ray (`ContinuousOn (j ω) (Icc 0 (T ω))`, which the Picone gluing across
the break uses); the matter densities satisfy the dominant-energy cone
`e ≥ 0`, `|J_m|² ≤ 4je` (eq. (5)); and the fit at zero impact, `⟨u⟩ = a` and
`𝒯⁺ - 1 = ∫_0^∞ a(s + a)⁻³α ds - 1 = ζ`. Integrability of `u`, `r_i²`, `r_i²p₀` and the current
energy `∫_0^∞ (|w|² + r²e)` (on each ray and on the sky) is part of the data. -/
def ShearedFit (a : ℝ) (ζ : ℂ) (T u : ℝ × ℝ → ℝ) (α α₁ α₂ β β₁ β₂ : ℝ × ℝ → ℝ → ℂ)
    (j e : ℝ × ℝ → ℝ → ℝ) (p₀ : ℝ × ℝ → ℝ) (w Jm : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  0 < a ∧ (∀ ω, 0 < T ω ∧ 0 < T ω + u ω ∧
    (∀ s, 0 ≤ s → HasDerivAt (α ω) (α₁ ω s) s) ∧ ContinuousOn (α₁ ω) (Ici 0) ∧
    (∀ s ∈ Ioo 0 (T ω), HasDerivAt (α₁ ω) (α₂ ω s) s) ∧
    (∀ s ∈ Ico 0 (T ω), HasDerivAt (β ω) (β₁ ω s) s) ∧ ContinuousOn (β ω) (Icc 0 (T ω)) ∧
    ContinuousOn (β₁ ω) (Icc 0 (T ω)) ∧ (∀ s ∈ Ioo 0 (T ω), HasDerivAt (β₁ ω) (β₂ ω s) s) ∧
    (∀ s, T ω ≤ s → α ω s = ((s + u ω : ℝ) : ℂ)) ∧ (∀ s, T ω ≤ s → β ω s = 0) ∧
    (∀ s, T ω < s → β₁ ω s = 0) ∧ (∀ s, 0 ≤ s → 0 < shearDet α β ω s) ∧
    (∀ s ∈ Ioo 0 (T ω), ((starRingEnd ℂ) (α ω s) * α₁ ω s -
      (starRingEnd ℂ) (β ω s) * β₁ ω s).im = 0) ∧
    (∀ s ∈ Ioo 0 (T ω), (starRingEnd ℂ) (α ω s) * α₂ ω s - (starRingEnd ℂ) (β ω s) * β₂ ω s =
      ((-(j ω s * shearDet α β ω s) : ℝ) : ℂ)) ∧
    ContinuousOn (j ω) (Icc 0 (T ω)) ∧ (∀ s, 0 ≤ j ω s) ∧ (∀ s, T ω < s → j ω s = 0) ∧
    (∀ s, 0 ≤ e ω s) ∧ (∀ s, ‖Jm ω s‖ ^ 2 ≤ 4 * j ω s * e ω s) ∧
    (∫ t in Ioi (0:ℝ), ((a / (t + a) ^ 3 : ℝ) : ℂ) * α ω t) - 1 = ζ ∧
    IntegrableOn (fun s => ‖w ω s‖ ^ 2 + shearDet α β ω s * e ω s) (Ioi 0)) ∧
  ∫ ω, u ω ∂skyProb = a ∧ Integrable u skyProb ∧
  Integrable (fun ω => shearDet α β ω 0) skyProb ∧
  Integrable (fun ω => shearDet α β ω 0 * p₀ ω) skyProb ∧
  Integrable (fun ω => ∫ s in Ioi (0:ℝ), (‖w ω s‖ ^ 2 + shearDet α β ω s * e ω s)) skyProb

/-- Every library `ShearCone` is a `ShearedFit`, including the radial energy bound. -/
private theorem shearedFit_of_cone (C : NullPenrose.GeneralCoframeReduction.ShearCone) :
    ShearedFit C.a C.ζ (fun ω => (C.ray ω).T) (fun ω => (C.ray ω).u) (fun ω => (C.ray ω).α)
      (fun ω => (C.ray ω).α₁) (fun ω => (C.ray ω).α₂) (fun ω => (C.ray ω).β)
      (fun ω => (C.ray ω).β₁) (fun ω => (C.ray ω).β₂) (fun ω => (C.ray ω).j) C.e C.p0 C.w
      C.Jm := by
  refine ⟨C.ha, fun ω => ⟨(C.ray ω).hT, (C.ray ω).hTu, (C.ray ω).hα, (C.ray ω).hα₁c,
    (C.ray ω).hα₂, (C.ray ω).hβ, (C.ray ω).hβc, (C.ray ω).hβ₁c, (C.ray ω).hβ₂,
    (C.ray ω).hαtail, (C.ray ω).hβtail, (C.ray ω).hβ₁tail,
    fun s hs => sub_pos.2 ((C.ray ω).hdet s hs), (C.ray ω).hcof, (C.ray ω).htwist,
    (C.ray ω).hjc, (C.ray ω).hj0, (C.ray ω).hjtail, C.he ω, C.hcone ω, C.fit_plus ω, C.int_radial ω⟩,
    ?_, C.int_u, C.int_ri, C.int_p0, C.int_Cm⟩
  have h := C.fit_mean
  rw [NullPenrose.Schwarzschild.intercept_zero, MeasureTheory.integral_const] at h
  simp only [probReal_univ, one_smul] at h
  exact h.symm

/-- The sheared generator `E = diag(φ, s + u)` at nonzero impact, in the frame adapted to `b`:
profile `m = (1 - s)₊`, `φ = s + u - μm²` with amplitude `μ = κ|b|²`; the profile moment
`A_p(a, y) = ∫_0^∞ k(R(s))m² ds` along the comparison ray of squared impact `y` (`R` the inverse
of the travel time on `R > a/2`); and the current `𝔴 = (rφ)⁻¹(C + (2φ(0) - φ)∇u + (φm² - 2P)Λ)`,
`r = (φ(s + u))^{1/2}`, `P = ∫_0^s φ'm²`, `Λ = κ⟨Db(Jb), Jb⟩|b|⁻²b`,
`Jb = ⟨b, e_θ⟩e_φ - ⟨b, e_φ⟩e_θ`. The projection along `b` enters the scalar exchange
identity. The witness below chooses `C = b` on the sphere. -/
def shM (s : ℝ) : ℝ := max (1 - s) 0
def shPhi (u μ s : ℝ) : ℝ := s + u - μ * shM s ^ 2
def shAp (a y : ℝ) : ℝ :=
  ∫ s in Ioi (0:ℝ), a / Function.invFunOn (travel a (Real.sqrt y)) (Ioi (a / 2)) s ^ 3 * shM s ^ 2
def shCur (b : V3 → V3) (u : V3 → ℝ) (κ : ℝ × ℝ → ℝ) (Cv : ℝ × ℝ → V3) (ω : ℝ × ℝ) (s : ℝ) :
    V3 :=
  let n := nS ω.1 ω.2
  let μ := κ ω * (b n ⬝ᵥ b n)
  let J := (b n ⬝ᵥ eθ ω.1 ω.2) • eφ ω.1 ω.2 - (b n ⬝ᵥ eφ ω.1 ω.2) • eθ ω.1 ω.2
  (Real.sqrt (shPhi (u n) μ s * (s + u n)) * shPhi (u n) μ s)⁻¹ •
    (Cv ω + (2 * shPhi (u n) μ 0 - shPhi (u n) μ s) • gradS u ω.1 ω.2 +
      (shPhi (u n) μ s * shM s ^ 2 - 2 * ((1 - shM s ^ 3) / 3 + μ * (1 - shM s ^ 4) / 2)) •
        ((κ ω * (fderiv ℝ b n J ⬝ᵥ J) / (b n ⬝ᵥ b n)) • b n))

/-- `κ⟨Db(Jb), Jb⟩|b|⁻²b = κĤ₂₂b`: `Jb = |b|ê₂` in the frame adapted to a tangent `b`. -/
private theorem shearΛ_eq {b : V3 → V3} (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
    (κ θ φ : ℝ) :
    (κ * (fderiv ℝ b (NullPenrose.SphereCalculus.nVec θ φ)
        ((b (NullPenrose.SphereCalculus.nVec θ φ) ⬝ᵥ NullPenrose.SphereCalculus.eθ θ φ) •
            NullPenrose.SphereCalculus.eφ θ φ -
          (b (NullPenrose.SphereCalculus.nVec θ φ) ⬝ᵥ NullPenrose.SphereCalculus.eφ θ φ) •
            NullPenrose.SphereCalculus.eθ θ φ) ⬝ᵥ
        ((b (NullPenrose.SphereCalculus.nVec θ φ) ⬝ᵥ NullPenrose.SphereCalculus.eθ θ φ) •
            NullPenrose.SphereCalculus.eφ θ φ -
          (b (NullPenrose.SphereCalculus.nVec θ φ) ⬝ᵥ NullPenrose.SphereCalculus.eφ θ φ) •
            NullPenrose.SphereCalculus.eθ θ φ)) /
        (b (NullPenrose.SphereCalculus.nVec θ φ) ⬝ᵥ b (NullPenrose.SphereCalculus.nVec θ φ))) •
      b (NullPenrose.SphereCalculus.nVec θ φ) =
    (κ * NullPenrose.AdaptedFrame.Hadapt b θ φ 1 1) • b (NullPenrose.SphereCalculus.nVec θ φ) := by
  set n := NullPenrose.SphereCalculus.nVec θ φ with hn
  by_cases hy : b n ⬝ᵥ b n = 0
  · rw [dotProduct_self_eq_zero.1 hy, smul_zero, smul_zero]
  · have hc : Real.sqrt (b n ⬝ᵥ b n) * Real.cos (NullPenrose.AdaptedFrame.ψ b θ φ) =
        b n ⬝ᵥ NullPenrose.SphereCalculus.eθ θ φ := by
      rw [show b n ⬝ᵥ b n = NullPenrose.SphereCalculus.sqS b θ φ from rfl,
        ← NullPenrose.AdaptedFrame.norm_bC htan]
      exact Complex.norm_mul_cos_arg _
    have hs : Real.sqrt (b n ⬝ᵥ b n) * Real.sin (NullPenrose.AdaptedFrame.ψ b θ φ) =
        b n ⬝ᵥ NullPenrose.SphereCalculus.eφ θ φ := by
      rw [show b n ⬝ᵥ b n = NullPenrose.SphereCalculus.sqS b θ φ from rfl,
        ← NullPenrose.AdaptedFrame.norm_bC htan]
      exact Complex.norm_mul_sin_arg _
    have hJ : (b n ⬝ᵥ NullPenrose.SphereCalculus.eθ θ φ) • NullPenrose.SphereCalculus.eφ θ φ -
        (b n ⬝ᵥ NullPenrose.SphereCalculus.eφ θ φ) • NullPenrose.SphereCalculus.eθ θ φ =
        Real.sqrt (b n ⬝ᵥ b n) • NullPenrose.AdaptedFrame.ehat b θ φ 1 := by
      rw [← hc, ← hs]
      simp only [NullPenrose.AdaptedFrame.ehat, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        ↓reduceIte, smul_add, smul_smul]
      module
    have hy0 : 0 ≤ b n ⬝ᵥ b n := NullPenrose.SphereCalculus.dot_self_nonneg' _
    rw [hJ, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← NullPenrose.AdaptedFrame.Hadapt_apply]
    generalize NullPenrose.AdaptedFrame.Hadapt b θ φ 1 1 = H
    congr 1
    rw [show κ * (Real.sqrt (b n ⬝ᵥ b n) * (Real.sqrt (b n ⬝ᵥ b n) * H)) =
      κ * (Real.sqrt (b n ⬝ᵥ b n) * Real.sqrt (b n ⬝ᵥ b n)) * H by ring, Real.mul_self_sqrt hy0]
    field_simp

/-- The canonical comparison ray is the inverse of the Challenge's travel time. -/
private theorem rayY_eq {a y : ℝ} (hy : 0 ≤ y) : NullPenrose.RayFamily.rayY a y =
    Function.invFunOn (NullPenrose.Schwarzschild.travel a (Real.sqrt y)) (Ioi (a / 2)) := by
  have e : NullPenrose.RayFamily.travelY a y = NullPenrose.Schwarzschild.travel a (Real.sqrt y) :=
    funext fun R => (NullPenrose.Fit.travel_sqrt_eq hy R).symm
  unfold NullPenrose.RayFamily.rayY
  rw [e]

/-- The profile moment along the canonical ray is the Challenge's `shAp`. -/
private theorem Ap_eq_shAp {a y : ℝ} (hy : 0 ≤ y) :
    NullPenrose.ShearedComplete.Diag.Ap a y = shAp a y := by
  unfold NullPenrose.ShearedComplete.Diag.Ap
  rw [rayY_eq hy]
  rfl

/-- Ambient gradient, spherical Laplacian and projected gradient. -/
def gradA (f : V3 → ℝ) (x : V3) : V3 := fun i => fderiv ℝ f x (Pi.single i 1)
def lapS (f : V3 → ℝ) (θ φ : ℝ) : ℝ := divS (gradA f) θ φ - 2 * (gradA f (nS θ φ) ⬝ᵥ nS θ φ)
def tgradA (f : V3 → ℝ) (x : V3) : V3 := gradA f x - (gradA f x ⬝ᵥ x) • x

namespace FiniteCut

abbrev B := ℝ × V3
abbrev Lin := V3 →L[ℝ] V3
abbrev Field := B → Lin
abbrev Sky := ℝ × ℝ
def n (ω : Sky) := nS ω.1 ω.2
def U (ω : Sky) : Fin 2 → V3 := ![eθ ω.1 ω.2, eφ ω.1 ω.2]
def project (ω : Sky) (v : V3) : Fin 2 → ℝ := fun i => v ⬝ᵥ U ω i
def block (ω : Sky) (A : Lin) : M2 := Matrix.of fun i j => A (U ω j) ⬝ᵥ U ω i
def g (q : Field) (ω : Sky) (s : ℝ) := block ω (q (s,n ω))
def inv₂ (A : M2) := A.det⁻¹ • (!![A 1 1, -A 0 1; -A 1 0, A 0 0] : M2)
def dr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : B → F) (z : B) :=
  fderiv ℝ f z (1,0)
def proj (x v : V3) := v - (v ⬝ᵥ x) • x
def πx (x : V3) : Lin := ContinuousLinearMap.id ℝ V3 - (LinearMap.toContinuousLinearMap
  { toFun := fun v => v ⬝ᵥ x, map_add' := fun _ _ => add_dotProduct _ _ _,
    map_smul' := fun _ _ => smul_dotProduct _ _ _ } : V3 →L[ℝ] ℝ).smulRight x
def tang (x : V3) (M : Lin) := (πx x).comp (M.comp (πx x))
def tr (x : V3) (M : Lin) : ℝ := (∑ i, M (Pi.single i 1) i) - M x ⬝ᵥ x
def adj (x : V3) (M : Lin) := tang x (tr x M • ContinuousLinearMap.id ℝ V3 - M)
/-- Area density relative to the round metric. -/
def area (q : Field) (z : B) :=
  let A := tang z.2 (q z)
  √(((tr z.2 A)^2 - tr z.2 (A.comp A))/2)
/-- Adjugate of the positive square-root coframe, connection flux and Gauss curvature. -/
def C (q : Field) (z : B) :=
  let r := area q z
  adj z.2 ((1 / √(tr z.2 (q z) + 2*r)) • tang z.2 (q z + r • ContinuousLinearMap.id ℝ V3))
def H (q : Field) (z : B) : V3 :=
  let d : V3 := fun i => tr z.2 (((fderiv ℝ (C q) z).comp
    (ContinuousLinearMap.inr ℝ ℝ V3)).flip (Pi.single i 1))
  (1 / area q z) • proj z.2 (C q z (proj z.2 d))
/-- Round divergence of an angular field. -/
def div (w : B → V3) (s : ℝ) (ω : Sky) :=
  fderiv ℝ w (s,n ω) (0,eθ ω.1 ω.2) ⬝ᵥ eθ ω.1 ω.2 +
  fderiv ℝ w (s,n ω) (0,eφ ω.1 ω.2) ⬝ᵥ eφ ω.1 ω.2
def K (q : Field) (s : ℝ) (ω : Sky) := (1 - div (H q) s ω) / area q (s,n ω)
/-- Raised connection multiplied by the area density. -/
def J (q : Field) (W : B → V3) (z : B) := (1 / area q z) • adj z.2 (q z) (W z)
/-- Angular derivative of the tangential metric in a round frame. -/
def jet (q : Field) (ω : Sky) (s : ℝ) (i : Fin 2) :=
  block ω (fderiv ℝ (fun y => tang y (q (s,y))) (n ω) (U ω i))
/-- A family of positive two-metrics, with terminal graph and affine gauge.
Only the restriction of q to tangent vectors enters the construction.
The trace condition at the graph is equivalent to θ(T)=2/R. -/
structure Sheet where
  T : V3 → ℝ
  R : V3 → ℝ
  q : Field
  time : ContDiff ℝ 3 T
  size : ContDiff ℝ 2 R
  smooth : ContDiff ℝ 4 q
  hT : ∀ x, x ⬝ᵥ x = 1 → 0 < T x
  hR : ∀ x, x ⬝ᵥ x = 1 → 0 < R x
  symmetric : ∀ ω, ∀ s ∈ Icc 0 (T (n ω)), (g q ω s)ᵀ = g q ω s
  det_pos : ∀ ω, ∀ s ∈ Icc 0 (T (n ω)), 0 < (g q ω s).det
  tr_pos : ∀ ω, ∀ s ∈ Icc 0 (T (n ω)), 0 < Matrix.trace (g q ω s)
  graph : ∀ ω, g q ω (T (n ω)) = R (n ω)^2 • (1 : M2)
  normalized : ∀ ω, Matrix.trace (g (dr q) ω (T (n ω))) =
    4 * R (n ω)
/-- Shape, focusing and Codazzi contractions in a round normal frame. -/
def Sheet.optics (S : Sheet) (W : B → V3) (ω : Sky) (s : ℝ) :=
  let z := (s,n ω)
  let A := inv₂ (g S.q ω s)
  let L := (1/2 : ℝ) • (A * g (dr S.q) ω s)
  let j := -(trace ((1/2 : ℝ) • (A * g (dr (dr S.q)) ω s)) - trace (L * L)) / 2
  let D := jet S.q ω s
  let Γ := fun i => Matrix.of fun b c => (∑ a, A b a * (D i a c + D c a i - D a i c)) / 2
  let d := fun i => A * ((1/2 : ℝ) • jet (dr S.q) ω s i - D i * L)
  let β := fun b => (∑ i, (d i + Γ i * L - L * Γ i) i b) - trace (d b)
  let I := project ω (dr W z) + trace L • project ω (W z) + β
  (L, j, I)

def Sheet.Dominant (S : Sheet) (W : B → V3) (e : B → ℝ) : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (S.T (n ω)),
    let A := inv₂ (g S.q ω s)
    let o := S.optics W ω s
    0 ≤ o.2.1 ∧ 0 ≤ e (s,n ω) ∧ (A *ᵥ o.2.2) ⬝ᵥ o.2.2 ≤ 4 * o.2.1 * e (s,n ω)

/-- Equality in one common rest frame, expressed in the original affine levels. -/
def Sheet.Rest (S : Sheet) (W : B → V3) (e p : B → ℝ) (a ν : ℝ) : Prop :=
  ∃ v : V3, ∃ t : ℝ, v ⬝ᵥ v = 1 ∧ ∀ ω, ∀ s ∈ Icc 0 (S.T (n ω)),
    let x := n ω
    let f := Real.cosh t + Real.sinh t * (v ⬝ᵥ x)
    let u := a / f
    let r := s + u
    let b := (Real.sinh t / f) • proj x v
    let o := S.optics W ω s
    g S.q ω s = r^2 • (1 : M2) ∧ o.1 = (1/r) • (1 : M2) ∧ proj x (W (s,x)) = (u/r) • b ∧
      p (s,x) = (-s + (u*s/r) * (b ⬝ᵥ b) - ν*(r^3-u^3))/r^2 ∧ o.2.1 = 0 ∧ o.2.2 = 0 ∧ e (s,x) = 0
/-- Cross-focusing equation in area-density form. -/
def Sheet.Cross (S : Sheet) (W : B → V3) (e p : B → ℝ) (ν : ℝ) : Prop :=
  ∀ s θ φ, s ∈ Ioo 0 (S.T (nS θ φ)) →
    let z := (s,nS θ φ)
    let r := area S.q z
    HasDerivAt (fun t => area S.q (t,nS θ φ) * p (t,nS θ φ))
      (r * (-K S.q s (θ,φ) + div (J S.q W) s (θ,φ)/r + J S.q W z ⬝ᵥ W z/r + e z - 3*ν)) s
/-- Normal connection after graph tilt and normalization. -/
def Sheet.Z (S : Sheet) (W : B → V3) (x : V3) :=
  let z := (S.T x,x)
  let k := tgradA S.T x
  let v : V3 := fun i => dr S.q z (Pi.single i 1) ⬝ᵥ k
  proj x (W z) - (1/(2*S.R x ^ 2)) • proj x v + (1/S.R x) • tgradA S.R x
def Sheet.observed (S : Sheet) (W : B → V3) (p : B → ℝ) (ν : ℝ) (ω : Sky) :=
  let x := n ω
  let z := (S.T x,x)
  let k := tgradA S.T x
  let r := S.R x
  let G := (1 - lapS (fun y => Real.log (S.R y)) ω.1 ω.2) / r^2
  let P := p z + (lapS S.T ω.1 ω.2 + 2 * (k ⬝ᵥ W z) - k ⬝ᵥ k / r) / r^2
  r^3 * G + r^2 * P + r * divS (S.Z W) ω.1 ω.2 + r * (S.Z W x ⬝ᵥ S.Z W x) / 3 + ν * r^3
/-- Finite observation at the graph. The density, area radius and dipole are computed
from the level metric, angular connection and transverse expansion. -/
def Penrose : Prop :=
  ∀ (S : Sheet) (W : B → V3) (e p : B → ℝ) (ν : ℝ),
    ContDiff ℝ 1 W → Continuous e → Continuous p → S.Dominant W e →
    (∀ x, x ⬝ᵥ x = 1 → 0 ≤ p (0,x)) → S.Cross W e p ν → 0 ≤ ν →
    let A := fun ω => √(g S.q ω 0).det
    let a := √(∫ ω, A ω ∂skyProb)
    let F := S.observed W p ν
    let V := fun ω => F ω • (WithLp.toLp 2 (n ω) : E3)
    let D := (1 / 2 : ℝ) • ∫ ω, V ω ∂skyProb
    let E := (∫ ω, F ω ∂skyProb) / 2
    Integrable A skyProb ∧ 0 < a ∧ Integrable F skyProb ∧ Integrable V skyProb ∧
      ‖D‖ < E ∧ √(‖D‖^2 + ((a + ν*a^3)/2)^2) ≤ E ∧
      (E = √(‖D‖^2 + ((a + ν*a^3)/2)^2) ↔ S.Rest W e p a ν)
def Sheet.metric (S : Sheet) : ShearedFit.ScreenMetric :=
  ⟨S.T,S.R,S.q,S.time,S.size,S.smooth,S.hT,S.hR,S.symmetric,S.det_pos,S.tr_pos,S.graph,S.normalized⟩
variable (S : Sheet)
lemma Sheet.area_eq : area S.q = S.metric.rawVolume := rfl
lemma Sheet.C_eq : C S.q = S.metric.rawAdj := rfl
lemma Sheet.H_eq : H S.q = S.metric.rawFlux := by
  funext z
  unfold H
  rw [S.C_eq,S.area_eq]
  rfl
lemma Sheet.K_eq (s : ℝ) (ω : Sky) :
    K S.q s ω = S.metric.intrinsicGauss s ω.1 ω.2 := by
  rw [K,S.H_eq,S.area_eq]
  rfl
lemma Sheet.J_eq (W : B → V3) : J S.q W = S.metric.rawJ W := rfl
lemma Sheet.cross (W : B → V3) (e p : B → ℝ) (ν : ℝ)
    (h : S.Cross W e p ν) : S.metric.Cross S.metric.intrinsicGauss W e p ν := by
  intro s θ φ hs
  have hd := h s θ φ hs
  dsimp only at hd
  rw [S.area_eq,S.J_eq,S.K_eq] at hd
  exact hd
theorem penrose : Penrose := by
  intro S W e p ν hW he hp hd hp₀ hc hν
  have hD : S.metric.Dominant W e := hd
  have hC := S.cross W e p ν hc
  exact ⟨S.metric.area_integrable, S.metric.aC_pos,
    S.metric.energy_integrable W e p hW he hp hD hp₀ hC,
    S.metric.dipole_integrable W e p hW he hp hD hp₀ hC,
    S.metric.future_timelike W e p hW he hp hD hp₀ hC hν,
    S.metric.invariant W e p hW he hp hD hp₀ hC hν,
    S.metric.rest_iff W e p hW he hp hD hp₀ hC hν⟩

/-- The same sheet compared at the proposed coefficient τ and at 1/3. -/
def Sharp : Prop := ∀ ν τ : ℝ, 0 ≤ ν → τ < 1/3 →
  ∃ (S : Sheet) (W : B → V3) (p : B → ℝ), ContDiff ℝ 1 W ∧ Continuous p ∧
    S.Dominant W 0 ∧ (∀ x, x ⬝ᵥ x = 1 → p (0,x) = 0) ∧ S.Cross W 0 p ν ∧
    (∀ ω, ∀ s ∈ Icc 0 (S.T (n ω)), (S.optics W ω s).2 = (0,0)) ∧
    let a := √(∫ ω, √(g S.q ω 0).det ∂skyProb)
    let F := fun ω => S.observed W p ν ω +
      (τ - 1/3) * S.R (n ω) * (S.Z W (n ω) ⬝ᵥ S.Z W (n ω))
    Integrable F skyProb ∧ (∫ ω, F ω ∂skyProb) < a + ν*a^3 ∧
      a + ν*a^3 < (∫ ω, S.observed W p ν ω ∂skyProb)

theorem sharp : Sharp := by
  intro ν τ hν hτ
  obtain ⟨P,hi,hl,hr⟩ := ShearedFit.AffineSphere.Profile.sharp hν hτ
  let A := P.S
  let S : Sheet := ⟨A.T,A.R,A.q,A.time,A.size,A.smooth,A.hT,A.hR,A.symmetric,A.det_pos,A.tr_pos,
    A.graph,A.normalized⟩
  refine ⟨S,P.W,P.p ν,P.W_smooth,P.p_cont ν,P.dominant,fun _ hx => P.initial ν hx,
    ?_,?_,hi,hl,?_⟩
  · intro s θ φ hs
    dsimp only
    rw [S.area_eq,S.J_eq,S.K_eq]
    exact P.cross ν s θ φ hs
  · intro ω s hs
    exact Prod.ext (P.family.focus ω hs.1) (P.current ω hs)
  · have he : P.reading (1/3) ν = S.observed P.W (P.p ν) ν := by
      funext ω
      dsimp only [ShearedFit.AffineSphere.Profile.reading]
      rw [sub_self,zero_mul,zero_mul,add_zero]
      rfl
    rw [he] at hr
    exact hr

abbrev Event := ℝ × ℝ × V3
abbrev FGForm := Event →L[ℝ] Event →L[ℝ] ℝ
abbrev Tensor := Event → FGForm
/-- Generating coordinate vector. -/
def ℓ : Event := (1,0,0)
/-- Transverse coordinate vector. -/
def ℓ' : Event := (0,1,0)
/-- Angular lift in product coordinates. -/
def hor (x : V3) : Event := (0,0,x)
/-- Christoffel form with last index lowered. -/
def Γ (M : Tensor) (y a b c : Event) := (fderiv ℝ M y a b c + fderiv ℝ M y b a c - fderiv ℝ M y c a b)/2
/-- Null contraction of Einstein minus 3νg in an orthonormal screen frame. -/
def stress (M : Tensor) (ν : ℝ) (y u v a : Event) :=
  letI := ContinuousLinearMap.toNormedAddCommGroup (E := Event) (F := FGForm) (σ₁₂ := RingHom.id ℝ)
  letI := ContinuousLinearMap.toNormedSpace (E := Event) (F := FGForm) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
  let k := Γ M y; let t := fun b c d e : Event => let h := b.2.2 ⬝ᵥ c.2.2
    (fderiv ℝ (fderiv ℝ M) y b c d e - h*fderiv ℝ M y (hor y.2.2) d e + (k b c u*k d e u + k b c v*k d e v -
      k b c ℓ*k d e ℓ' - k b c ℓ'*k d e ℓ))/2 - h*M y (hor d.2.2) (hor e.2.2)
  let R := fun b c d e => t b d c e + t c e b d - t b e c d - t c d b e
  let r := fun b c => R u b c u + R v b c v - R ℓ b c ℓ' - R ℓ' b c ℓ
  r ℓ a - ((r u u + r v v - r ℓ ℓ' - r ℓ' ℓ)/2 + 3*ν)*M y ℓ a
open scoped ContDiff in
/-- Fefferman–Graham graph and its metric and Maxwell identification with the Gaussian sheet. -/
def AdSData (L t₀ : ℝ) (φ : B → ℝ) (tt : Event → ℝ) (ta : Event → V3) (aa : Event → Matrix (Fin 3) (Fin 3) ℝ)
    (M W Y : Tensor) (q : Field) (v : V3) (t : ℝ) (J k : B → V3) (T : ℝ → V3 → ℝ) (X : ℝ → Event → Event) : Prop :=
  let S := {x : V3 | x ⬝ᵥ x = 1}; let ν := 1/L^2; let A := fun p : B => (p.1,φ p,p.2)
  let form := fun Z : Tensor => ContDiff ℝ 2 Z ∧ ∀ y u v, Z y u v = -Z y v u
  let closed := fun (Z : Tensor) (y : Event) => ∀ i j k : Event, i.2.2 ⬝ᵥ y.2.2 = 0 → j.2.2 ⬝ᵥ y.2.2 = 0 → k.2.2 ⬝ᵥ y.2.2 = 0 →
    fderiv ℝ Z y i j k + fderiv ℝ Z y j k i + fderiv ℝ Z y k i j = 0
  let G := fun y u v : Event => let z := y.1; L^2/z^2 * (u.1*v.1+ (-(1+z^2/4)^2+z^3*tt y)*u.2.1*v.2.1+
    u.2.1*((z^3 • ta y) ⬝ᵥ v.2.2)+v.2.1*((z^3 • ta y) ⬝ᵥ u.2.2)+u.2.2 ⬝ᵥ ((1-z^2/4)^2 • 1+z^3 • aa y) *ᵥ v.2.2)
  let extendsForm := fun Z : Tensor => ∃ B : Tensor, (∀ x ∈ S, ContDiffAt ℝ ∞ B (0,t₀,x)) ∧ ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x ∈ S,
    let y := A (z,x); ∀ i j : Event, i.2.2 ⬝ᵥ x = 0 → j.2.2 ⬝ᵥ x = 0 → Z (X z y) (fderiv ℝ (X z) y i) (fderiv ℝ (X z) y j) = B y i j
  0 < L ∧ (∀ x ∈ S, let y := (0,t₀,x); φ (0,x) = t₀ ∧ ContDiffAt ℝ ∞ φ (0,x) ∧ ContDiffAt ℝ ∞ tt y ∧
    (∀ i, ContDiffAt ℝ ∞ (fun b => ta b i) y) ∧ (∀ i j, ContDiffAt ℝ ∞ (fun b => aa b i j) y) ∧ trace (aa y) = tt y ∧ ∀ z t, let b := (z,t,x)
    x ⬝ᵥ ta b = 0 ∧ aa b *ᵥ x = 0 ∧ (aa b).IsSymm) ∧
  ContDiff ℝ 6 M ∧ (∀ y u v, M y u v = M y v u) ∧ (∀ y, y.2.2 ∈ S → ∀ u, M y (hor y.2.2) u = 0) ∧
  form W ∧ form Y ∧ (∀ s x u v, q (s,x) u ⬝ᵥ v = M (s,0,x) (hor v) (hor u)) ∧
  (∀ s ≥ 0, ∀ x ∈ S, let y := (s,0,x); (∀ b, M y ℓ b = -b.2.1 ∧ M y ℓ' b = -b.1) ∧ fderiv ℝ M y ℓ' ℓ ℓ = 0 ∧
    (∀ b ≠ 0, b ⬝ᵥ x = 0 → 0 < M y (hor b) (hor b)) ∧ closed W y ∧ closed Y y ∧ ∃ u v, u ⬝ᵥ x = 0 ∧ v ⬝ᵥ x = 0 ∧
      let i := hor u; let j := hor v; M y i i = 1 ∧ M y j j = 1 ∧ M y i j = 0 ∧
      (Y y ℓ ℓ' = W y i j ∧ Y y i j = -W y ℓ ℓ' ∧ Y y ℓ i = W y ℓ j ∧ Y y ℓ j = -W y ℓ i ∧ Y y ℓ' i = -W y ℓ' j ∧ Y y ℓ' j = W y ℓ' i) ∧
      (s = 0 → 0 ≤ Γ M y i ℓ' i + Γ M y j ℓ' j) ∧
      let p := fun f g : Event => W y f i*W y g i + W y f j*W y g j - W y f ℓ*W y g ℓ' - W y f ℓ'*W y g ℓ
      ∀ b : Event, b.2.2 ⬝ᵥ x = 0 → 0 ≤ b.1 → 0 ≤ b.2.1 → M y b b ≤ 0 → 2*(p ℓ b - M y ℓ b/4*(p i i + p j j - p ℓ ℓ' - p ℓ' ℓ)) ≤ stress M ν y i j b) ∧
  extendsForm W ∧ extendsForm Y ∧ v ⬝ᵥ v = 1 ∧ ContDiff ℝ 1 J ∧
  (∀ x ∈ S, J (0,x) = (Real.cosh t+Real.sinh t*(v ⬝ᵥ x))⁻¹ • (x+((Real.cosh t-1)*(v ⬝ᵥ x)+Real.sinh t) • v)) ∧
  (∀ᶠ z in 𝓝[>] (0:ℝ), ContDiff ℝ 6 (T z) ∧ ContDiff ℝ 2 (X z) ∧ ∀ x ∈ S, let p := (z,x); let V := (1,k p)
    0 < T z x ∧ x ⬝ᵥ k p = 0 ∧ (∀ b : B, x ⬝ᵥ b.2 = 0 → G (A p) (fderiv ℝ A p b) (fderiv ℝ A p V) = 0) ∧
    fderiv ℝ J p V = 0 ∧ X z (A p) = (T z (J p),0,J p) ∧ (fderiv ℝ (X z ∘ A) p V).1 < 0 ∧
    (∀ᶠ r in 𝓝 p, r.2 ∈ S → (X z (A r)).2.1 = 0) ∧ ∀ᶠ y in 𝓝 (A p), y.2.2 ∈ S → (X z y).2.2 ∈ S ∧
      ∀ u w : Event, u.2.2 ⬝ᵥ y.2.2 = 0 → w.2.2 ⬝ᵥ y.2.2 = 0 → G y u w = M (X z y) (fderiv ℝ (X z) y u) (fderiv ℝ (X z) y w))
/-- Length of the initial electric and magnetic flux pair. -/
def adsQ (q : Field) (W : Tensor) : ℝ := √((∫ w, √(g q w 0).det * W (0,0,n w) ℓ ℓ' ∂skyProb)^2 + (∫ w, W (0,0,n w) (hor (U w 0)) (hor (U w 1)) ∂skyProb)^2)
/-- Charged AdS, including the uncharged case and examples for every admissible radial mass. -/
def AdS : Prop := (∀ a L m Q : ℝ, 0 < a → 0 < L → 0 ≤ Q → (a+(1/L^2)*a^3+Q^2/a)/2 ≤ m → ∃ t₀ φ tt ta aa M W Y q v T X,
    AdSData L t₀ φ tt ta aa M W Y q v 0 Prod.snd 0 T X ∧ √(∫ w, √(g q w 0).det ∂skyProb) = a ∧ adsQ q W = Q ∧
    3*L/4*(∫ w, tt (0,t₀,n w) ∂skyProb) = m ∧ (3*L/4) • (∫ w, tt (0,t₀,n w) • (WithLp.toLp 2 (n w) : E3) ∂skyProb) = 0 ∧ (Q = 0 → W = 0 ∧ Y = 0)) ∧
  ∀ L t₀ φ tt ta aa M W Y q v t J k T X, AdSData L t₀ φ tt ta aa M W Y q v t J k T X →
  let S := {x : V3 | x ⬝ᵥ x = 1}; let ν := 1/L^2; let H := fun w => tt (0,t₀,n w); let d := fun w => (WithLp.toLp 2 (n w) : E3)
  let D := (3*L/4) • ∫ w, H w • d w ∂skyProb; let E := 3*L/4 * ∫ w, H w ∂skyProb; let a := √(∫ w, √(g q w 0).det ∂skyProb)
  let Q := adsQ q W; let e := √(2*Q^2/(1+√(1+12*ν*Q^2))); let r := max a e; let m := (r+ν*r^3+Q^2/r)/2; let A := fun p : B => (p.1,φ p,p.2)
  Integrable (fun w => √(g q w 0).det) skyProb ∧ 0 < a ∧ Integrable H skyProb ∧ Integrable (fun w => H w • d w) skyProb ∧
  ‖D‖ < E ∧ √(‖D‖^2+m^2) ≤ E ∧ (∃ (w : V3) (l : ℝ), w ⬝ᵥ w = 1 ∧ inner ℝ (WithLp.toLp 2 w : E3) D = -‖D‖ ∧ Real.sinh l = ‖D‖/m ∧
    let f := fun x => Real.cosh l*(Real.cosh (-t)+Real.sinh (-t)*(v ⬝ᵥ x))+Real.sinh l*(w ⬝ᵥ (x+((Real.cosh (-t)-1)*(v ⬝ᵥ x)+Real.sinh (-t)) • v))
    ∃ c : V3 → ℝ, ContDiff ℝ 5 c ∧ (∀ w, c (n w) = f (n w)*deriv (fun s => √√(g q w s).det) 0) ∧
    (E = √(‖D‖^2+m^2) ↔ e ≤ a ∧ ∀ x ∈ S, 0 < c x ∧
    (∀ b, b ⬝ᵥ x = 0 → fderiv ℝ M (0,0,x) ℓ' ℓ (hor b)/2 = fderiv ℝ c x b / c x) ∧
    ∀ s ≥ 0, let y := (s,0,x); ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 → let i := hor u; let j := hor v
      M y i j = ((a+c x*s)/f x)^2*(u ⬝ᵥ v) ∧ (M y i i = 1 → M y j j = 1 → M y i j = 0 →
        stress M ν y i j ℓ' = Q^2/(a+c x*s)^4 ∧ (s = 0 → Γ M y i ℓ' i + Γ M y j ℓ' j = 0)))) ∧
  ∃ (F Z : ℝ → V3 → V3) (C N : ℝ → V3 → Event) (R b : ℝ → V3 → ℝ) (K : ℝ), let h := fun z x u => fderiv ℝ (C z) x u
    let tr₂ := fun (B : V3 → Event) z x u => M (C z x) (fderiv ℝ B x u) (h z x u)+Γ M (C z x) (h z x u) (B x) (h z x u)
    (∀ᶠ z in 𝓝[>] (0:ℝ), ContDiff ℝ 6 (F z) ∧ BijOn (F z) S S ∧ ContDiff ℝ 2 (C z) ∧ ContDiff ℝ 2 (R z) ∧ ContDiff ℝ 1 (N z) ∧
      ContDiff ℝ 1 (Z z) ∧ ContDiff ℝ 1 (b z) ∧ ∀ x ∈ S, let y := C z x; let r := R z x; let l := b z x • ℓ
      ‖F z x-x‖ ≤ K*z^3 ∧ |z*r/L - (1-z^2/4)| ≤ K*z^3 ∧ y = X z (A (z,F z x)) ∧ 0 < r ∧ 0 < b z x ∧ (N z x).2.2 ⬝ᵥ y.2.2 = 0 ∧
      M y l (N z x) = -1 ∧ M y (N z x) (N z x) = 0 ∧ Z z x ⬝ᵥ x = 0 ∧ ∀ u, u ⬝ᵥ x = 0 →
      M y (N z x) (h z x u) = 0 ∧ Z z x ⬝ᵥ u = fderiv ℝ (b z) x u/b z x - Γ M y (h z x u) l (N z x) + fderiv ℝ (R z) x u/r ∧
      ∀ w, w ⬝ᵥ x = 0 → M y (h z x u) (h z x w) = r^2*(u ⬝ᵥ w)) ∧
    (∀ᶠ z in 𝓝[>] (0:ℝ), ∀ w, (∑ i, tr₂ (fun x => b z x • ℓ) z (n w) (U w i)) = 2*R z (n w)) ∧
    ∀ τ : ℝ, let f := fun z w => let x := n w; let r := R z x
      r*(1-lapS (fun y => Real.log (R z y)) w.1 w.2 + divS (Z z) w.1 w.2 + τ*(Z z x ⬝ᵥ Z z x)) +
        (∑ i, tr₂ (N z) z x (U w i)) + ν*r^3 + r^3*((W (C z x) (b z x • ℓ) (N z x))^2 + (Y (C z x) (b z x • ℓ) (N z x))^2)
    (∀ᶠ z in 𝓝[>] (0:ℝ), Integrable (f z) skyProb ∧ Integrable (fun w => f z w • d w) skyProb) ∧
    (∃ B ≥ 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ w, |f z w - 3*L/2*H w| ≤ B*z) ∧ Tendsto (fun z => (∫ w, f z w ∂skyProb)/2) (𝓝[>] 0) (𝓝 E) ∧
    Tendsto (fun z => (1/2:ℝ) • ∫ w, f z w • d w ∂skyProb) (𝓝[>] 0) (𝓝 D)

open NullPenrose.Potential NullPenrose.Uniformization.FG NullPenrose.Uniformization.FG.GaussianEnd in
set_option maxHeartbeats 650000 in
theorem ads : AdS := by
  constructor
  · intro a L m Q ha hL hQ hm
    obtain ⟨A,S,W,Y,O,T,X,rfl,ht,hc,hq,ha',hQ',hw,hj,⟨D⟩,⟨E⟩,he,hd,h0⟩ :=
      Warped.Charged.witness (m := m) ha hL hQ hm
    refine ⟨A.t₀,A.φ,A.tt,A.ta,A.aa,S.M.g,W.F,Y.F,S.angular,O.v,T,X,?_,ha',hQ',
      (LastCut.energy A).trans he,(LastCut.dipole A).trans hd,h0⟩
    refine ⟨A.length,?_,S.smooth,S.M.symm,S.M.normal,⟨W.smooth,W.skew⟩,⟨Y.smooth,Y.skew⟩,
      hq,hc,⟨D.F,?_,?_⟩,⟨E.F,?_,?_⟩,O.unit,contDiff_snd,?_,hj⟩
    · intro x hx
      obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
      let y := Fit.skyPt (θ,φ)
      exact ⟨A.arrival y,A.graph y,A.tt_smooth y,fun i => A.ta_smooth i y,
        fun i j => A.aa_smooth i j y,A.trace y,fun z t =>
          ⟨A.mixed_tan z t y,A.angular_tan z t y,A.symm z t y⟩⟩
    · intro x hx
      obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
      exact D.smooth (Fit.skyPt (θ,φ))
    · filter_upwards [D.match_cut] with z hz x hx
      obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
      exact hz (Fit.skyPt (θ,φ))
    · intro x hx
      obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
      exact E.smooth (Fit.skyPt (θ,φ))
    · filter_upwards [E.match_cut] with z hz x hx
      obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
      exact hz (Fit.skyPt (θ,φ))
    · rw [← ht]
      exact hw
  intro L t₀ φ tt ta aa M W Y q v t J k T X h
  obtain ⟨hL,hA,hd,hs,hn,hW,hY,hq,hm,hX,hZ,hv,hJ,hw,hj⟩ := h
  dsimp only
  let A : Data :=
    ⟨L,t₀,φ,tt,ta,aa,hL,fun x => (hA _ (pt_dot_self x)).2.1,
      fun x => (hA _ (pt_dot_self x)).1,fun x => (hA _ (pt_dot_self x)).2.2.1,
      fun i x => (hA _ (pt_dot_self x)).2.2.2.1 i,
      fun i j x => (hA _ (pt_dot_self x)).2.2.2.2.1 i j,
      fun z t x => ((hA _ (pt_dot_self x)).2.2.2.2.2.2 z t).1,
      fun z t x => ((hA _ (pt_dot_self x)).2.2.2.2.2.2 z t).2.1,
      fun z t x => ((hA _ (pt_dot_self x)).2.2.2.2.2.2 z t).2.2,
      fun x => (hA _ (pt_dot_self x)).2.2.2.2.2.1⟩
  let g : ShearedFit.Horizon.Gaussian.Raw := ⟨M,hd.of_le (by norm_num),hs,hn⟩
  let w : ShearedFit.Horizon.Gaussian.EM.TwoForm := ⟨W,hW.1,hW.2⟩
  let y : ShearedFit.Horizon.Gaussian.EM.TwoForm := ⟨Y,hY.1,hY.2⟩
  have h : BoundaryMaxwell.Conditions g w y A.nu := hm
  let O : ShearedFit.Observer := ⟨v,t,hv⟩
  obtain ⟨R,hr,hr'⟩ := hX
  obtain ⟨P,hp,hp'⟩ := hZ
  let D : BoundaryMaxwell.Compactification A w X := ⟨R,fun x => hr _ (pt_dot_self x),
    hr'.mono fun _ hz x => hz _ (pt_dot_self x)⟩
  let E : BoundaryMaxwell.Compactification A y X := ⟨P,fun x => hp _ (pt_dot_self x),
    hp'.mono fun _ hz x => hz _ (pt_dot_self x)⟩
  exact BoundaryMaxwell.rest_observed (q := q) (O := O) (F := J) (k := k) (T := T)
    (h.matter hd) D E hq hJ hw hj
/-- Angular contraction with the generating null vector. -/
def radiation (F : Tensor) (z : B) : V3 := proj z.2 (fun i => F (z.1,0,z.2) ℓ (hor (Pi.single i 1)))
/-- Angular two-form in the oriented unit area element. -/
def polar (F : Tensor) (z : B) := let T (i j : Fin 3) := F (z.1,0,z.2) (hor (Pi.single i 1)) (hor (Pi.single j 1))
  ![T 1 2,T 2 0,T 0 1] ⬝ᵥ z.2
/-- Flux per luminosity area on a tilted section. -/
def density (F : Tensor) (C : V3 → ℝ) (x : V3) :=
  (polar F (C x,x) + fderiv ℝ C x (radiation F (C x,x) ⨯₃ x))/C x^2
/-- Integral of the tilted flux over the initial sky. -/
def chargeOf (μ : Measure Sph) (C : V3 → ℝ) (F : Tensor) := ∫ x : Sph, let y := WithLp.ofLp (x:E3)
  C y^2*density F C y ∂μ
open scoped ContDiff in
/-- Skew field with the exterior closure law and a smooth inverse-radius radiation profile. -/
def Maxwell (a : ℝ) (F : Tensor) := ContDiff ℝ ∞ F ∧ (∀ y u v, F y u v = - F y v u) ∧
  (∀ r > a, ∀ x : Sph, let y := WithLp.ofLp (x:E3); let D := fderiv ℝ F (r,0,y)
    ∀ u v z : Event, u.2.2 ⬝ᵥ y = 0 → v.2.2 ⬝ᵥ y = 0 → z.2.2 ⬝ᵥ y = 0 →
      D u v z + D v z u + D z u v = 0) ∧
  ∃ f : B → V3, ContDiff ℝ ∞ f ∧ ∀ᶠ r : ℝ in atTop, ∀ y, radiation F (r,y) = (r⁻¹)^1 • f (r⁻¹,y)
/-- Rest-frame pullback of the exterior metric and Koszul connection on the affine cuts. -/
def ExteriorMatch (θ a : ℝ) (h : Fin 3 → Fin 3 → B → ℝ) (w : Fin 3 → B → ℝ)
    (κ : ℝ → V3 → ℝ) (C : V3 → ℝ) (Q : ℝ × E3) (J₀ : Fin 3 → B → ℝ) (j e₀ : B → ℝ)
    (fields : Option (Tensor × Tensor)) : Prop :=
  let f (z : ℝ) := (1-z)*(1-θ^2*z)
  let H (p : B) (i j : Fin 3) := h i j p - ((if i=j then 1 else 0) - p.2 i*p.2 j)
  let L (p : B) (u : V3) : V3 := fun i => (fun k => H p k i) ⬝ᵥ u
  let A (r : ℝ) (x u : V3) := let D := dr (fun p => L p u) (r,x)
    r⁻¹ • u + (1/2:ℝ) • (D - (L (r,x) D - (∑ i, L (r,x) (Pi.single i 1) i) • D))
  ∃ (v : V3) (t : ℝ) (b : V3 → V3) (φ : V3 → ℝ),
    let V : E3 := WithLp.toLp 2 v
    v ⬝ᵥ v = 1 ∧ Q.2 + ((Real.cosh t-1)*inner ℝ V Q.2 + Real.sinh t*Q.1) • V = 0 ∧ 0 < a ∧
    ContDiff ℝ 2 b ∧ (∀ y : V3, y ⬝ᵥ y = 1 → b y ⬝ᵥ y = 0) ∧
    (∀ ω : Sky, b (n ω) ⬝ᵥ b (n ω) < a^2 / sSup ((fun z => z^2*f z) '' Icc 0 1)) ∧
    ContDiff ℝ 3 φ ∧ (∀ y : V3, y ⬝ᵥ y = 1 → ∀ u, y ⬝ᵥ u = 0 → fderiv ℝ φ y u = b y ⬝ᵥ u) ∧
    let G (s : ℝ) (x : V3) : Event := let y := b x ⬝ᵥ b x
      let r := invFun (fun R => ∫ u in a..max (20*a/21) R, 1 / √(1-y*f (a/u)/u^2)) s
      let σ (z : ℝ) := √(1-(y/a^2)*(z^2*f z))
      let J := (∫ z in (0:ℝ)..a/r, 1/σ z)/a
      (φ x-y*((∫ z in (0:ℝ)..a/r, 1/(σ z*(1+σ z)))/a), r, Real.cos (√y*J) • x - (J*Real.sinc (√y*J)) • b x)
    let F (τ : ℝ) (y : V3) := let c := Real.cosh τ; let z := 2*c*(c+Real.sinh τ*(v ⬝ᵥ y))
      let χ := Real.smoothTransition (4*z-1)
      (z*χ+(1-χ)/4)/(2*c)
    let B' (τ : ℝ) (y : V3) := (F τ y)⁻¹ • (y+((Real.cosh τ-1)*(v ⬝ᵥ y)+Real.sinh τ) • v)
    let N (x : V3) (r : ℝ) := Real.exp (-(∫ u in Ioi (max (F t x*C x) r), (F t x)⁻¹*κ (u/F t x) x))
    let R (s : ℝ) (x : V3) := invFun (fun r => ∫ u in F t x*C x..r, N x u) s
    ∀ ω : Sky, let y := n ω; let x := B' (-t) y; let c := Real.cosh t; let d := Real.sinh t
      let Λ (u : V3) := u + (v ⬝ᵥ u) • ((c-1) • v-d • B' t x) + (x ⬝ᵥ u) • ((1-c) • B' t x+d • v)
      let α := Complex.arg ⟨b y ⬝ᵥ U ω 0,b y ⬝ᵥ U ω 1⟩
      let E (i : Fin 2) := if i=0 then Real.cos α • U ω 0+Real.sin α • U ω 1 else -Real.sin α • U ω 0+Real.cos α • U ω 1
      let e (i : Fin 2) : V3 := fun k => Λ (Pi.single k 1) ⬝ᵥ E i
      let T (s : ℝ) (i : Fin 2) := fderiv ℝ (G s) y (E i)
      let g (s : ℝ) (u v : Event) := let r := (G s y).2.1
        (-f (a/r))*u.1*v.1 - u.1*v.2.1 - u.2.1*v.1 + r^2*(u.2.2 ⬝ᵥ v.2.2)
      let P (s : ℝ) (i : Fin 2) := -g s ℓ (T s i)
      let M (s : ℝ) : M2 := Matrix.of fun i j => g s (T s i) (T s j)
      ∀ s ≥ 0, let r := R s x/F t x; let l := (d/F t x) • proj x v
        let a' := r • (-l + (R s x)⁻¹ • tgradA (R s) x)
        let W (i : Fin 2) := let u := e i
          F t x*((fun k => w k (r,x)) ⬝ᵥ u + κ r x*(a' ⬝ᵥ u) - (a' ⬝ᵥ A r x u) - (l ⬝ᵥ u) -
            fderiv ℝ (fun z => Real.log (N z (R s z))) x u)
        M s = Matrix.of (fun i j => R s x ^ 2 * ((e j-(x ⬝ᵥ e j) • x+L (r,x) (e j)) ⬝ᵥ e i)) ∧
        (0 < s → ∃ V : Fin 2 → ℝ, M s *ᵥ V = P s ∧ ∀ i,
          HasDerivAt (fun u => -P u i + (M u *ᵥ V) i) (-2*W i) s) ∧
        (0 < s → ∀ W U : Tensor, fields = some (W,U) →
          let Z := deriv (fun t => G t y) s; let R' := (G s y).2.1
          let ℱ (u v : Event) := θ*a/R'^2*(u.2.1*v.1-u.1*v.2.1)
          let α (i : Fin 2) := ℱ Z (T s i)
          let ρ := √(M s).det; let E' (A : Tensor) := density A (fun z => R s z/F t z) x
          let B' := -l + (R s x)⁻¹ • tgradA (R s) x
          let k := B' - (L (r,x) B' - (∑ i, L (r,x) (Pi.single i 1) i) • B')
          let q := F t x * N x (R s x)
          let β (i : Fin 2) := F t x*((q⁻¹ • radiation U (r,x)) ⬝ᵥ e i)
          ∃ V d : Fin 2 → ℝ, M s *ᵥ V = P s ∧ M s *ᵥ d = α ∧ β = ρ • ![-d 1,d 0] ∧
            E' U = ℱ Z ℓ + (V ⬝ᵥ α) ∧ E' W = ℱ (T s 0) (T s 1)/ρ ∧
            j (r,x)/q^2 = (θ*a*√(b y ⬝ᵥ b y)/R'^3)^2 ∧
            e₀ (r,x)+(k ⬝ᵥ (fun i => J₀ i (r,x)))/r + j (r,x)*(k ⬝ᵥ B') = (E' U)^2+(E' W)^2)
/-- Dominant cone after subtracting both Maxwell contributions. -/
def Residual (a : ℝ) (h : Fin 3 → Fin 3 → B → ℝ) (J : Fin 3 → B → ℝ) (j e : B → ℝ) (W U : Tensor) :=
  ∀ r > a, ∀ x : Sph, let y := WithLp.ofLp (x:E3); let z := (r,y)
    let H (i k : Fin 3) := h i k z - ((if i=k then 1 else 0) - y i*y k)
    let L (v : V3) : V3 := fun i => (fun k => H k i) ⬝ᵥ v
    let B (v : V3) := v - (L v - (∑ i, L (Pi.single i 1) i) • v)
    let u := radiation U z; let w := radiation W z; let p := polar U z/r^2; let b := polar W z/r^2
    let I := j z - (B u ⬝ᵥ u)/r^2; let K := e z - (p^2+b^2)
    let V := (fun i => J i z) - (2:ℝ) • (p • w - b • u)
    u ⨯₃ y = B w ∧ w ⨯₃ y = -(B u) ∧ 0 ≤ I ∧ 0 ≤ K ∧ B V ⬝ᵥ V ≤ 4*r^2*(I*K)

open NullPenrose.Uniformization.Bondi NullPenrose.Uniformization.Bondi.Rest.Affine
  NullPenrose.Uniformization.Bondi.Luminosity NullPenrose.ShearedFit in
set_option maxHeartbeats 700000 in
private theorem exterior_match (C : Cut) (X : Fields) (Q : Rest.Four) (θ : RN.Voltage) :
    (∃ O : Observer, (Rest.action O Q).2 = 0 ∧
      ∃ (Z : RN.Test θ) (ψ : V3 → ℝ), Z.a = C.areaRadius ∧ Transport.Reading.Matches C O X Z ψ) ↔
    ExteriorMatch θ C.areaRadius (fun i j => (X.g i j).val) (fun i => (X.w i).val) X.kappa C.radius Q
      (fun i => (X.J i).val) X.j.val X.e.val none := by
  constructor
  · rintro ⟨⟨v,t,hv⟩,hQ,⟨a,b,ha,hb,ht,hs⟩,ψ,he,⟨hψ,hg⟩,hm⟩
    change a = C.areaRadius at he
    subst a
    exact ⟨v,t,b,ψ,hv,hQ,ha,hb,ht,hs,hψ,hg,fun ω s h =>
      ⟨(hm ω s h).1,(hm ω s h).2,fun _ _ _ e => nomatch e⟩⟩
  rintro ⟨v,t,b,ψ,hv,hQ,ha,hb,ht,hs,hψ,hg,hm⟩
  exact ⟨⟨v,t,hv⟩,hQ,⟨_,b,ha,hb,ht,hs⟩,ψ,rfl,⟨hψ,hg⟩,fun ω s h =>
    ⟨(hm ω s h).1,(hm ω s h).2.1⟩⟩
open NullPenrose.Uniformization.Bondi NullPenrose.Uniformization.Bondi.Rest.Affine
  NullPenrose.Uniformization.Bondi.Luminosity NullPenrose.ShearedFit
  NullPenrose.ShearedFit.Horizon.Gaussian NullPenrose.Uniformization.Bondi.Rest.Affine.Transport in
open scoped ContDiff in
private theorem is_field {a : ℝ} {F : Tensor} (h : Maxwell a F) :
    ∃ W : EM.TwoForm, W.F = F ∧
      (∀ r > a, ∀ x : Sph, W.ClosedAt (r,0,WithLp.ofLp (x:E3))) ∧ ScaledOrder 1 2 W.radiation := by
  obtain ⟨hF,hs,hc,f,hf,ht⟩ := h
  let W : EM.TwoForm := ⟨F,hF.of_le (by simp),hs⟩
  have hreg : ContDiff ℝ ∞ (radiation F) := by
    have hv : ContDiff ℝ ∞ (fun z : B => F (z.1,0,z.2)) := hF.comp (by fun_prop)
    have hw : ContDiff ℝ ∞ (fun z : B => fun i : Fin 3 => F (z.1,0,z.2) ℓ (hor (Pi.single i 1))) :=
      contDiff_pi.mpr fun i => (hv.clm_apply contDiff_const).clm_apply contDiff_const
    have hd : ContDiff ℝ ∞ (fun z : B =>
        (fun i : Fin 3 => F (z.1,0,z.2) ℓ (hor (Pi.single i 1))) ⬝ᵥ z.2) :=
      ContDiff.sum fun i _ => (contDiff_pi.mp hw i).mul (contDiff_pi.mp contDiff_snd i)
    exact hw.sub (hd.smul contDiff_snd)
  exact ⟨W,rfl,hc,Compact.Profile.scaled (show Compact.Profile 1 W.radiation f from ⟨hreg,hf,ht⟩) 2⟩
open NullPenrose.Uniformization.Bondi NullPenrose.Uniformization.Bondi.Rest.Affine
  NullPenrose.Uniformization.Bondi.Luminosity NullPenrose.ShearedFit
  NullPenrose.ShearedFit.Horizon.Gaussian NullPenrose.Uniformization.Bondi.Rest.Affine.Transport in
set_option maxHeartbeats 1000000 in
private theorem exterior_charged (C : Cut) (X : Fields) (Q : Rest.Four) (W U : EM.TwoForm) :
    Light.Pullback C X Q W U ↔
      let q := Light.total C W U
      (∀ x : Sph, Compact.graphPressure X C (WithLp.ofLp (x:E3)) = 0) ∧
      ∃ c k θ : ℝ, c^2 + k^2 = 1 ∧ θ ∈ Icc (0:ℝ) 1 ∧ θ * C.areaRadius = q ∧
        let U' : Tensor := fun y => c • U.F y + k • W.F y
        let W' : Tensor := fun y => c • W.F y + (-k) • U.F y
        chargeOf SphereGreenOperator.skyMeasure C.radius U' = q ∧
        chargeOf SphereGreenOperator.skyMeasure C.radius W' = 0 ∧
        ExteriorMatch θ C.areaRadius (fun i j => (X.g i j).val) (fun i => (X.w i).val) X.kappa C.radius Q
          (fun i => (X.J i).val) X.j.val X.e.val (some (W',U')) := by
  constructor
  · rintro ⟨c,k,hc,hU,hW,⟨v,t,hv⟩,hr,θ,⟨a,b,ha,hb,ht,hs⟩,ψ,he,hq,hp,⟨⟨hψ,hg⟩,hm⟩,hd⟩
    change a = C.areaRadius at he
    subst a
    refine ⟨hp,c,k,θ,hc,θ.property,hq,hU,hW,v,t,b,ψ,hv,hr,ha,hb,ht,hs,hψ,hg,
      fun ω s h => ⟨(hm ω s h).1,(hm ω s h).2,?_⟩⟩
    rintro hs _ _ hF
    cases hF
    exact hd ω s hs
  rintro ⟨hp,c,k,θ,hc,hθ,hq,hU,hW,v,t,b,ψ,hv,hr,ha,hb,ht,hs,hψ,hg,hm⟩
  refine ⟨c,k,hc,hU,hW,⟨v,t,hv⟩,hr,⟨θ,hθ⟩,⟨_,b,ha,hb,ht,hs⟩,ψ,rfl,hq,hp,⟨⟨hψ,hg⟩,?_⟩,?_⟩
  · exact fun ω s h => ⟨(hm ω s h).1,(hm ω s h).2.1⟩
  exact fun ω s h => (hm ω s h.le).2.2 h _ _ rfl
open NullPenrose.Uniformization.Bondi NullPenrose.Uniformization.Bondi.Rest.Affine
  NullPenrose.Uniformization.Bondi.Luminosity NullPenrose.ShearedFit
  NullPenrose.ShearedFit.Horizon.Gaussian NullPenrose.Uniformization.Bondi.Rest.Affine.Transport in
set_option maxHeartbeats 800000 in
private theorem maxwell_source {X : Fields} {p : Ex} {a : ℝ}
    (Y : Rest.Smooth.Orders X) (s : X.Solves p a) {W U : Tensor}
    (hw : Maxwell a W) (hu : Maxwell a U)
    (hr : Residual a (fun i j => (X.g i j).val) (fun i => (X.J i).val) X.j.val X.e.val W U) :
    ∃ F G : EM.TwoForm, F.F = W ∧ G.F = U ∧ Light.Source (Y.expansion s) (Rest.Affine.Radiation.fromFields X) F G a := by
  obtain ⟨F,rfl,hF,tF⟩ := is_field hw
  obtain ⟨G,rfl,hG,tG⟩ := is_field hu
  refine ⟨F,G,rfl,rfl,hF,hG,?_,?_,tG,tF⟩
  · intro r h x
    dsimp only
    have h₀ := hr r h x
    constructor <;> rw [Reading.reciprocal_eq]
    · exact h₀.1
    · exact h₀.2.1
  intro r h x
  dsimp only
  have h₀ := (hr r h x).2.2
  constructor
  · rw [Light.focus,Rest.Matter.charge,Reading.reciprocal_eq]
    exact h₀.1
  · exact h₀.2.1
  rw [Light.focus,Rest.Matter.charge,Rest.Matter.charge,Reading.reciprocal_eq,Reading.reciprocal_eq]
  exact h₀.2.2
open scoped ContDiff in
/-- Intrinsic luminosity equations, graph inequality, conformal skies, rigidity and Bondi–Sachs limits. -/
def Bondi : Prop :=
  ∀ (h : Fin 3 → Fin 3 → B → ℝ) (w J : Fin 3 → B → ℝ) (p j e : B → ℝ) (C : V3 → ℝ) (a : ℝ),
    0 < a → (∀ i k, ContDiff ℝ ∞ (h i k)) → (∀ i, ContDiff ℝ ∞ (w i)) →
    (∀ i, ContDiff ℝ ∞ (J i)) → ContDiff ℝ ∞ p → ContDiff ℝ ∞ j → ContDiff ℝ ∞ e →
    ContDiff ℝ 4 C → (∀ y, 0 < C y) →
    let I := Fin 3
    let T := I → I → V3 → ℝ
    let n (x : Sph) := WithLp.ofLp (x : E3)
    let E (y : V3) (i : I) := (Pi.single i 1 : V3) - (y ⬝ᵥ (Pi.single i 1 : V3)) • y
    let D (i : I) (f : V3 → ℝ) y := fderiv ℝ f y (E y i)
    let g (i k : I) (y : V3) := (if i = k then 1 else 0) - y i * y k
    let H (r : ℝ) (i k : I) (y : V3) := h i k (r,y) - g i k y
    let z (b : B) := b.1^2 * p b + b.1
    let profile (k : ℕ) (f : B → ℝ) := ∃ u : B → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᶠ r : ℝ in atTop, ∀ y, f (r,y) = (r⁻¹)^k * u (r⁻¹,y)
    (∀ i k, profile 1 (fun b => H b.1 i k b.2)) → (∀ i, profile 1 (w i)) →
    profile 4 j → profile 4 e → profile 0 z →
    let A (r : ℝ) (i k : I) y := (if i = k then 1 else 0) +
      ((∑ l, H r l l y) * g i k y - H r i k y)
    let B₁ (L : T) (l i k : I) y := D l (L i k) y + y i * L l k y + y k * L i l y
    let Γ (r : ℝ) (l i k : I) y := ∑ b, A r l b y *
      ((B₁ (H r) i k b y + B₁ (H r) k i b y - B₁ (H r) b i k y) / 2)
    let B₂ (r : ℝ) (l b i k : I) y := D l (Γ r b i k) y + y b * Γ r l i k y +
      y i * Γ r b l k y + y k * Γ r b i l y
    let K (r : ℝ) (y : V3) := (∑ i, ∑ k, A r i k y * (g i k y + ∑ l,
      (B₂ r l l i k y - B₂ r k l i l y + ∑ b,
        (Γ r l l b y * Γ r b i k y - Γ r l k b y * Γ r b i l y)))) / 2
    let S (r : ℝ) (i k : I) (y : V3) := ∑ l, A r l i y * dr (h k l) (r,y)
    let κ (r : ℝ) (y : V3) := r/2 * ((∑ i, ∑ k, (S r i k y/2) * (S r k i y/2)) + 2*j (r,y))
    let L (r : ℝ) (k : I) (y : V3) := ∑ i, (B₁ (S r) i i k y + ∑ b,
      (Γ r i i b y * S r b k y - Γ r b i k y * S r i b y)) / 2
    let up (f : I → B → ℝ) (r : ℝ) (i : I) (y : V3) := ∑ k, A r i k y * f k (r,y)
    let sq (f : I → B → ℝ) (r : ℝ) (y : V3) := ∑ i, f i (r,y) * up f r i y
    let divW (r : ℝ) (y : V3) := ∑ i, (D i (up w r i) y + y i * up w r i y +
      ∑ k, Γ r i i k y * up w r k y)
    (∀ r > a, ∀ x : Sph, let y := n x; let b := (r,y)
      (∀ i k, h i k b = h k i b) ∧ (∀ k, ∑ i, y i * h i k b = 0) ∧
      (∑ i, ∑ k, (h i i b * h k k b - h i k b * h i k b)) = 2 ∧
      ∑ i, y i * w i b = 0 ∧ ∑ i, y i * J i b = 0 ∧ 0 ≤ j b ∧ 0 ≤ e b ∧
      sq J r y ≤ 4*r^2*(j b * e b)) →
    (∀ r > a, ∀ x : Sph, ∀ i, let y := n x
      2*r*w i (r,y) + r^2*dr (w i) (r,y) = r^2*(-L r i y + D i (κ r) y + J i (r,y))) →
    (∀ r > a, ∀ x : Sph, let y := n x
      dr z (r,y) + κ r y * z (r,y) = 1 - K r y + divW r y + sq w r y + r * κ r y + r^2 * e (r,y)) →
    let d := tgradA (fun y => Real.log (C y))
    let v (y : V3) (i : I) := d y i - ((∑ k, H (C y) k i y * d y k) - (∑ k, H (C y) k k y) * d y i)
    let pressure (y : V3) := let r := C y
      p (r,y) + (∑ i, fderiv ℝ v y (E y i) i)/r + 2*((fun i => w i (r,y)) ⬝ᵥ v y)/r + κ r y * (d y ⬝ᵥ v y)
    (∀ x, a < C (n x)) → (∀ x, 0 ≤ pressure (n x)) →
    let M (ρ : Sph → ℝ) (F : Sph → E3) (f : Sph → ℝ) :=
      ((∫ x, ρ x * f x ∂sphProb)/2, (2:ℝ)⁻¹ • ∫ x, (ρ x * f x) • F x ∂sphProb)
    let N := M (fun _ => 1) (fun x => (x : E3))
    let P (r : ℝ) := N (fun x => z (r,n x))
    let R := √(∫ x, C (n x)^2 ∂sphProb)
    (∀ r, Integrable (fun x => z (r,n x)) sphProb ∧
      Integrable (fun x => z (r,n x) • (x:E3)) sphProb) ∧
    IntegrableOn (deriv P) (Ioi a) ∧ ∃ Q : ℝ × E3, Tendsto P atTop (𝓝 Q) ∧
    ‖Q.2‖ < Q.1 ∧ √(‖Q.2‖^2 + (R/2)^2) ≤ Q.1 ∧
    (Q.1 = √(‖Q.2‖^2 + (R/2)^2) ↔ (∀ x, pressure (n x) = 0) ∧
      (∀ x, ∀ r ≥ C (n x), j (r,n x) = 0 ∧ e (r,n x) = 0 ∧ ∀ i, J i (r,n x) = 0) ∧ ExteriorMatch 0 R h w κ C Q J j e none) ∧
    (∀ W U, Maxwell a W → Maxwell a U → Residual a h J j e W U →
      let good (T : Tensor) := Integrable (fun x => C (n x)^2*density T C (n x)) sphProb
      good W ∧ good U ∧ let q := √((chargeOf sphProb C U)^2+(chargeOf sphProb C W)^2); let b := max R q
      let L := √(‖Q.2‖^2 + ((b+q^2/b)/2)^2)
      L ≤ Q.1 ∧ (Q.1 = L ↔ (∀ x, pressure (n x) = 0) ∧ ∃ c k θ : ℝ, c^2+k^2 = 1 ∧ θ ∈ Icc 0 1 ∧ θ*R = q ∧
        let U' : Tensor := fun y => c • U y + k • W y; let W' : Tensor := fun y => c • W y + (-k) • U y
        chargeOf sphProb C U' = q ∧ chargeOf sphProb C W' = 0 ∧ ExteriorMatch θ R h w κ C Q J j e (some (W',U'))) ∧
        (R < q → L < Q.1)) ∧
    (∀ (q V : B → ℝ) (U : I → B → ℝ), ContDiff ℝ ∞ q → ContDiff ℝ ∞ V → (∀ i, ContDiff ℝ ∞ (U i)) →
      (∀ r > a, ∀ x : Sph, let y := n x; let b := (r,y)
        ∑ i, y i * U i b = 0 ∧ dr q b = κ r y * q b ∧
        (∀ i, r^2 * (∑ k, h k i b * dr (U k) b) = 2*q b*w i b - D i (fun t => q (r,t)) y) ∧
        q b * p b = (∑ i, D i (fun t => U i (r,t)) y) - V b/r^2) →
      Tendsto (fun r => ∫ x, ‖q (r,n x)-1‖ ∂sphProb) atTop (𝓝 0) →
      Tendsto (fun r => ∫ x, ‖(WithLp.toLp 2 (fun i => U i (r,n x)) : E3)‖ ∂sphProb) atTop (𝓝 0) →
      (∀ r, Integrable (fun x => r - V (r,n x)) sphProb ∧
        Integrable (fun x => (r - V (r,n x)) • (x:E3)) sphProb) ∧
      Tendsto (fun r => N (fun x => r - V (r,n x))) atTop (𝓝 Q) ∧
      ∀ m : Sph → ℝ, Integrable m sphProb →
        Tendsto (fun r => ∫ x, ‖(r - V (r,n x))/2 - m x‖ ∂sphProb) atTop (𝓝 0) →
        Q = (∫ x, m x ∂sphProb, ∫ x, m x • (x:E3) ∂sphProb)) ∧
    ∃ (ρ : ℝ → Sph → ℝ) (F : ℝ → V3 → V3) (b : ℝ → ℝ),
      let Z (τ r : ℝ) (x : Sph) := let y := n x
        z (r,y) + r * (K r y - 1 + divW r y + τ * sq w r y)
      let Y (r : ℝ) (x : Sph) := (WithLp.toLp 2 (F r (n x)) : E3)
      Tendsto (fun r => √r * b r) atTop (𝓝 0) ∧
      (∀ᶠ r in atTop, (∀ x, |ρ r x - 1| ≤ b r) ∧
        (∀ i x, |F r (n x) i - n x i| ≤ b r ∧ ∀ k, |D k (fun y => F r y i - y i) (n x)| ≤ b r) ∧
        (∀ x, 0 < ρ r x) ∧ (∀ x, ContDiffAt ℝ 1 (F r) (n x)) ∧
        (∃ φ : Sph ≃ₜ Sph, ∃ G : V3 → V3, ContDiff ℝ 1 G ∧
          (∀ x, n (φ x) = F r (n x)) ∧ ∀ x, n (φ.symm x) = G (n x)) ∧
        (∀ x u v, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 → u ⨯₃ v = n x →
          0 < fderiv ℝ (F r) (n x) u ⬝ᵥ (fderiv ℝ (F r) (n x) v ⨯₃ F r (n x))) ∧
        (∀ x u v, n x ⬝ᵥ u = 0 → n x ⬝ᵥ v = 0 →
          (∑ i, (∑ k, h k i (r,n x) * u k) * v i) = ρ r x ^ 2 *
            (fderiv ℝ (F r) (n x) u ⬝ᵥ fderiv ℝ (F r) (n x) v)) ∧
        ∀ τ, Integrable (fun x => ρ r x * Z τ r x) sphProb ∧
          Integrable (fun x => (ρ r x * Z τ r x) • Y r x) sphProb) ∧
      ∀ τ, Tendsto (fun r => M (ρ r) (Y r) (Z τ r)) atTop (𝓝 Q)



open scoped ContDiff in
open NullPenrose.Uniformization.Bondi NullPenrose.Uniformization.Bondi.Rest.Affine
  NullPenrose.Uniformization.Bondi.Luminosity in
set_option maxHeartbeats 1800000 in
theorem bondi : Bondi := by
  unfold Bondi
  rw [sphProb_eq]
  intro h w J p j e C a ha hh hw hJ hp hj he hC hC₀ I T n E D g H z profile
    hH hW hj₀ he₀ hz₀ A B₁ Γ B₂ K S κ L up sq divW hg hconn hz d v pressure hCa hpres M N P R
  let X : Fields := ⟨fun i k => ⟨h i k,hh i k⟩,fun i => ⟨w i,hw i⟩,
    ⟨p,hp⟩,⟨j,hj⟩,⟨e,he⟩,fun i => ⟨J i,hJ i⟩⟩
  let G : Cut := ⟨C,hC₀,hC⟩
  choose H₀ hH₀ tH using hH
  choose W₀ hW₀ tW using hW
  obtain ⟨j₀,hj₁,tj⟩ := hj₀
  obtain ⟨e₀,he₁,te⟩ := he₀
  obtain ⟨z₀,hz₁,tz⟩ := hz₀
  have hreg (i k : Fin 3) : ContDiff ℝ ∞ (SkyFamily.perturb X i k) := by
    refine (hh i k).sub ?_
    unfold Ambient.sphere
    fun_prop
  let Y : Compact.Profiles X :=
    ⟨H₀,W₀,z₀,j₀,e₀,fun i k => ⟨hreg i k,hH₀ i k,tH i k⟩,
      fun i => ⟨hw i,hW₀ i,tW i⟩,⟨X.z.smooth,hz₁,tz⟩,⟨hj,hj₁,tj⟩,⟨he,he₁,te⟩⟩
  have s := Y.solves ⟨3,show (2:ℝ)<3 by norm_num⟩ ha hg hconn hz
  obtain ⟨ht,hi,-⟩ := Y.complete G s hCa hpres
  have hr := Transport.Reading.schwarzschild_explicit G (Y.orders s) s Y.differentiated hCa hpres
  rw [exterior_match] at hr
  refine ⟨fun r => ?_,Y.variation a,_,Y.normalized,ht,hi,hr,?_,?_,?_⟩
  · have hn := X.normalized_integrals r
    simpa only [one_mul] using! And.intro hn.time.int hn.space.int
  · intro W U hW hU hD
    obtain ⟨F,G',rfl,rfl,hs⟩ := maxwell_source (Y.orders s) s hW hU hD
    have hc := Transport.Light.charged_explicit G (Y.orders s) s Y.differentiated hCa hpres hs
    dsimp only at hc
    rw [exterior_charged] at hc
    have hi (A : ShearedFit.Horizon.Gaussian.EM.TwoForm) :=
      Potential.Schauder.integrable_of_cont (((G.smooth.continuous.comp Potential.continuous_pt).pow 2).mul
        ((Transport.initialFlux_continuous G A).comp Potential.continuous_pt))
    exact ⟨hi F,hi G',hc⟩
  · intro q V U hq hV hU hQ nq nU
    let B' : Sachs := ⟨⟨q,hq⟩,fun i => ⟨U i,hU i⟩,⟨V,hV⟩⟩
    have hc : B'.Coordinates X a :=
      ⟨fun r t x => (hQ r t x).1,fun r t x => (hQ r t x).2.1,
        fun r t x => (hQ r t x).2.2.1,fun r t x => (hQ r t x).2.2.2⟩
    have hn : B'.Normalized := ⟨nq,nU⟩
    refine ⟨fun r => ?_,Y.sachs s hc hn,?_⟩
    · have h : Continuous (fun x => r - B'.V.atPoint r x) :=
        continuous_const.sub (B'.V.point_cont r)
      exact ⟨Potential.Schauder.integrable_of_cont h,
        Potential.Schauder.integrable_of_cont (h.smul continuous_subtype_val)⟩
    intro m hm hl
    obtain ⟨h₁,h₂⟩ := hc.mass_aspect hn s Y.normalized hm hl
    exact Prod.ext h₁.eq.symm h₂.eq.symm
  obtain ⟨ρ,F,b,hb,hcuts,hlim⟩ := Y.physical s
  refine ⟨ρ,F,b,hb,?_,hlim⟩
  filter_upwards [hcuts] with r hr
  obtain ⟨⟨hρ,hF⟩,hρ₀,hφ,hm,hf⟩ := hr
  exact ⟨hρ,hF,hρ₀,hφ.smooth,hφ.inverse,fun x u v h₁ h₂ h₃ h₄ =>
    hφ.positive x u v ⟨h₁,h₂,h₃,h₄⟩,hm,fun τ => ⟨(hf τ).time.int,(hf τ).space.int⟩⟩
end FiniteCut

/-- The finite Penrose inequality with arbitrary shear and Λ = −3ν ≤ 0.
The first clause uses the actual metric on the finite sheet. The observed density
and momentum are computed on the uniformized terminal graph. Equality characterizes the
full constrained radial fields in a common rest frame. The AdS and Bondi clauses identify the limiting charges
from transported AdS graphs and a smooth luminosity expansion. The remaining clauses
give Theorem 8 for a fitted zero-impact cone with matter, almost-everywhere rigidity,
a vacuum break, a nonconstant delay and a positive-impact check of the fitting
equations and strict inequality for the displayed shear and current formulas. -/
theorem sheared_cone_penrose :
    FiniteCut.Penrose ∧ FiniteCut.AdS ∧ FiniteCut.Bondi ∧
    (∀ (a : ℝ) (ζ : ℂ) (T u : ℝ × ℝ → ℝ) (α α₁ α₂ β β₁ β₂ : ℝ × ℝ → ℝ → ℂ)
      (j e : ℝ × ℝ → ℝ → ℝ) (p₀ : ℝ × ℝ → ℝ) (w Jm : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      ShearedFit a ζ T u α α₁ α₂ β β₁ β₂ j e p₀ w Jm → (∀ ω, 0 ≤ p₀ ω) →
      (∀ ω, IntegrableOn (fun t => ((a / (t + a) ^ 3 : ℝ) : ℂ) * α ω t) (Ioi 0)) ∧
      shearAC α β ≤ shearEnergy u α β p₀ w e ∧
      (shearEnergy u α β p₀ w e = shearAC α β ↔ a = shearAC α β ∧ ζ = 0 ∧
        ∀ᵐ ω ∂skyProb, p₀ ω = 0 ∧ u ω = a ∧
          (∀ s, 0 ≤ s → α ω s = ((s + a : ℝ) : ℂ) ∧ β ω s = 0 ∧ j ω s = 0) ∧
          ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), w ω s = 0 ∧ e ω s = 0 ∧ Jm ω s = 0)) ∧
    (∃ (ζ : ℂ) (T u : ℝ × ℝ → ℝ) (α α₁ α₂ β β₁ β₂ : ℝ × ℝ → ℝ → ℂ) (j e : ℝ × ℝ → ℝ → ℝ)
      (Jm : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      ShearedFit 1 ζ T u α α₁ α₂ β β₁ β₂ j e (fun _ => 0) (fun _ _ => 0) Jm ∧
      (∀ ω, β₁ ω (T ω) ≠ 0) ∧ (∀ ω s, j ω s = 0 ∧ e ω s = 0 ∧ Jm ω s = 0) ∧
      shearAC α β ^ 2 = 3 / 4 ∧ shearEnergy u α β (fun _ => 0) (fun _ _ => 0) e = 1 ∧
      shearAC α β < shearEnergy u α β (fun _ => 0) (fun _ _ => 0) e) ∧
    (∃ (ζ : ℂ) (T u : ℝ × ℝ → ℝ) (α α₁ α₂ β β₁ β₂ : ℝ × ℝ → ℝ → ℂ) (j : ℝ × ℝ → ℝ → ℝ)
      (w : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      ShearedFit 1 ζ T u α α₁ α₂ β β₁ β₂ j (fun _ _ => 0) (fun _ => 0) w (fun _ _ => 0) ∧
      ζ = -1 / 16 ∧ (∃ ω ∈ skyRect, ∃ ω' ∈ skyRect, u ω ≠ u ω') ∧ (∀ ω, β ω 0 ≠ 0) ∧
      (∃ ω ∈ skyRect, ∃ s : ℝ, 0 ≤ s ∧ w ω s ≠ 0) ∧
      shearAC α β < shearEnergy u α β (fun _ => 0) w (fun _ _ => 0)) ∧
    ∃ (a : ℝ) (b : V3 → V3) (u : V3 → ℝ) (κ : ℝ × ℝ → ℝ) (Cv : ℝ × ℝ → V3) (ζ : ℂ),
      let y : ℝ × ℝ → ℝ := fun ω => b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2)
      let un : ℝ × ℝ → ℝ := fun ω => u (nS ω.1 ω.2)
      let flat : ℝ × ℝ → ℝ := fun ω => ∫ s in Ioi (0:ℝ), shCur b u κ Cv ω s ⬝ᵥ shCur b u κ Cv ω s
      0 < a ∧ ContDiff ℝ 2 b ∧ (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) ∧
      (∀ ω, y ω < (3 * Real.sqrt 3 / 2 * a) ^ 2) ∧ ContDiff ℝ 1 u ∧ (∀ ω, 0 < un ω) ∧
      (∀ ω, 0 ≤ κ ω * y ω ∧ κ ω * y ω ≤ un ω / 2) ∧ Continuous Cv ∧
      (∀ ω, Cv ω ⬝ᵥ nS ω.1 ω.2 = 0) ∧ (∀ ω, Cv ω = b (nS ω.1 ω.2)) ∧
      (∃ F : ℝ → V3 → V3, (∀ s, 0 ≤ s → ContinuousOn (F s) {x | x ⬝ᵥ x = 1}) ∧
        (∀ s x, x ⬝ᵥ x = 1 → F s x ⬝ᵥ x = 0) ∧ (∀ s ω, shCur b u κ Cv ω s = F s (nS ω.1 ω.2))) ∧
      ∫ ω, intercept a (Real.sqrt (y ω)) ∂skyProb = ∫ ω, un ω ∂skyProb ∧
      (∀ ω, (Lker a (Real.sqrt (y ω)) : ℂ) * (((divS b ω.1 ω.2 / 2 +
          (un ω - intercept a (Real.sqrt (y ω))) : ℝ) : ℂ) + ((curlS b ω.1 ω.2 / 2 : ℝ) : ℂ) * I) -
        ((κ ω * y ω * shAp a (y ω) / 2 : ℝ) : ℂ) = ζ) ∧
      (∀ ω, IntegrableOn (fun s => a / Function.invFunOn (travel a (Real.sqrt (y ω)))
        (Ioi (a / 2)) s ^ 3 * shM s ^ 2) (Ioi 0)) ∧
      (∃ x : V3, x ⬝ᵥ x = 1 ∧ b x ≠ 0) ∧ (∃ ω ∈ skyRect, κ ω * y ω ≠ 0) ∧ ζ ≠ 0 ∧
      (∃ ω ∈ skyRect, ∃ s : ℝ, 0 ≤ s ∧ shCur b u κ Cv ω s ≠ 0) ∧
      (∀ ω, IntegrableOn (fun s => shCur b u κ Cv ω s ⬝ᵥ shCur b u κ Cv ω s) (Ioi 0)) ∧
      Integrable (fun ω => un ω + flat ω) skyProb ∧
      Real.sqrt (∫ ω, shPhi (un ω) (κ ω * y ω) 0 * un ω ∂skyProb) <
        ∫ ω, (un ω + flat ω) ∂skyProb := by
  have hpi := Real.pi_pos
  have mN : ((0:ℝ), (0:ℝ)) ∈ skyRect := Set.mk_mem_prod ⟨le_rfl, hpi.le⟩ ⟨le_rfl, by positivity⟩
  have mS : (π, (0:ℝ)) ∈ skyRect := Set.mk_mem_prod ⟨hpi.le, le_rfl⟩ ⟨le_rfl, by positivity⟩
  have mE : (π / 2, (0:ℝ)) ∈ skyRect :=
    Set.mk_mem_prod ⟨by positivity, by linarith⟩ ⟨le_rfl, by positivity⟩
  refine ⟨FiniteCut.penrose, FiniteCut.ads, FiniteCut.bondi, fun a ζ T u α α₁ α₂ β β₁ β₂ j e p₀ w Jm hF hp0 => ?_, ?_, ?_, ?_⟩
  · obtain ⟨ha, hray, hmean, hu, hρ, hρp, hCm⟩ := hF
    let X : ℝ × ℝ → NullPenrose.GeneralCoframeReduction.ShearRay := fun ω =>
      { T := T ω, hT := (hray ω).1, u := u ω, hTu := (hray ω).2.1,
        α := α ω, α₁ := α₁ ω, α₂ := α₂ ω, β := β ω, β₁ := β₁ ω, β₂ := β₂ ω, j := j ω,
        hα := (hray ω).2.2.1,
        hα₁c := (hray ω).2.2.2.1,
        hα₂ := (hray ω).2.2.2.2.1,
        hβ := (hray ω).2.2.2.2.2.1,
        hβc := (hray ω).2.2.2.2.2.2.1,
        hβ₁c := (hray ω).2.2.2.2.2.2.2.1,
        hβ₂ := (hray ω).2.2.2.2.2.2.2.2.1,
        hαtail := (hray ω).2.2.2.2.2.2.2.2.2.1,
        hβtail := (hray ω).2.2.2.2.2.2.2.2.2.2.1,
        hβ₁tail := (hray ω).2.2.2.2.2.2.2.2.2.2.2.1,
        hdet := fun s hs => sub_pos.1 ((hray ω).2.2.2.2.2.2.2.2.2.2.2.2.1 s hs),
        hcof := (hray ω).2.2.2.2.2.2.2.2.2.2.2.2.2.1, htwist := (hray ω).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hjc := (hray ω).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hj0 := (hray ω).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hjtail := (hray ω).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
    let C : NullPenrose.GeneralCoframeReduction.ShearCone :=
      { a := a, ha := ha, ζ := ζ, ray := X, p0 := p₀, w := w, e := e, Jm := Jm,
        he := fun ω s => (hray ω).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s,
        hcone := fun ω s => (hray ω).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s,
        fit_mean := by
          rw [NullPenrose.Schwarzschild.intercept_zero, MeasureTheory.integral_const]
          simp only [probReal_univ, one_smul]
          exact hmean.symm,
        fit_plus := fun ω => (hray ω).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        int_radial := fun ω => (hray ω).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        int_u := hu, int_ri := hρ, int_p0 := hρp, int_Cm := hCm }
    have hA : C.aC = shearAC α β := by
      show Real.sqrt (∫ ω, C.ri ω ^ 2 ∂NullPenrose.SphereCalculus.skyProb) = _
      rw [integral_congr_ae (Eventually.of_forall fun ω => C.ri_sq ω)]
      rfl
    have hE : C.Estar2 = shearEnergy u α β p₀ w e := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      show (C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω = _
      rw [C.ri_sq ω]
      rfl
    refine ⟨fun ω => (X ω).integrableOn_kα ha, ?_, ?_⟩
    · rw [← hA, ← hE]
      exact C.energy_ge hp0
    · rw [← hA, ← hE]
      exact C.equality_iff hp0
  · open NullPenrose.GeneralCoframeReduction in
    have h0 : ∀ ω : ℝ × ℝ, shearDet (fun _ s => ((s + 1 : ℝ) : ℂ))
        (fun _ s => (((min s 1 - 1) / 2 : ℝ) : ℂ)) ω 0 = 3 / 4 := fun _ => wRay_ρ0
    refine ⟨wRay.Tα 1 - 1, fun _ => 1, fun _ => 1, fun _ s => ((s + 1 : ℝ) : ℂ), fun _ _ => 1,
      fun _ _ => 0, fun _ s => (((min s 1 - 1) / 2 : ℝ) : ℂ),
      fun _ s => if s ≤ 1 then ((1 / 2 : ℝ) : ℂ) else 0, fun _ _ => 0, fun _ _ => 0,
      fun _ _ => 0, fun _ _ => 0, ⟨one_pos, fun _ => ⟨wRay.hT, wRay.hTu, wRay.hα, wRay.hα₁c,
        wRay.hα₂, wRay.hβ, wRay.hβc, wRay.hβ₁c, wRay.hβ₂, wRay.hαtail, wRay.hβtail,
        wRay.hβ₁tail, fun s hs => sub_pos.2 (wRay.hdet s hs), wRay.hcof, wRay.htwist,
        wRay.hjc, wRay.hj0, wRay.hjtail, fun _ => le_rfl, fun _ => by simp, rfl,
        integrableOn_zero.congr_fun (fun s _ => by simp) measurableSet_Ioi⟩, ?_,
        integrable_const _, ?_, ?_, ?_⟩, fun _ => by simp, fun _ _ => ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    · simp
    · exact (integrable_const (3 / 4 : ℝ)).congr (Eventually.of_forall fun ω => (h0 ω).symm)
    · exact (integrable_const (0 : ℝ)).congr (Eventually.of_forall fun ω => by simp)
    · exact (integrable_const (0 : ℝ)).congr (Eventually.of_forall fun ω => by simp)
    · rw [shearAC, Real.sq_sqrt (integral_nonneg fun ω => (h0 ω).symm ▸ (by norm_num)),
        integral_congr_ae (Eventually.of_forall h0)]
      simp
    · rw [shearEnergy]
      simp
    · have e1 : shearEnergy (fun _ => 1) (fun _ s => ((s + 1 : ℝ) : ℂ))
          (fun _ s => (((min s 1 - 1) / 2 : ℝ) : ℂ)) (fun _ => 0) (fun _ _ => 0)
          (fun _ _ => 0) = 1 := by
        rw [shearEnergy]; simp
      rw [e1, shearAC, integral_congr_ae (Eventually.of_forall h0)]
      simp only [MeasureTheory.integral_const, probReal_univ, one_smul]
      rw [show (3 / 4 : ℝ) = (Real.sqrt 3 / 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; norm_num,
        Real.sqrt_sq (by positivity)]
      have := Real.sqrt_lt' (show (0:ℝ) < 2 by norm_num) |>.2 (show (3:ℝ) < 2 ^ 2 by norm_num)
      linarith
  · let C := NullPenrose.ShearedComplete.zCone
    have hA : C.aC = shearAC (fun ω => (C.ray ω).α) (fun ω => (C.ray ω).β) := by
      show Real.sqrt (∫ ω, C.ri ω ^ 2 ∂NullPenrose.SphereCalculus.skyProb) = _
      rw [integral_congr_ae (Eventually.of_forall fun ω => C.ri_sq ω)]
      rfl
    have hE : C.Estar2 = shearEnergy (fun ω => (C.ray ω).u) (fun ω => (C.ray ω).α)
        (fun ω => (C.ray ω).β) (fun _ => 0) C.w (fun _ _ => 0) := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      show (C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω = _
      rw [C.ri_sq ω]
      rfl
    refine ⟨C.ζ, _, _, _, _, _, _, _, _, _, C.w, shearedFit_of_cone C, ?_,
      ⟨(0, 0), mN, (π, 0), mS, ?_⟩, fun ω => ?_, ⟨(π / 2, 0), mE, 0, le_rfl, ?_⟩, ?_⟩
    · show ((-1 / 16 : ℝ) : ℂ) = -1 / 16
      push_cast; ring
    · show NullPenrose.ShearedComplete.ZeroImpact.zu (Real.cos 0) ≠
        NullPenrose.ShearedComplete.ZeroImpact.zu (Real.cos π)
      simp only [Real.cos_zero, Real.cos_pi, NullPenrose.ShearedComplete.ZeroImpact.zu]
      norm_num
    · show ((NullPenrose.ShearedComplete.ZeroImpact.zβ 0 : ℝ) : ℂ) ≠ 0
      rw [Complex.ofReal_ne_zero]
      norm_num [NullPenrose.ShearedComplete.ZeroImpact.zβ, NullPenrose.ShearedComplete.ZeroImpact.hm]
    · show NullPenrose.ShearedComplete.zw (π / 2, 0) 0 ≠ 0
      intro h
      have h2 : ‖NullPenrose.ShearedComplete.zw (π / 2, 0) 0‖ ^ 2 = 0 := by
        rw [h, norm_zero]; ring
      rw [NullPenrose.ShearedComplete.zw_norm_sq, Real.sin_pi_div_two] at h2
      norm_num at h2
    · rw [← hA, ← hE]
      exact lt_of_lt_of_le NullPenrose.ShearedComplete.zCone_aC_lt
        NullPenrose.ShearedComplete.zCone_Estar2_ge
  · let C := NullPenrose.ShearedComplete.ShearedWitness.witness
    have hcur : ∀ ω s, C.w s ω = shCur C.b C.u C.κ C.Cv ω s := fun ω s => by
      rw [C.w_eq, NullPenrose.ShearedComplete.ExplicitShearedSkyCone.Λ,
        ← shearΛ_eq C.htan (C.κ ω) ω.1 ω.2]
      rfl
    have hr0 : ∀ ω : ℝ × ℝ, (C.ray ω).X.r 0 ^ 2 = shPhi (C.u (nS ω.1 ω.2))
        (C.κ ω * (C.b (nS ω.1 ω.2) ⬝ᵥ C.b (nS ω.1 ω.2))) 0 * C.u (nS ω.1 ω.2) := fun ω => by
      rw [(C.isDiag ω).r_sq le_rfl, zero_add]
      rfl
    have hA : C.toSolved.toFitted.aC = Real.sqrt (∫ ω, shPhi (C.u (nS ω.1 ω.2))
        (C.κ ω * (C.b (nS ω.1 ω.2) ⬝ᵥ C.b (nS ω.1 ω.2))) 0 * C.u (nS ω.1 ω.2) ∂skyProb) := by
      show Real.sqrt (∫ ω, (C.ray ω).X.r 0 ^ 2 ∂NullPenrose.SphereCalculus.skyProb) = _
      simp_rw [hr0]
      rfl
    have hE : C.toSolved.toFitted.Estar2 = ∫ ω, (C.u (nS ω.1 ω.2) +
        ∫ s in Ioi (0:ℝ), shCur C.b C.u C.κ C.Cv ω s ⬝ᵥ shCur C.b C.u C.κ C.Cv ω s) ∂skyProb := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      show (C.ray ω).X.u + (C.ray ω).X.r 0 ^ 2 * 0 +
        ∫ s in Ioi (0:ℝ), (C.w s ω ⬝ᵥ C.w s ω + 0) = _
      simp only [mul_zero, add_zero, hcur]
      rfl
    have hplus : ∀ ω : ℝ × ℝ, (NullPenrose.Schwarzschild.Lker C.a
          (Real.sqrt (NullPenrose.SphereCalculus.sqS C.b ω.1 ω.2)) : ℂ) *
        (((NullPenrose.SphereCalculus.divS C.b ω.1 ω.2 / 2 +
          (C.u (NullPenrose.SphereCalculus.nVec ω.1 ω.2) - NullPenrose.Schwarzschild.intercept C.a
            (Real.sqrt (NullPenrose.SphereCalculus.sqS C.b ω.1 ω.2))) : ℝ) : ℂ) +
          ((NullPenrose.SphereCalculus.curlS C.b ω.1 ω.2 / 2 : ℝ) : ℂ) * I) -
        ((C.κ ω * NullPenrose.SphereCalculus.sqS C.b ω.1 ω.2 *
          shAp C.a (NullPenrose.SphereCalculus.sqS C.b ω.1 ω.2) / 2 : ℝ) : ℂ) = C.ζ := fun ω => by
      have h := (NullPenrose.ShearedComplete.Diag.ζr_sRay C.ha
        (NullPenrose.SphereCalculus.dot_self_nonneg' _) (C.hsub ω.1 ω.2) (C.hupos ω.1 ω.2)
        (mul_nonneg (C.hκ0 ω) (NullPenrose.SphereCalculus.dot_self_nonneg' _)) (C.hκu ω)
        (NullPenrose.AdaptedFrame.Hadapt C.b ω.1 ω.2)).symm.trans (C.fit_plus ω)
      rw [NullPenrose.AdaptedFrame.plus_Hadapt, NullPenrose.NonzeroImpactAndBalance.plus_Hframe,
        Ap_eq_shAp (NullPenrose.SphereCalculus.dot_self_nonneg' _)] at h
      rw [← h]
      simp only [NullPenrose.SphereCalculus.sqS]
      push_cast
      ring
    have hint : ∀ ω, IntegrableOn (fun s => shCur C.b C.u C.κ C.Cv ω s ⬝ᵥ
        shCur C.b C.u C.κ C.Cv ω s) (Ioi 0) := fun ω => by
      simp_rw [← hcur]
      exact (C.isDiag ω).integrableOn_wv2 (C.Cv ω) (NullPenrose.SkyTransport.gradS C.u ω.1 ω.2)
        (C.Λ ω)
    have hsky : Integrable (fun ω : ℝ × ℝ => C.u (nS ω.1 ω.2) +
        ∫ s in Ioi (0:ℝ), shCur C.b C.u C.κ C.Cv ω s ⬝ᵥ shCur C.b C.u C.κ C.Cv ω s) skyProb := by
      have i1 : Integrable (fun ω : ℝ × ℝ => C.u (nS ω.1 ω.2)) skyProb :=
        NullPenrose.SphereCalculus.integrable_skyProb C.cont_un.continuousOn
      have i2 := C.toSheared.int_Cflat
      refine i1.add (i2.congr (Eventually.of_forall fun ω => ?_))
      show ∫ s in Ioi (0:ℝ), (C.w s ω ⬝ᵥ C.w s ω + 0) = _
      simp only [add_zero, hcur]
    refine ⟨C.a, C.b, C.u, C.κ, C.Cv, C.ζ, C.ha, C.hb, C.htan, fun ω => C.hsub ω.1 ω.2, C.hu,
      fun ω => C.hupos ω.1 ω.2, fun ω => ⟨mul_nonneg (C.hκ0 ω)
        (NullPenrose.SphereCalculus.dot_self_nonneg' _), C.hκu ω⟩, C.hCv, fun ω => ?_,
      fun _ => rfl, ?_, C.fit_mean, hplus, fun ω => ?_,
      NullPenrose.ShearedComplete.ShearedWitness.witness_b_ne,
      ⟨(π / 2, 0), mE, fun hμ => ?_⟩, NullPenrose.ShearedComplete.ShearedWitness.witness_ζ_ne,
      ⟨(π / 2, 0), mE, 0, le_rfl, ?_⟩, hint, hsky, ?_⟩
    · exact NullPenrose.ShearedComplete.ShearedWitness.witness_Cv_tangent ω
    · simp_rw [← hcur]
      exact NullPenrose.ShearedComplete.ShearedWitness.witness_global.1
    · have h := (C.isDiag ω).integrableOn_kp
      rw [show (C.ray ω).R = NullPenrose.RayFamily.rayY C.a
        (NullPenrose.SphereCalculus.sqS C.b ω.1 ω.2) from rfl,
        rayY_eq (y := NullPenrose.SphereCalculus.sqS C.b ω.1 ω.2)
          (NullPenrose.SphereCalculus.dot_self_nonneg' _)] at h
      exact h
    · apply NullPenrose.ShearedComplete.ShearedWitness.witness_shear
      rw [(C.isDiag (π / 2, 0)).hβ, show C.κ (π / 2, 0) *
        NullPenrose.SphereCalculus.sqS C.b (π / 2) 0 = 0 from hμ]
      simp [NullPenrose.ShearedComplete.Diag.ph]
    · rw [← hcur]
      exact NullPenrose.ShearedComplete.ShearedWitness.witness_w_ne
    · rw [← hA, ← hE]
      exact C.aC_lt_Estar2 NullPenrose.ShearedComplete.ShearedWitness.witness_ζ_ne

/-! ## 7. Sharpness of `τ = 1/3` for every `ν ≥ 0` and monotonicity in `τ` (Section 6) -/

/-- Zonal sky mean in the height coordinate `x = cos θ`: `⟨φ⟩ = ½∫_{-1}^1 φ(x) dx`. -/
def zonalAvg (φ : ℝ → ℝ) : ℝ := 1 / 2 * ∫ x in (-1 : ℝ)..1, φ x

/-- The Section 6 family `ϕ = 1 + εx`, `ϱ = ϕ²`: `r = s + ϕ²`; `dx`-components of
`Z = 3ϱ² d log ϕ/r²` and of `d log r`, and `w = Z - d log r`. -/
def sixR (ε s x : ℝ) : ℝ := s + (1 + ε * x) ^ 2
def sixZ (ε s x : ℝ) : ℝ := 3 * ε * (1 + ε * x) ^ 3 / (s + (1 + ε * x) ^ 2) ^ 2
def sixDlogR (ε s x : ℝ) : ℝ := 2 * ε * (1 + ε * x) / (s + (1 + ε * x) ^ 2)
def sixW (ε s x : ℝ) : ℝ := sixZ ε s x - sixDlogR ε s x

/-- Closed forms of `div_γ Z = ∂_x((1 - x²)Z_x)` and `Δ_γ log r = ∂_x((1 - x²)∂_x log r)`
(certified by `HasDerivAt` in `tau_one_third_sharpness`), and `div_γ w`. -/
def sixDivZ (ε s x : ℝ) : ℝ :=
  3 * ε * (-2 * x * (1 + ε * x) ^ 3 / (s + (1 + ε * x) ^ 2) ^ 2 +
    3 * ε * (1 - x ^ 2) * (1 + ε * x) ^ 2 / (s + (1 + ε * x) ^ 2) ^ 2 -
    4 * ε * (1 - x ^ 2) * (1 + ε * x) ^ 4 / (s + (1 + ε * x) ^ 2) ^ 3)
def sixLap (ε s x : ℝ) : ℝ :=
  2 * ε * (-2 * x * (1 + ε * x) / (s + (1 + ε * x) ^ 2) +
    ε * (1 - x ^ 2) / (s + (1 + ε * x) ^ 2) -
    2 * ε * (1 - x ^ 2) * (1 + ε * x) ^ 2 / (s + (1 + ε * x) ^ 2) ^ 2)
def sixDivW (ε s x : ℝ) : ℝ := sixDivZ ε s x - sixLap ε s x

/-- `|Z|_γ² = (1 - x²)Z_x²`, `|w|_γ² = (1 - x²)w_x²`, the Gauss curvature
`K_q = (1 - Δ_γ log r)/r²` of `q = r²γ`, the conserved value `1 + 2ε² - 3ε²x²`, the transverse
expansion `p` and the flux `F_τ = K_q + θp/2 + div_q Z + τ|Z|_q²` (eq. (1), `θ = 2/r`). -/
def sixZsq (ε s x : ℝ) : ℝ := (1 - x ^ 2) * sixZ ε s x ^ 2
def sixWsq (ε s x : ℝ) : ℝ := (1 - x ^ 2) * sixW ε s x ^ 2
def sixK (ε s x : ℝ) : ℝ := (1 - sixLap ε s x) / sixR ε s x ^ 2
def sixP (ε x : ℝ) : ℝ := 1 + 2 * ε ^ 2 - 3 * ε ^ 2 * x ^ 2
def sixp (ε s x : ℝ) : ℝ :=
  (sixP ε x - sixR ε s x - sixR ε s x * sixDivW ε s x - sixR ε s x * sixZsq ε s x / 3) /
    sixR ε s x ^ 2
def sixF (τ ε s x : ℝ) : ℝ :=
  sixK ε s x + (2 / sixR ε s x) * sixp ε s x / 2 + sixDivZ ε s x / sixR ε s x ^ 2 +
    τ * sixZsq ε s x / sixR ε s x ^ 2

/-- The rescaled cosmological family (`sec:finish`) at scale `δ > 0` with `Λ = -3ν`:
`r_δ = s + δ(1 + εx)² = δ r(s/δ)`, the one-forms and angular quantities of the family above
evaluated at `s/δ`, the curvature `K_q = (1 - Δ_γ log r_δ)/r_δ²`, the transverse expansion
`p_δ = p(s/δ)/δ - ν(r_δ³ - r_δ(0)³)/r_δ²` (integrated from `p₀ = 0`) and the doubled terminal
density `R̃³(F_τ + ν)`. -/
def cosR (δ ε s x : ℝ) : ℝ := s + δ * (1 + ε * x) ^ 2
def cosK (δ ε s x : ℝ) : ℝ := (1 - sixLap ε (s / δ) x) / cosR δ ε s x ^ 2
def cosp (ν δ ε s x : ℝ) : ℝ :=
  sixp ε (s / δ) x / δ - ν * (cosR δ ε s x ^ 3 - cosR δ ε 0 x ^ 3) / cosR δ ε s x ^ 2
def cosDens (τ ν δ ε T x : ℝ) : ℝ :=
  cosR δ ε T x ^ 3 * (cosK δ ε T x + (2 / cosR δ ε T x) * cosp ν δ ε T x / 2 +
    sixDivZ ε (T / δ) x / cosR δ ε T x ^ 2 + τ * sixZsq ε (T / δ) x / cosR δ ε T x ^ 2 + ν)

/-- Sharpness of the coefficient 1/3 in Theorem 1. The deformed cuts give
counterexamples for every smaller coefficient, including at Λ < 0. Increasing
the coefficient adds a future causal vector to the observed four-momentum. -/
theorem tau_one_third_sharpness :
    FiniteCut.Sharp ∧
    (∀ ε s x : ℝ, |ε| < 1 → |x| ≤ 1 → 0 ≤ s →
      HasDerivAt (fun s => sixR ε s x) 1 s ∧
      HasDerivAt (fun x => (1 - x ^ 2) * sixZ ε s x) (sixDivZ ε s x) x ∧
      HasDerivAt (fun x => Real.log (sixR ε s x)) (sixDlogR ε s x) x ∧
      HasDerivAt (fun x => (1 - x ^ 2) * sixDlogR ε s x) (sixLap ε s x) x ∧
      HasDerivAt (fun x => (1 - x ^ 2) * sixW ε s x) (sixDivW ε s x) x ∧
      HasDerivAt (fun x => 1 / sixR ε s x) (-(2 * ε * (1 + ε * x)) / sixR ε s x ^ 2) x ∧
      HasDerivAt (fun s => sixW ε s x)
        (-(2 / sixR ε s x) * sixW ε s x + -(2 * ε * (1 + ε * x)) / sixR ε s x ^ 2) s ∧
      HasDerivAt (fun s => sixR ε s x ^ 2 * sixp ε s x)
        (sixR ε s x ^ 2 * (-sixK ε s x + sixDivW ε s x / sixR ε s x ^ 2 +
          sixWsq ε s x / sixR ε s x ^ 2)) s ∧
      sixR ε s x ^ 3 * sixF (1 / 3) ε s x = sixP ε x) ∧
    (∀ ε x : ℝ, |ε| < 1 → |x| ≤ 1 → sixp ε 0 x = 0) ∧
    (∀ τ ε T : ℝ, 0 < T →
      IntervalIntegrable (fun x => sixR ε T x ^ 3 * sixF τ ε T x) volume (-1) 1) ∧
    (∀ ε T : ℝ, 0 < T → ε ≠ 0 → Real.sqrt (zonalAvg fun x => sixR ε 0 x ^ 2) <
      zonalAvg fun x => sixR ε T x ^ 3 * sixF (1 / 3) ε T x) ∧
    (∀ τ T : ℝ, τ < 1 / 3 → 0 < T → ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      (zonalAvg fun x => sixR ε T x ^ 3 * sixF τ ε T x) <
        Real.sqrt (zonalAvg fun x => sixR ε 0 x ^ 2)) ∧
    (∀ ν δ ε s x : ℝ, 0 < δ → |ε| < 1 → |x| ≤ 1 → 0 ≤ s →
      HasDerivAt (fun x => 1 / cosR δ ε s x) (-(2 * δ * ε * (1 + ε * x)) / cosR δ ε s x ^ 2) x ∧
      HasDerivAt (fun s => sixW ε (s / δ) x) (-(2 / cosR δ ε s x) * sixW ε (s / δ) x +
        -(2 * δ * ε * (1 + ε * x)) / cosR δ ε s x ^ 2) s ∧
      HasDerivAt (fun s => cosR δ ε s x ^ 2 * cosp ν δ ε s x)
        (cosR δ ε s x ^ 2 * (-cosK δ ε s x + sixDivW ε (s / δ) x / cosR δ ε s x ^ 2 +
          sixWsq ε (s / δ) x / cosR δ ε s x ^ 2 - 3 * ν)) s ∧
      cosp ν δ ε 0 x = 0 ∧
      cosDens (1 / 3) ν δ ε s x = δ * sixP ε x + ν * δ ^ 3 * (1 + ε * x) ^ 6) ∧
    (∀ τ ν δ ε T : ℝ, 0 < δ → 0 < T → IntervalIntegrable (cosDens τ ν δ ε T) volume (-1) 1) ∧
    (∀ ν : ℝ, 0 ≤ ν →
      let aC : ℝ → ℝ → ℝ := fun δ ε => Real.sqrt (zonalAvg fun x => cosR δ ε 0 x ^ 2)
      (∀ τ : ℝ, τ < 1 / 3 → ∃ δ T ε : ℝ, 0 < δ ∧ 0 < T ∧ 0 < |ε| ∧ |ε| < 1 ∧
        zonalAvg (cosDens τ ν δ ε T) < aC δ ε + ν * aC δ ε ^ 3) ∧
      ∀ δ T ε : ℝ, 0 < δ → 0 < T → 0 < |ε| → |ε| < 1 →
        aC δ ε + ν * aC δ ε ^ 3 < zonalAvg (cosDens (1 / 3) ν δ ε T)) ∧
    ∀ (R F₀ Zsq : ℝ × ℝ → ℝ) (ν τ₁ τ₂ : ℝ),
      let E : ℝ → ℝ := fun τ => 1 / 2 * ∫ ω, R ω ^ 3 * (F₀ ω + τ * Zsq ω + ν) ∂skyProb
      let D : ℝ → V3 := fun τ i =>
        1 / 2 * ∫ ω, nS ω.1 ω.2 i * (R ω ^ 3 * (F₀ ω + τ * Zsq ω + ν)) ∂skyProb
      let N : ℝ → ℝ := fun τ => Real.sqrt (D τ ⬝ᵥ D τ)
      τ₁ ≤ τ₂ → (∀ ω, 0 ≤ R ω ^ 3 * Zsq ω) → Integrable (fun ω => R ω ^ 3 * Zsq ω) skyProb →
      Integrable (fun ω => R ω ^ 3 * (F₀ ω + ν)) skyProb →
      (∀ i, Integrable (fun ω => nS ω.1 ω.2 i * (R ω ^ 3 * Zsq ω)) skyProb) →
      (∀ i, Integrable (fun ω => nS ω.1 ω.2 i * (R ω ^ 3 * (F₀ ω + ν))) skyProb) →
      E τ₁ ≤ E τ₂ ∧ E τ₁ - N τ₁ ≤ E τ₂ - N τ₂ ∧ (N τ₁ ≤ E τ₁ → N τ₂ ≤ E τ₂ ∧
        Real.sqrt (E τ₁ ^ 2 - N τ₁ ^ 2) ≤ Real.sqrt (E τ₂ ^ 2 - N τ₂ ^ 2)) := by
  refine ⟨FiniteCut.sharp, ?_⟩
  have R := NullPenrose.SharpnessAndBochner.tau_one_third_realization
  have hϕpos : ∀ ε x : ℝ, |ε| < 1 → |x| ≤ 1 → 0 < 1 + ε * x := fun ε x hε hx => by
    have h1 : |ε * x| < 1 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg ε) hx) hε
    linarith [neg_abs_le (ε * x)]
  refine ⟨fun ε s x hε hx hs => ?_, fun ε x hε hx =>
      NullPenrose.SharpnessAndBochner.six_p0 (hϕpos ε x hε hx).ne', fun τ ε T hT => ?_,
    fun ε T hT hε => ?_, fun τ T hτ hT => ?_, fun ν δ ε s x hδ hε hx hs => ?_,
    fun τ ν δ ε T hδ hT => ?_, fun ν hν => NullPenrose.ShearedComplete.tau_one_third_sharp_pos_nu ν hν,
    ?_⟩
  · have h : sixR ε s x ≠ 0 := by
      have := hϕpos ε x hε hx
      unfold sixR; positivity
    exact ⟨(NullPenrose.SharpnessAndBochner.six_focusing ε x s).1,
      NullPenrose.SharpnessAndBochner.hasDerivAt_divZ6 h,
      NullPenrose.SharpnessAndBochner.hasDerivAt_log_r6_x h,
      NullPenrose.SharpnessAndBochner.hasDerivAt_lap6 h,
      NullPenrose.SharpnessAndBochner.hasDerivAt_divw6 h,
      (NullPenrose.SharpnessAndBochner.six_momentum h).1,
      (NullPenrose.SharpnessAndBochner.six_momentum h).2,
      by
        have e1 : sixR = NullPenrose.SharpnessAndBochner.r6 := rfl
        have e2 : sixp = NullPenrose.SharpnessAndBochner.p6 := rfl
        have e3 : sixK = NullPenrose.SharpnessAndBochner.K6 := rfl
        have e4 : sixDivW = NullPenrose.SharpnessAndBochner.divw6 := rfl
        have e5 : sixWsq = NullPenrose.SharpnessAndBochner.wsq6 := rfl
        rw [e1, e2, e3, e4, e5]
        simpa only [add_zero, mul_zero, sub_zero] using
          NullPenrose.SharpnessAndBochner.six_cross h,
      NullPenrose.SharpnessAndBochner.six_F_third h⟩
  · have hc : Continuous fun x : ℝ => NullPenrose.SharpnessAndBochner.P6 ε x + (τ - 1 / 3) *
        (9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) / (T + (1 + ε * x) ^ 2) ^ 3) := by
      have hden : ∀ x : ℝ, (T + (1 + ε * x) ^ 2) ^ 3 ≠ 0 := fun x => by positivity
      unfold NullPenrose.SharpnessAndBochner.P6
      exact (by fun_prop : Continuous fun x : ℝ => 1 + 2 * ε ^ 2 - 3 * ε ^ 2 * x ^ 2).add
        (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) hden))
    refine (hc.intervalIntegrable (-1) 1).congr ?_
    intro x _
    exact (NullPenrose.SharpnessAndBochner.dens6_eq hT ε x).symm
  · have h1 := R.2.2.2.1 ε T hT hε
    rw [R.2.1 ε] at h1
    exact h1
  · obtain ⟨ε₀, hε₀, h⟩ := R.2.2.2.2 τ T hτ hT
    exact ⟨ε₀, hε₀, fun ε h1 h2 => by
      have := h ε h1 h2
      rw [R.2.1 ε] at this
      exact this⟩
  · have hϕ := hϕpos ε x hε hx
    have h7 : NullPenrose.ShearedComplete.r7 δ ε s x ≠ 0 := by
      unfold NullPenrose.ShearedComplete.r7; positivity
    have hm := NullPenrose.ShearedComplete.seven_momentum hδ h7
    refine ⟨hm.1, hm.2, (NullPenrose.ShearedComplete.seven_cross ν hδ h7).congr_deriv
      (by simp only [add_zero]; rfl), NullPenrose.ShearedComplete.seven_p0 ν δ hϕ.ne', ?_⟩
    have h6 := NullPenrose.ShearedComplete.r6_ne_of hδ h7
    show NullPenrose.ShearedComplete.dens7 (1 / 3) ν δ ε s x = _
    rw [NullPenrose.ShearedComplete.dens7_eq (1 / 3) ν hδ h7]
    unfold NullPenrose.SharpnessAndBochner.dens6
    rw [NullPenrose.SharpnessAndBochner.six_F_third h6]
    simp only [NullPenrose.SharpnessAndBochner.P6, sixP]
    ring
  · have hpt : ∀ x, δ * NullPenrose.SharpnessAndBochner.dens6 τ ε (T / δ) x +
        ν * δ ^ 3 * (1 + ε * x) ^ 6 = cosDens τ ν δ ε T x := fun x => by
      have h : NullPenrose.ShearedComplete.r7 δ ε T x ≠ 0 := by
        unfold NullPenrose.ShearedComplete.r7; positivity
      show _ = NullPenrose.ShearedComplete.dens7 τ ν δ ε T x
      rw [NullPenrose.ShearedComplete.dens7_eq τ ν hδ h]
      ring
    have i1 := (NullPenrose.ShearedComplete.intervalIntegrable_dens6 τ (div_pos hT hδ) ε).const_mul δ
    have i2 := (Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun x : ℝ => (1 + ε * x) ^ 6) (-1) 1).const_mul (ν * δ ^ 3)
    exact (i1.add i2).congr fun x _ => hpt x
  · intro R F₀ Zsq ν τ₁ τ₂ E D N hτ hw0 hw hF hnw hnF
    have hn : ∀ ω : ℝ × ℝ, nS ω.1 ω.2 ⬝ᵥ nS ω.1 ω.2 = 1 := fun ω =>
      NullPenrose.SphereCalculus.nVec_dot_self ω.1 ω.2
    exact ⟨NullPenrose.ShearedComplete.energy_mono skyProb (fun ω => nS ω.1 ω.2) R F₀ Zsq ν
        hw hnw hF hnF hn hw0 hτ,
      NullPenrose.ShearedComplete.energy_minus_dipole_mono skyProb (fun ω => nS ω.1 ω.2) R F₀ Zsq ν
        hw hnw hF hnF hn hw0 hτ,
      NullPenrose.ShearedComplete.mass_mono skyProb (fun ω => nS ω.1 ω.2) R F₀ Zsq ν
        hw hnw hF hnF hn hw0 hτ⟩

/-! ## 8. Charge: the Reissner–Nordström threshold and the finite-harmonic resolution (Sec. 9) -/

/-- The extremal radius `a_e(ν, Q)` (the root of `x² + 3νx⁴ = Q²`) and
`φ(b) = b + νb³ + Q²/b`, twice the mass of a radial Reissner–Nordström–AdS sheet of horizon
radius `b`; the threshold is `m_{ν,Q}(a∘) = φ(max(a∘, a_e))/2`. -/
def extremalRadius (ν Q : ℝ) : ℝ := Real.sqrt (2 * Q ^ 2 / (1 + Real.sqrt (1 + 12 * ν * Q ^ 2)))
def rnPhi (ν Q b : ℝ) : ℝ := b + ν * b ^ 3 + Q ^ 2 / b
def chargedMass (ν Q aC : ℝ) : ℝ := rnPhi ν Q (max aC (extremalRadius ν Q)) / 2

namespace FiniteCut
/-- A single Gaussian null sheet, with an arbitrary increasing time T(r,x)
on the exterior luminosity sections. Both bounds use the same initial cut.
The second uses closed Maxwell two-forms related by the metric Hodge star. -/
def IntegralSheet (h : Fin 3 → Fin 3 → B → ℝ) (w J : Fin 3 → B → ℝ)
    (p j e : B → ℝ) (a : ℝ) (limit : ℝ × E3 → Prop) : Prop :=
  ∀ (M : Tensor) (q : Field) (T b : ℝ → V3 → ℝ) (N : ℝ → V3 → Event),
  let S := {x : V3 | x ⬝ᵥ x = 1}
  let n (x : Sph) := WithLp.ofLp (x : E3)
  let proj (x u : V3) := u - (x ⬝ᵥ u) • x
  let pair (y : Event) (u v : V3) := u ⬝ᵥ y.2.2 = 0 ∧ v ⬝ᵥ y.2.2 = 0 ∧
    M y (hor u) (hor u) = 1 ∧ M y (hor u) (hor v) = 0 ∧ M y (hor v) (hor v) = 1
  let future (y c : Event) := c.2.2 ⬝ᵥ y.2.2 = 0 ∧ 0 ≤ c.1 ∧ 0 ≤ c.2.1 ∧ M y c c ≤ 0
  let cut (r : ℝ) (x : V3) : Event := (T r x,0,x)
  let V (r : ℝ) (x u : V3) : Event := (fderiv ℝ (T r) x u,0,u)
  let χ (r : ℝ) (x u : V3) := M (cut r x) (fderiv ℝ (N r) x u) (V r x u) +
    Γ M (cut r x) (V r x u) (N r x) (V r x u)
  ContDiff ℝ 6 M → (∀ y u v, M y u v = M y v u) → (∀ y, y.2.2 ∈ S → ∀ u, M y (hor y.2.2) u = 0) →
  (∀ x u v, q (0,x) u ⬝ᵥ v = M (0,0,x) (hor v) (hor u)) →
  (∀ s ≥ 0, ∀ x ∈ S, let y := (s,0,x)
    (∀ c, M y ℓ c = -c.2.1 ∧ M y ℓ' c = -c.1) ∧
    (∀ u, u ⬝ᵥ x = 0 → u ≠ 0 → 0 < M y (hor u) (hor u)) ∧
    (s = 0 → ∃ u v, pair y u v ∧ 0 ≤ Γ M y (hor u) ℓ' (hor u) + Γ M y (hor v) ℓ' (hor v))) →
  ContDiff ℝ 3 (fun z : B => T z.1 z.2) → ContDiff ℝ 2 (fun z : B => N z.1 z.2) →
  (∀ r > a, ContDiff ℝ 6 (T r) ∧ ContDiff ℝ 1 (b r) ∧ ∀ x ∈ S,
    let y := cut r x; let l := b r x • ℓ; let m := N r x
    0 < T r x ∧ 0 < b r x ∧ HasDerivAt (fun t => T t x) (b r x) r ∧ m.2.2 ⬝ᵥ x = 0 ∧
    M y m m = 0 ∧ M y m l = -1 ∧ ∀ u, u ⬝ᵥ x = 0 → M y m (V r x u) = 0) →
  (∀ r > a, ∀ t : Sph, let x := n t; let y := cut r x
    (∑ i, ∑ k, (h i i (r,x) * h k k (r,x) - h i k (r,x) * h i k (r,x))) = 2 ∧
    (∀ u v, M y (hor (proj x u)) (hor (proj x v)) =
      r^2 * (∑ i, (∑ k, h k i (r,x) * u k) * v i)) ∧
    (∀ u v, pair y u v → χ r x u + χ r x v = p (r,x)) ∧
    (∀ u, (fun i => w i (r,x)) ⬝ᵥ u =
      -(M y (fderiv ℝ (b r) x (proj x u) • ℓ) (N r x) +
        Γ M y (V r x (proj x u)) (b r x • ℓ) (N r x))) ∧
    (∃ u v, pair y u v ∧ let G (c : Event) := b r x * stress M 0 y (hor u) (hor v) c
      G (b r x • ℓ) = 2 * j (r,x) ∧ G (N r x) = e (r,x) ∧
        ∀ d, G (V r x (proj x d)) = (fun i => J i (r,x)) ⬝ᵥ d)) →
  let A (x : Sph) := area q (0,n x)
  let R := √(∫ x, A x ∂sphProb)
  ((∀ s ≥ 0, ∀ x ∈ S, let y := (s,0,x)
    ∃ u v, pair y u v ∧ ∀ c, future y c → 0 ≤ stress M 0 y (hor u) (hor v) c) →
    ∃ P, limit P ∧ Integrable A sphProb ∧ 0 < R ∧
      ‖P.2‖ < P.1 ∧ √(‖P.2‖^2 + (R/2)^2) ≤ P.1) ∧
  ∀ W U : Tensor, ContDiff ℝ 2 W → ContDiff ℝ 2 U →
  (∀ y c d, W y c d = -W y d c) → (∀ y c d, U y c d = -U y d c) →
  let closed (F : Tensor) (y : Event) := ∀ c d f : Event, c.2.2 ⬝ᵥ y.2.2 = 0 →
    d.2.2 ⬝ᵥ y.2.2 = 0 → f.2.2 ⬝ᵥ y.2.2 = 0 →
    fderiv ℝ F y c d f + fderiv ℝ F y d f c + fderiv ℝ F y f c d = 0
  (∀ s ≥ 0, ∀ x ∈ S, let y := (s,0,x)
    closed W y ∧ closed U y ∧ ∃ u v, pair y u v ∧
    let i := hor u; let j := hor v
    let tr₂ (f : Event → Event → ℝ) := f i i + f j j - f ℓ ℓ' - f ℓ' ℓ
    let dot (f g : Event → ℝ) := f i*g i + f j*g j - f ℓ*g ℓ' - f ℓ'*g ℓ
    let row (c : Event) := ![-M y c ℓ',-M y c ℓ,M y c i,M y c j]
    let vol c d f g := (Matrix.of ![row c,row d,row f,row g]).det
    let Z (c d : Event) := dot (W y c) (W y d)
    (∀ c d : Event, c.2.2 ⬝ᵥ x = 0 → d.2.2 ⬝ᵥ x = 0 →
      U y c d = tr₂ (fun f g => dot (vol c d f) (W y g)) / 2) ∧
    ∀ c, future y c → 0 ≤ stress M 0 y i j c - 2 * (Z ℓ c - (M y ℓ c / 4) * tr₂ Z)) →
  let E (t : Sph) := A t * W (0,0,n t) ℓ ℓ'
  let B' (t : Sph) := let x := n t; let f i j := W (0,0,x) (hor (Pi.single i 1)) (hor (Pi.single j 1))
    ![f 1 2,f 2 0,f 0 1] ⬝ᵥ x
  let Q := √((∫ x, E x ∂sphProb)^2 + (∫ x, B' x ∂sphProb)^2)
  ∃ P, limit P ∧ Integrable A sphProb ∧ 0 < R ∧ ‖P.2‖ < P.1 ∧
    Integrable E sphProb ∧ Integrable B' sphProb ∧ √(‖P.2‖^2 + chargedMass 0 Q R ^ 2) ≤ P.1

open scoped ContDiff in
/-- Translation moments and the uncharged and Maxwell bounds with finite
integral energy. The rotation fields give the W¹,p norm on the round sky. -/
def IntegralBondi : Prop :=
  ∀ (h : Fin 3 → Fin 3 → B → ℝ) (w J : Fin 3 → B → ℝ) (p j e : B → ℝ) (a t : ℝ),
    0 < a → 2 < t → (∀ i k, ContDiff ℝ ∞ (h i k)) → (∀ i, ContDiff ℝ ∞ (w i)) →
    (∀ i, ContDiff ℝ ∞ (J i)) → ContDiff ℝ ∞ p → ContDiff ℝ ∞ j → ContDiff ℝ ∞ e →
    let I := Fin 3
    let T := I → I → V3 → ℝ
    let n (x : Sph) := WithLp.ofLp (x : E3)
    let E (y : V3) (i : I) := (Pi.single i 1 : V3) - (y ⬝ᵥ (Pi.single i 1 : V3)) • y
    let D (i : I) (f : V3 → ℝ) y := fderiv ℝ f y (E y i)
    let g (i k : I) (y : V3) := (if i = k then 1 else 0) - y i * y k
    let H (r : ℝ) (i k : I) (y : V3) := h i k (r,y) - g i k y
    let z (b : B) := b.1^2 * p b + b.1
    let A (r : ℝ) (i k : I) y := (if i = k then 1 else 0) +
      ((∑ l, H r l l y) * g i k y - H r i k y)
    let B₁ (L : T) (l i k : I) y := D l (L i k) y + y i * L l k y + y k * L i l y
    let Γ (r : ℝ) (l i k : I) y := ∑ b, A r l b y *
      ((B₁ (H r) i k b y + B₁ (H r) k i b y - B₁ (H r) b i k y) / 2)
    let B₂ (r : ℝ) (l b i k : I) y := D l (Γ r b i k) y + y b * Γ r l i k y +
      y i * Γ r b l k y + y k * Γ r b i l y
    let K (r : ℝ) (y : V3) := (∑ i, ∑ k, A r i k y * (g i k y + ∑ l,
      (B₂ r l l i k y - B₂ r k l i l y + ∑ b,
        (Γ r l l b y * Γ r b i k y - Γ r l k b y * Γ r b i l y)))) / 2
    let S (r : ℝ) (i k : I) (y : V3) := ∑ l, A r l i y * dr (h k l) (r,y)
    let κ (r : ℝ) (y : V3) := r/2 * ((∑ i, ∑ k, (S r i k y/2) * (S r k i y/2)) + 2*j (r,y))
    let L (r : ℝ) (k : I) (y : V3) := ∑ i, (B₁ (S r) i i k y + ∑ b,
      (Γ r i i b y * S r b k y - Γ r b i k y * S r i b y)) / 2
    let up (f : I → B → ℝ) (r : ℝ) (i : I) (y : V3) := ∑ k, A r i k y * f k (r,y)
    let sq (f : I → B → ℝ) (r : ℝ) (y : V3) := ∑ i, f i (r,y) * up f r i y
    let divW (r : ℝ) (y : V3) := ∑ i, (D i (up w r i) y + y i * up w r i y +
      ∑ k, Γ r i i k y * up w r k y)
    let axis (i : I) (y : V3) := ![![0,-y 2,y 1],![y 2,0,-y 0],![-y 1,y 0,0]] i
    let lp (f : V3 → ℝ) := (∫ x : Sph, |f (n x)| ^ t ∂sphProb) ^ (1/t)
    let W (f : B → ℝ) (r : ℝ) := lp (fun y => f (r,y)) +
      ‖fun i => lp (fun y => fderiv ℝ f (r,y) (0,axis i y))‖
    (∀ i k (φ : E3 → ℝ), ContDiff ℝ ∞ φ →
      Tendsto (fun r => ∫ x : Sph, H r i k (n x) * φ (x:E3) ∂sphProb) atTop (𝓝 0)) →
    IntegrableOn (fun r => r^2 * ((∑ i, ∑ k, W (dr (h i k)) r)^2 + W j r +
      ∫ x : Sph, ‖e (r,n x)‖ ∂sphProb)) (Ioi a) →
    let M (ρ : Sph → ℝ) (F : Sph → E3) (f : Sph → ℝ) :=
      ((∫ x, ρ x * f x ∂sphProb)/2, (2:ℝ)⁻¹ • ∫ x, (ρ x * f x) • F x ∂sphProb)
    let N := M (fun _ => 1) (fun x => (x : E3))
    let P (r : ℝ) := N (fun x => z (r,n x))
    let limit (Q : ℝ × E3) :=
      (∀ r, Integrable (fun x => z (r,n x)) sphProb ∧ Integrable (fun x => z (r,n x) • (x:E3)) sphProb) ∧
      IntegrableOn (deriv P) (Ioi a) ∧ Tendsto P atTop (𝓝 Q) ∧
      (∀ (q V : B → ℝ) (U : I → B → ℝ), ContDiff ℝ ∞ q → ContDiff ℝ ∞ V → (∀ i, ContDiff ℝ ∞ (U i)) →
        (∀ r > a, ∀ x : Sph, let y := n x; let b := (r,y)
          ∑ i, y i * U i b = 0 ∧ dr q b = κ r y * q b ∧
          (∀ i, r^2 * (∑ k, h k i b * dr (U k) b) = 2*q b*w i b - D i (fun t => q (r,t)) y) ∧
          q b * p b = (∑ i, D i (fun t => U i (r,t)) y) - V b/r^2) →
        Tendsto (fun r => ∫ x, ‖q (r,n x)-1‖ ∂sphProb) atTop (𝓝 0) →
        Tendsto (fun r => ∫ x, ‖(WithLp.toLp 2 (fun i => U i (r,n x)) : E3)‖ ∂sphProb) atTop (𝓝 0) →
        (∀ r, Integrable (fun x => r - V (r,n x)) sphProb ∧ Integrable (fun x => (r - V (r,n x)) • (x:E3)) sphProb) ∧
        Tendsto (fun r => N (fun x => r - V (r,n x))) atTop (𝓝 Q) ∧ ∀ m : Sph → ℝ, Integrable m sphProb →
          Tendsto (fun r => ∫ x, ‖(r - V (r,n x))/2 - m x‖ ∂sphProb) atTop (𝓝 0) →
          Q = (∫ x, m x ∂sphProb, ∫ x, m x • (x:E3) ∂sphProb)) ∧
      ∃ (ρ : ℝ → Sph → ℝ) (F : ℝ → V3 → V3) (b : ℝ → ℝ),
        let Z (τ r : ℝ) (x : Sph) := let y := n x
          z (r,y) + r * (K r y - 1 + divW r y + τ * sq w r y)
        let Y (r : ℝ) (x : Sph) := (WithLp.toLp 2 (F r (n x)) : E3)
        Tendsto (fun r => √r * b r) atTop (𝓝 0) ∧ (∀ᶠ r in atTop, (∀ x, |ρ r x - 1| ≤ b r) ∧
          (∀ i x, |F r (n x) i - n x i| ≤ b r ∧ ∀ k, |D k (fun y => F r y i - y i) (n x)| ≤ b r) ∧
          (∀ x, 0 < ρ r x) ∧ (∀ x, ContDiffAt ℝ 1 (F r) (n x)) ∧ (∃ φ : Sph ≃ₜ Sph, ∃ G : V3 → V3, ContDiff ℝ 1 G ∧
            (∀ x, n (φ x) = F r (n x)) ∧ ∀ x, n (φ.symm x) = G (n x)) ∧
          (∀ x u v, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 → u ⨯₃ v = n x →
            0 < fderiv ℝ (F r) (n x) u ⬝ᵥ (fderiv ℝ (F r) (n x) v ⨯₃ F r (n x))) ∧
          (∀ x u v, n x ⬝ᵥ u = 0 → n x ⬝ᵥ v = 0 → (∑ i, (∑ k, h k i (r,n x) * u k) * v i) = ρ r x ^ 2 *
              (fderiv ℝ (F r) (n x) u ⬝ᵥ fderiv ℝ (F r) (n x) v)) ∧
          ∀ τ, Integrable (fun x => ρ r x * Z τ r x) sphProb ∧ Integrable (fun x => (ρ r x * Z τ r x) • Y r x) sphProb) ∧
        ∀ τ, Tendsto (fun r => M (ρ r) (Y r) (Z τ r)) atTop (𝓝 Q)

    ((∀ r > a, ∀ x : Sph, let y := n x; let b := (r,y)
      (∀ i k, h i k b = h k i b) ∧ (∀ k, ∑ i, y i * h i k b = 0) ∧ (∑ i, ∑ k, (h i i b * h k k b - h i k b * h i k b)) = 2 ∧
      ∑ i, y i * w i b = 0 ∧ ∑ i, y i * J i b = 0 ∧ 0 ≤ j b ∧ 0 ≤ e b ∧ sq J r y ≤ 4*r^2*(j b * e b)) →
    (∀ r > a, ∀ x : Sph, ∀ i, let y := n x
      2*r*w i (r,y) + r^2*dr (w i) (r,y) = r^2*(-L r i y + D i (κ r) y + J i (r,y))) →
    (∀ r > a, ∀ x : Sph, let y := n x
      dr z (r,y) + κ r y * z (r,y) = 1 - K r y + divW r y + sq w r y + r * κ r y + r^2 * e (r,y)) →
      ∃ Q, limit Q) ∧ IntegralSheet h w J p j e a limit

section IntegralProof

open NullPenrose.ShearedFit.Horizon.Gaussian in
private theorem stress_eq (g : Raw) (y i j a : Event) :
    stress g.g 0 y i j a = g.einstein 0 y i j ℓ a := by rfl

open NullPenrose.Uniformization.Bondi.Luminosity
open NullPenrose.ShearedFit.Horizon.Gaussian in
set_option maxHeartbeats 1600000 in
private theorem integralSheet_of_curvature {X : Fields} {a : ℝ} {t : Ex}
    {limit : ℝ × E3 → Prop} (ha : 0 < a) (E₀ : Fields.Cylinder.Foliation.Exterior X t a)
    (hl : X.Solves t a → ∃ P, Tendsto X.normalized atTop (𝓝 P) ∧ limit P) :
    IntegralSheet (fun i k => (X.g i k).val) (fun i => (X.w i).val)
      (fun i => (X.J i).val) X.pressure.val X.j.val X.e.val a limit := by
  unfold IntegralSheet
  rw [sphProb_eq]
  intro M q T b N S n proj pair future cut V χ hs hm hn hq hg hT hN ht hf A R
  let g : Raw := ⟨M,hs.of_le (by norm_num),hm,hn⟩
  have split (s : ℝ) (hs : 0 ≤ s) (x : V3) (hx : x ∈ S) : g.Split (s,0,x) :=
    ⟨hx,fun c => ((hg s hs x hx).1 c).1,fun c => ((hg s hs x hx).1 c).2⟩
  have frame (s : ℝ) (hs : 0 ≤ s) (x : V3) (hx : x ∈ S) (u v : V3)
      (hp : pair (s,0,x) u v) :
      (Tetrad.standard (hor u) (hor v)).Valid g (s,0,x) :=
    (show g.ScreenPair (s,0,x) u v from
      ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2⟩).valid (split s hs x hx)
  let C : Fields.Cylinder := ⟨g,hs,split,fun s h x hx => (hg s h x hx).2.1,by
    intro x hx
    obtain ⟨u,v,hv,hi⟩ := (hg 0 le_rfl x hx).2.2 rfl
    exact ⟨hor u,hor v,frame 0 le_rfl x hx u v hv,hi⟩⟩
  let L : C.Foliation a :=
    ⟨T,b,N,fun r h => (ht r h).1,fun r h => (ht r h).2.1,
      fun r _ => (hN.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id),
      fun r h x hx => ((ht r h).2.2 x hx).1,
      fun r h x hx => ((ht r h).2.2 x hx).2.1,
      fun r h x hx => ((ht r h).2.2 x hx).2.2.1,
      fun r h x hx => ((ht r h).2.2 x hx).2.2.2.1,
      fun r h x hx => ((ht r h).2.2 x hx).2.2.2.2.1,
      fun r h x hx => ((ht r h).2.2 x hx).2.2.2.2.2.1,
      fun r h x hx => ((ht r h).2.2 x hx).2.2.2.2.2.2⟩
  have H : L.Physical X := by
    refine ⟨⟨hT,hN⟩,ha,fun r hr x => (hf r hr x).1,fun r hr x => (hf r hr x).2.1,
      ?_,fun r hr x => (hf r hr x).2.2.2.1,?_⟩
    · intro r hr x u v hv
      exact (hf r hr x).2.2.1 u v ⟨hv.hu,hv.hv,hv.huu,hv.huv,hv.hvv⟩
    intro r hr x
    obtain ⟨u,v,hv,h₁,h₂,h₃⟩ := (hf r hr x).2.2.2.2
    let Y := cut r (n x)
    let l := b r (n x) • ℓ
    let A := Tetrad.standard (hor u) (hor v)
    have he (c : Event) :
        A.einstein g 0 Y l c = b r (n x) * stress M 0 Y (hor u) (hor v) c := by
      have hx : A.einstein g 0 Y l c = b r (n x) • A.einstein g 0 Y ℓ c :=
        (A.einstein_first g Y 0 c).map_smul _ ℓ
      rw [hx,smul_eq_mul]
      exact congrArg (b r (n x) * ·) ((Tetrad.einstein_standard g 0 Y (hor u) (hor v) ℓ c).trans
        (stress_eq g Y (hor u) (hor v) c).symm)
    have hh := (ht r hr).2.2 (n x) (Potential.pt_dot_self x)
    exact ⟨A,frame _ hh.1.le _ (Potential.pt_dot_self x) u v hv,
      (he l).trans h₁,(he _).trans h₂,fun d => (he _).trans (h₃ d)⟩
  have hA : A = EM.initialDensity C.M := by
    funext x
    have h₀ : q (0,n x) = C.screen 0 (n x) := by
      ext u i
      have he := (hq (n x) u (Pi.single i 1)).trans (C.screen_pair 0 (n x) _ _).symm
      simpa using he
    dsimp only [A,area]
    rw [h₀]
    rfl
  have hR : R = C.areaRadius := by dsimp only [R]; rw [hA]; rfl
  rw [hR]
  constructor
  · intro hd
    have hD : C.Dominant := by
      intro s hs x hx
      obtain ⟨u,v,hv,he⟩ := hd s hs x hx
      exact ⟨hor u,hor v,frame s hs x hx u v hv,
        fun c hc => (he c hc).trans_eq (stress_eq g _ _ _ c)⟩
    have h := H.solves E₀ hD
    obtain ⟨P,hP,he⟩ := hl h
    exact ⟨P,he,hA.symm ▸ H.represents.area_integral h,H.represents.area_positive h,
      H.represents.simple_bound h hP hD⟩
  intro W U hW hU sW sU closed hc E B' Q
  let F : EM.TwoForm := ⟨W,hW,sW⟩
  let G : EM.TwoForm := ⟨U,hU,sU⟩
  have hC : C.Charged F G := by
    refine ⟨fun s hs x hx => (hc s hs x hx).1,fun s hs x hx => (hc s hs x hx).2.1,?_,?_⟩
    · intro s hs x hx
      obtain ⟨u,v,hv,hh,_⟩ := (hc s hs x hx).2.2
      exact ⟨_,frame s hs x hx u v hv,hh⟩
    intro s hs x hx
    obtain ⟨u,v,hv,_,hr⟩ := (hc s hs x hx).2.2
    refine ⟨_,frame s hs x hx u v hv,fun c h => ?_⟩
    rw [EM.TwoForm.residual,Tetrad.einstein_standard]
    have hj : stress M 0 (s,0,x) (hor u) (hor v) c =
        C.M.einstein 0 (s,0,x) (hor u) (hor v) ℓ c := stress_eq g _ _ _ _
    have hh := hr c h
    rw [hj] at hh
    exact hh
  have hD := Fields.Cylinder.charged_dominant hC
  have h := H.solves E₀ hD
  obtain ⟨P,hP,he⟩ := hl h
  have hQ : Q = EM.initialCharge C.M F := by
    dsimp only [Q,E]
    rw [hA]
    rfl
  rw [hQ]
  refine ⟨P,he,hA.symm ▸ H.represents.area_integral h,H.represents.area_positive h,
    (H.represents.simple_bound h hP hD).1,?_,(H.represents.flux_integrals h F).2,
    H.represents.charged_bound h hP hC H.matter⟩
  dsimp only [E]
  rw [hA]
  exact (H.represents.flux_integrals h F).1

open scoped ContDiff in
set_option maxHeartbeats 1800000 in
theorem integralBondi : IntegralBondi := by
  unfold IntegralBondi
  rw [sphProb_eq]
  intro h w J p j e a t ha ht hh hw hJ hp hj he I T n E D g H z A B₁ Γ B₂ K S κ L up sq divW
    axis lp W hd hi M N P limit
  let X : Fields := ⟨fun i k => ⟨h i k,hh i k⟩,fun i => ⟨w i,hw i⟩,
    ⟨p,hp⟩,⟨j,hj⟩,⟨e,he⟩,fun i => ⟨J i,hJ i⟩⟩
  have hl (s : X.Solves ⟨t,ht⟩ a) : ∃ Q, Tendsto X.normalized atTop (𝓝 Q) ∧ limit Q := by
    obtain ⟨Q,hQ,_⟩ := s.common_limit
    refine ⟨Q,hQ,fun r => ?_,s.variation,hQ,?_,?_⟩
    · have hn := X.normalized_integrals r
      simpa only [one_mul] using! And.intro hn.time.int hn.space.int
    · intro q V U hq hV hU hQ' nq nU
      let B' : Sachs := ⟨⟨q,hq⟩,fun i => ⟨U i,hU i⟩,⟨V,hV⟩⟩
      have hc : B'.Coordinates X a :=
        ⟨fun r t x => (hQ' r t x).1,fun r t x => (hQ' r t x).2.1,
          fun r t x => (hQ' r t x).2.2.1,fun r t x => (hQ' r t x).2.2.2⟩
      have hn : B'.Normalized := ⟨nq,nU⟩
      refine ⟨fun r => ?_,hc.identification hn s hQ,?_⟩
      · have hc' : Continuous (fun x => r - B'.V.atPoint r x) :=
          continuous_const.sub (B'.V.point_cont r)
        exact ⟨Potential.Schauder.integrable_of_cont hc',
          Potential.Schauder.integrable_of_cont (hc'.smul continuous_subtype_val)⟩
      intro m hm hl
      obtain ⟨h₁,h₂⟩ := hc.mass_aspect hn s hQ hm hl
      exact Prod.ext h₁.eq.symm h₂.eq.symm
    obtain ⟨ρ,F,b,hb,hcuts,hlim⟩ := s.observed_limit hQ
    refine ⟨ρ,F,b,hb,?_,hlim⟩
    filter_upwards [hcuts] with r hr
    obtain ⟨⟨hρ,hF⟩,hρ₀,hφ,hm,hf⟩ := hr
    exact ⟨hρ,hF,hρ₀,hφ.smooth,hφ.inverse,fun x u v h₁ h₂ h₃ h₄ =>
      hφ.positive x u v ⟨h₁,h₂,h₃,h₄⟩,hm,fun τ => ⟨(hf τ).time.int,(hf τ).space.int⟩⟩
  constructor
  · intro hg hconn hz
    obtain ⟨Q,_,hQ⟩ := hl (Fields.Integral.solves (X := X) (p := ⟨t,ht⟩) ha hg hconn hz hd hi)
    exact ⟨Q,hQ⟩
  exact integralSheet_of_curvature (X := X) (t := ⟨t,ht⟩) (limit := limit) ha ⟨hd,hi⟩ hl

end IntegralProof

/-- Theorem 17 with arbitrary shear. Both Maxwell fluxes are computed on the tilted
graph. Only the stress remaining after subtraction of the Maxwell stress tensor
is required to satisfy the dominant energy condition. -/
def Charged : Prop :=
  ∀ (S : Sheet) (W : B → V3) (e p : B → ℝ) (ν : ℝ) (X Y : B → ℝ) (V : B → V3),
    ContDiff ℝ 1 W → Continuous e → Continuous p → (∀ x, x ⬝ᵥ x = 1 → 0 ≤ p (0,x)) →
    S.Cross W e p ν → 0 ≤ ν → Continuous X → Continuous Y → ContDiff ℝ 2 V →
    (∀ z, z.2 ⬝ᵥ z.2 = 1 → V z ⬝ᵥ z.2 = 0) →
    let A := area S.q
    let U := J S.q V
    let H := fun z : B => crossProduct (V z) z.2
    (∀ w : Sky, ∀ s ∈ Ioo 0 (S.T (n w)),
      HasDerivAt (fun t => A (t,n w) * X (t,n w)) (div U s w) s ∧
      HasDerivAt (fun t => A (t,n w) * Y (t,n w)) (div H s w) s) →
    (∀ w : Sky, ∀ s ∈ Icc 0 (S.T (n w)),
      let z := (s,n w)
      let M := inv₂ (g S.q w s)
      let o := S.optics W w s
      let T := project w (V z)
      let I := o.2.2 - (2:ℝ) • (X z • T - Y z • project w (crossProduct z.2 (U z)))
      let j := o.2.1 - (M *ᵥ T) ⬝ᵥ T
      let b := e z - (X z ^ 2 + Y z ^ 2)
      0 ≤ j ∧ 0 ≤ b ∧ (M *ᵥ I) ⬝ᵥ I ≤ 4*j*b) →
    let a := √(∫ w, √(g S.q w 0).det ∂skyProb)
    let Q := fun f : B → ℝ => ∫ w, A (0,n w) * f (0,n w) ∂skyProb
    let q := √(Q X ^ 2 + Q Y ^ 2)
    let F := fun w : Sky =>
      let x := n w
      let z := (S.T x,x)
      let l := fderiv ℝ S.T x
      S.observed W p ν w + ((A z * X z + l (U z))^2 + (A z * Y z + l (H z))^2) / S.R x
    let Z := fun w => F w • (WithLp.toLp 2 (n w) : E3)
    let D := (1/2 : ℝ) • ∫ w, Z w ∂skyProb
    let E := (∫ w, F w ∂skyProb)/2
    Integrable (fun w => √(g S.q w 0).det) skyProb ∧ 0 < a ∧
    (∀ f : B → ℝ, Continuous f → Integrable (fun w => A (0,n w) * f (0,n w)) skyProb) ∧
    Integrable F skyProb ∧ Integrable Z skyProb ∧ ‖D‖ < E ∧ √(‖D‖^2 + chargedMass ν q a ^ 2) ≤ E ∧
      (E = √(‖D‖^2 + chargedMass ν q a ^ 2) ↔ extremalRadius ν q ≤ a ∧
      ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ ∀ ω, ∀ s ∈ Icc 0 (S.T (n ω)),
          let x := n ω
          let f := Real.cosh t + Real.sinh t * (v ⬝ᵥ x)
          let u := a / f
          let r := s + u
          let b := (Real.sinh t / f) • proj x v
          let o := S.optics W ω s
          g S.q ω s = r^2 • (1 : M2) ∧ o.1 = (1/r) • (1 : M2) ∧ proj x (W (s,x)) = (u/r) • b ∧
            p (s,x) = (-s + (u*s/r) * (b ⬝ᵥ b) - ν*(r^3-u^3) + (q/f^2)^2 * (1/u - 1/r))/r^2 ∧ o.2.1 = 0 ∧
            o.2.2 = 0 ∧ e (s,x) = (q/(f*r)^2)^2 ∧ V (s,x) = 0 ∧
            X (s,x) = Q X / (f*r)^2 ∧ Y (s,x) = Q Y / (f*r)^2)

theorem charged : Charged := by
  intro S W e p ν X Y V hW he hp hp₀ hc hν hX hY hV ht A U H hf hm
  let D : ShearedFit.RN.Maxwell.Field := ⟨X,Y,V,hX,hY,hV,ht⟩
  have hC := S.cross W e p ν hc
  obtain ⟨hF,hZ,hE,hL⟩ := S.metric.charged_sheet W e p hW he hp hp₀ D hC hν hf hm
  refine ⟨S.metric.area_integrable,S.metric.aC_pos,?_,hF,hZ,hE,hL,
    S.metric.charged_sheet_iff W e p hW he hp hp₀ hC D hν hf hm⟩
  intro f h
  have h₀ := continuous_const.prodMk (f := fun _ : ℝ × ℝ => (0:ℝ)) SphereCalculus.continuous_nVec
  exact SphereCalculus.integrable_skyProb
    (((S.metric.rawDet_C4.continuous.sqrt.comp h₀).mul (h.comp h₀)).continuousOn)

/-- Sharp charged examples on sheets of prescribed affine duration. -/
def ChargedSharpness : Prop := ∀ a Q ν T ε : ℝ, 0 < a → 0 ≤ Q → 0 ≤ ν → 0 < T → 0 < ε →
    ∃ (S : Sheet) (p X : B → ℝ) (m : ℝ), S.T = (fun _ => T) ∧
      ContDiff ℝ (⊤ : ℕ∞) S.q ∧ ContDiff ℝ (⊤ : ℕ∞) p ∧ ContDiff ℝ (⊤ : ℕ∞) X ∧
      (∀ x, p (0,x) = 0) ∧ S.Cross 0 (fun z => X z ^ 2) p ν ∧
      (∀ w, g S.q w 0 = a^2 • (1:M2) ∧ S.observed 0 p ν w + Q^2 / S.R (n w) = 2*m ∧
        ∀ s ∈ Icc 0 T, area S.q (s,n w) * X (s,n w) = Q ∧
          0 ≤ (S.optics 0 w s).2.1 ∧ (S.optics 0 w s).2.2 = 0) ∧
      chargedMass ν Q a ≤ m ∧ m < chargedMass ν Q a + ε ∧ (m = chargedMass ν Q a ↔ extremalRadius ν Q ≤ a)

theorem charged_sharpness : ChargedSharpness := by
  intro a Q ν T ε ha hQ hν hT hε
  obtain ⟨A,p,X,m,hT',hq,hp,hX,h₀,hc,hg,hm⟩ :=
    ShearedFit.RN.Layer.exists_sheet ha hQ hν hT hε
  let S : Sheet := ⟨A.T,A.R,A.q,A.time,A.size,A.smooth,A.hT,A.hR,A.symmetric,A.det_pos,A.tr_pos,
    A.graph,A.normalized⟩
  refine ⟨S,p,X,m,hT',hq,hp,hX,h₀,?_,hg,hm⟩
  intro s θ φ hs
  dsimp only
  rw [S.area_eq,S.J_eq,S.K_eq]
  exact hc s θ φ hs


/-- Transverse expansion on the terminal graph. -/
def Sheet.pg (S : Sheet) (W : B → V3) (p : B → ℝ) (w : Sky) :=
  let x := n w
  let z := (S.T x,x)
  let k := tgradA S.T x
  p z + (lapS S.T w.1 w.2 + 2*(k ⬝ᵥ W z) - k ⬝ᵥ k / S.R x)/S.R x^2
open scoped ContDiff in
/-- Both classes fix a round terminal cut of radius R with metric derivative 2R times
the round unit metric, zero normal connection and divergence. The larger allows interior
shear and flux. The smaller imposes smooth pure electric data and zero initial pressure. -/
def attainable (ν Q E R : ℝ) (N : ℕ) (pure : Bool) : Set ℝ :=
  {a | ∃ (S : Sheet) (W : B → V3) (e p X : B → ℝ),
    a = √(∫ w, √(g S.q w 0).det ∂skyProb) ∧ ContDiff ℝ 1 W ∧ Continuous e ∧ Continuous p ∧ Continuous X ∧
    S.Dominant W e ∧ (∀ x, x ⬝ᵥ x = 1 → 0 ≤ p (0,x)) ∧ S.Cross W e p ν ∧
    (∀ x, x ⬝ᵥ x = 1 → X (S.T x,x)^2 ≤ e (S.T x,x)) ∧
    (∀ w, let x := n w
      S.R x = R ∧ (1 - lapS (Real.log ∘ S.R) w.1 w.2)/S.R x^2 = 1/R^2 ∧ S.Z W x = 0 ∧
      divS (S.Z W) w.1 w.2 = 0 ∧ g (dr S.q) w (S.T x) = (2*R) • (1:M2)) ∧
    (∀ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ N → let h := fun w => MvPolynomial.eval (n w) f
      (∫ w, X (S.T (n w),n w) * h w ∂skyProb) = Q / R^2 * (∫ w, h w ∂skyProb) ∧
      (∫ w, S.pg W p w * h w ∂skyProb) = (E-R-ν*R^3)/R^2 * (∫ w, h w ∂skyProb)) ∧
    (pure = true → ContDiff ℝ ∞ S.T ∧ ContDiff ℝ ∞ S.q ∧ ContDiff ℝ ∞ W ∧
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ X ∧ (∀ x, p (0,x) = 0) ∧
      ∀ w, let x := n w
        ∀ s ∈ Icc 0 (S.T x), (S.optics W w s).2.1 = 0 ∧ (S.optics W w s).2.2 = 0 ∧
        e (s,x) = X (s,x)^2 ∧ area S.q (s,x) * X (s,x) = area S.q (0,x) * X (0,x))}
/-- Common unattained supremum at each fixed angular resolution. -/
def Resolution : Prop := ∀ ν Q a₀ R : ℝ, 0 ≤ ν → 0 < Q → Q < a₀ → a₀ < R → ∀ N : ℕ,
  let E := a₀ + ν*a₀^3 + Q^2*(1/a₀-1/R)
  ∃ a ∈ Ioo a₀ R, a + ν*a^3 = E ∧ ∀ z, IsLUB (attainable ν Q E R N z) a ∧ a ∉ attainable ν Q E R N z

theorem attainable_eq (ν Q E R : ℝ) (N : ℕ) (z : Bool) :
    attainable ν Q E R N z = ShearedFit.Resolution.attainable ν Q E R N z := by
  ext a
  constructor
  · rintro ⟨S,W,e,p,X,r,hW,he,hp,hX,hd,h₀,hc,h⟩
    exact ⟨S.metric,W,e,p,X,r,hW,he,hp,hX,hd,h₀,S.cross W e p ν hc,h⟩
  · rintro ⟨S,W,e,p,X,r,hW,he,hp,hX,hd,h₀,hc,h⟩
    let T : Sheet := ⟨S.T,S.R,S.q,S.time,S.size,S.smooth,S.hT,S.hR,S.symmetric,S.det_pos,S.tr_pos,
      S.graph,S.normalized⟩
    refine ⟨T,W,e,p,X,r,hW,he,hp,hX,hd,h₀,?_,h⟩
    intro s θ φ hs
    dsimp only
    rw [T.area_eq,T.J_eq,T.K_eq]
    exact hc s θ φ hs

theorem resolution : Resolution := by
  intro ν Q a₀ R hν hQ hQa haR N
  simp_rw [attainable_eq]
  exact ShearedFit.Resolution.sharp_radius hν hQ hQa haR N

end FiniteCut

/-- A shear-free radial Einstein–Maxwell–`Λ` null cone observed at a positive separation
`T > 0`: focusing `r'' = -(σ² + j)r` with `σ = j = 0` (so `r'' = 0`), affine normalization
`r' → 1`, `r(0) = a∘`, Gauss's law `(r²P)' = 0` with charge `a∘²P(0) = Q`, Maxwell energy density
`e = P²`, the transverse constraint `(r²p)' = r²(-1/r² + e - 3ν)` (eq. (13) with `K_q = 1/r²`,
`w = 0`) and `p(0) ≥ 0`. -/
def RadialEMCone (aC Q ν T : ℝ) (r r' p P e : ℝ → ℝ) : Prop :=
  0 < aC ∧ 0 ≤ ν ∧ 0 < T ∧ (∀ s, HasDerivAt r (r' s) s) ∧ (∀ s, HasDerivAt r' 0 s) ∧
    r 0 = aC ∧ Tendsto r' atTop (𝓝 1) ∧
    (∀ s, 0 ≤ s → HasDerivAt (fun t => r t ^ 2 * P t) 0 s) ∧ aC ^ 2 * P 0 = Q ∧ 0 ≤ Q ∧
    (∀ s, e s = P s ^ 2) ∧
    (∀ s, 0 ≤ s → HasDerivAt (fun t => r t ^ 2 * p t) (r s ^ 2 * (-(1 / r s ^ 2) + e s - 3 * ν)) s)
    ∧ 0 ≤ p 0

/-- Area radius, half expansion and the solution of cross-focusing on `q = r²γ`. -/
def cutR (L : ℝ × V3 → ℝ) (s : ℝ) (x : V3) : ℝ := Real.exp (L (s, x))
def cutRate (L : ℝ × V3 → ℝ) (s : ℝ) (x : V3) : ℝ := fderiv ℝ L (s, x) (1, 0)
def cutP (ν : ℝ) (L e : ℝ × V3 → ℝ) (p₀ : V3 → ℝ) (W : ℝ × V3 → V3) (s θ φ : ℝ) : ℝ :=
  let x := nS θ φ
  (cutR L 0 x ^ 2 * p₀ x + ∫ z in (0 : ℝ)..s, -1 + lapS (fun y => L (z, y)) θ φ +
    divS (fun y => W (z, y)) θ φ + W (z, x) ⬝ᵥ W (z, x) + cutR L z x ^ 2 * (e (z, x) - 3 * ν)) /
    cutR L s x ^ 2
/-- Twice the charged mass aspect, including the graph correction on `s = T(x)`. -/
def cutDensity (ν : ℝ) (T p₀ : V3 → ℝ) (L e P B : ℝ × V3 → ℝ) (W : ℝ × V3 → V3)
    (θ φ : ℝ) : ℝ :=
  let x := nS θ φ
  let R y := cutR L (T y) y
  let Z y := W (T y, y) + (1 / R y) • tgradA (fun z => R z - T z) y
  let d := tgradA T x
  let p := cutP ν L e p₀ W (T x) θ φ +
    (lapS T θ φ + 2 * (d ⬝ᵥ W (T x, x)) - (d ⬝ᵥ d) / R x) / R x ^ 2
  R x * (1 - lapS (fun y => L (T y, y)) θ φ) + R x ^ 2 * p + R x * divS Z θ φ +
    R x * (Z x ⬝ᵥ Z x) / 3 + ν * R x ^ 3 + R x ^ 3 * (P (T x, x) ^ 2 + B (T x, x) ^ 2)

private theorem cutP_eq (X : Characteristic.ChargedSheet) (s θ φ : ℝ) :
    cutP X.ν X.ℓ X.e X.p0 X.W s θ φ = X.p s θ φ := by
  have he (z : ℝ) : -1 + lapS (fun y => X.ℓ (z, y)) θ φ +
      divS (fun y => X.W (z, y)) θ φ + X.W (z, nS θ φ) ⬝ᵥ X.W (z, nS θ φ) +
      cutR X.ℓ z (nS θ φ) ^ 2 * (X.e (z, nS θ φ) - 3 * X.ν) = X.crossI z θ φ := by
    change -1 + Characteristic.lapS (fun y => X.ℓ (z, y)) θ φ +
      SphereCalculus.divS (fun y => X.W (z, y)) θ φ +
      X.W (z, SphereCalculus.nVec θ φ) ⬝ᵥ X.W (z, SphereCalculus.nVec θ φ) +
      X.r z θ φ ^ 2 * (X.ee z θ φ - 3 * X.ν) = _
    rw [Characteristic.SmoothBalanceSheet.crossI, Characteristic.SmoothBalanceSheet.Kq,
      Characteristic.SmoothBalanceSheet.divw, Characteristic.SmoothBalanceSheet.wq2,
      X.lapL_eq, Characteristic.lapS_div (Characteristic.contDiff_slice X.hℓ z),
      Characteristic.jdiv_slice X.hW]
    field_simp [X.r_ne z θ φ]
    ring
  dsimp only [cutP]
  simp_rw [he]
  rfl

private theorem cutDensity_eq (X : Characteristic.ChargedSheet) :
    cutDensity X.ν X.T X.p0 X.ℓ X.e X.P X.B X.W = X.aspect := by
  funext θ φ
  dsimp only [cutDensity]
  rw [cutP_eq]
  let x := SphereCalculus.nVec θ φ
  change X.R1a x * (1 - Characteristic.lapS X.L1 θ φ) +
    X.R1a x ^ 2 * (X.p (X.T x) θ φ + (X.lapT θ φ +
      2 * (Characteristic.tgrad X.T x ⬝ᵥ X.W (X.T x, x)) -
      (Characteristic.tgrad X.T x ⬝ᵥ Characteristic.tgrad X.T x) / X.R1a x) / X.R1a x ^ 2) +
    X.R1a x * SphereCalculus.divS X.Zamb θ φ + X.R1a x * (X.Zamb x ⬝ᵥ X.Zamb x) / 3 +
    X.ν * X.R1a x ^ 3 + X.R1a x ^ 3 * (X.P (X.T x, x) ^ 2 + X.B (X.T x, x) ^ 2) =
    (X.T x + X.ua x) ^ 3 * X.Kg θ φ + (X.T x + X.ua x) ^ 2 * X.pg θ φ +
    (X.T x + X.ua x) * SphereCalculus.divS X.Zamb θ φ + (X.T x + X.ua x) * ‖X.Zf θ φ‖ ^ 2 / 3 +
    X.ν * (X.T x + X.ua x) ^ 3 + (X.T x + X.ua x) ^ 3 * (X.P (X.T x, x) ^ 2 + X.B (X.T x, x) ^ 2)
  dsimp only [x]
  rw [X.T_add_ua, Characteristic.SmoothBalanceSheet.Kg, Characteristic.SmoothBalanceSheet.pg,
    X.k2_tgrad, X.wk_tgrad, X.Zf_sq]
  field_simp [X.R1a_ne _]
/-- The uncorrected F = R₀ + R₀²p + νR₀³ for initial radius u, p₀ = 0 and
terminal P = G/R₀². The Coulomb integral stops at R₀, with no terminal flux correction. -/
def chDensity (ν R₀ : ℝ) (u G : V3 → ℝ) (θ φ : ℝ) : ℝ :=
  u (nS θ φ) + ν * u (nS θ φ) ^ 3 - lapS u θ φ +
    tgradA u (nS θ φ) ⬝ᵥ tgradA u (nS θ φ) / u (nS θ φ) +
    G (nS θ φ) ^ 2 * (1 / u (nS θ φ) - 1 / R₀)

/-- The energy density of a `C²` first cut positive on `𝕊²` and a continuous charge is continuous
on the sky. -/
private theorem continuous_chDensity {ν R₀ : ℝ} {u G : V3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hG : Continuous G) (hpos : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < u x) :
    Continuous (fun ω : ℝ × ℝ => chDensity ν R₀ u G ω.1 ω.2) := by
  have hn := NullPenrose.SphereCalculus.continuous_nVec
  have hun : Continuous fun ω : ℝ × ℝ => u (nS ω.1 ω.2) := hu.continuous.comp hn
  have hne : ∀ ω : ℝ × ℝ, u (nS ω.1 ω.2) ≠ 0 := fun ω =>
    (hpos _ (NullPenrose.SphereCalculus.nVec_dot_self ω.1 ω.2)).ne'
  have hgr : ContDiff ℝ 1 (gradA u) := NullPenrose.Characteristic.contDiff_grad hu
  have hlap : Continuous fun ω : ℝ × ℝ => lapS u ω.1 ω.2 :=
    (NullPenrose.SphereCalculus.continuous_divS hgr).sub
      (continuous_const.mul ((hgr.continuous.comp hn).dotProduct hn))
  have ht : Continuous fun ω : ℝ × ℝ => tgradA u (nS ω.1 ω.2) :=
    NullPenrose.Characteristic.ZonalCaps.continuous_tgrad_sky (hu.of_le (by norm_num))
  have hGn : Continuous fun ω : ℝ × ℝ => G (nS ω.1 ω.2) := hG.comp hn
  unfold chDensity
  exact (((hun.add (continuous_const.mul (hun.pow 3))).sub hlap).add
    ((ht.dotProduct ht).div hun hne)).add
    ((hGn.pow 2).mul ((continuous_const.div hun hne).sub continuous_const))

/-- The charged bound, sharpness, resolution and both asymptotic estimates. The remaining clauses give the photon
sphere bound, radial minimum and witness, and the unrestricted mass bound for shear-free graphs. -/
theorem charged_threshold_and_resolution :
    FiniteCut.Charged ∧ FiniteCut.ChargedSharpness ∧ FiniteCut.Resolution ∧ FiniteCut.IntegralBondi ∧
    (∀ a q : ℝ, 0 < a → 0 ≤ q → q ≤ a →
      let f : ℝ → ℝ := fun R => 1 - (a + q ^ 2 / a) / R + q ^ 2 / R ^ 2
      let Rph : ℝ := (3 * (a + q ^ 2 / a) + Real.sqrt (9 * (a + q ^ 2 / a) ^ 2 - 32 * q ^ 2)) / 4
      f a = 0 ∧ 3 * a / 2 ≤ Rph ∧ Rph ≤ 2 * a ∧ ∀ R, a ≤ R → f R / R ^ 2 ≤ f Rph / Rph ^ 2) ∧
    (∀ ν Q aC : ℝ, 0 < aC → 0 ≤ ν →
      (0 ≤ extremalRadius ν Q ∧ extremalRadius ν Q ^ 2 + 3 * ν * extremalRadius ν Q ^ 4 = Q ^ 2 ∧
        ∀ x, 0 ≤ x → x ^ 2 + 3 * ν * x ^ 4 = Q ^ 2 → x = extremalRadius ν Q) ∧
      IsLeast (rnPhi ν Q '' Ici aC) (2 * chargedMass ν Q aC) ∧
      (∀ b, aC ≤ b → rnPhi ν Q b = 2 * chargedMass ν Q aC → b = max aC (extremalRadius ν Q)) ∧
      ∀ U₂, aC ≤ Q → aC ≤ U₂ →
        2 * chargedMass ν Q aC ≤ 2 * Q + (max 0 (Q - U₂)) ^ 2 / U₂ + ν * U₂ ^ 3) ∧
    (∀ (aC Q ν T : ℝ) (r r' p P e : ℝ → ℝ), RadialEMCone aC Q ν T r r' p P e →
      chargedMass ν Q aC ≤ (r T + r T ^ 2 * p T + ν * r T ^ 3 + r T ^ 3 * P T ^ 2) / 2) ∧
    (∃ (T : ℝ) (r r' p P e : ℝ → ℝ), RadialEMCone 1 (1 / 2) 1 T r r' p P e ∧
      (r T + r T ^ 2 * p T + 1 * r T ^ 3 + r T ^ 3 * P T ^ 2) / 2 = chargedMass 1 (1 / 2) 1) ∧
    (∀ (ν : ℝ) (T p₀ : V3 → ℝ) (L e P B : ℝ × V3 → ℝ) (W : ℝ × V3 → V3),
      0 ≤ ν → ContDiff ℝ 2 T → ContDiff ℝ 2 L → ContDiff ℝ 1 W →
      Continuous p₀ → Continuous e → Continuous P → Continuous B →
      (∀ θ φ, let x := nS θ φ
        0 < T x ∧ 0 ≤ p₀ x ∧ cutR L (T x) x * cutRate L (T x) x = 1 ∧
        (∀ s, W (s, x) ⬝ᵥ x = 0) ∧
        (∀ s ∈ Icc 0 (T x), P (s, x) ^ 2 + B (s, x) ^ 2 ≤ e (s, x)) ∧
        ∀ s ∈ Ioo 0 (T x),
          HasDerivAt (fun z => cutR L z x * cutRate L z x) 0 s ∧
          HasDerivAt (fun z => cutR L z x ^ 2 • W (z, x))
            (cutR L s x ^ 2 • tgradA (cutRate L s) x) s ∧
          HasDerivAt (fun z => cutR L z x ^ 2 * P (z, x)) 0 s ∧
          HasDerivAt (fun z => cutR L z x ^ 2 * B (z, x)) 0 s) →
      let H := cutDensity ν T p₀ L e P B W
      let a := Real.sqrt (∫ ω, cutR L 0 (nS ω.1 ω.2) ^ 2 ∂skyProb)
      let q (F : ℝ × V3 → ℝ) := ∫ ω, cutR L 0 (nS ω.1 ω.2) ^ 2 * F (0, nS ω.1 ω.2) ∂skyProb
      let Q := Real.sqrt (q P ^ 2 + q B ^ 2)
      let E := (∫ ω, H ω.1 ω.2 ∂skyProb) / 2
      let D := (1 / 2 : ℝ) • ∫ ω, H ω.1 ω.2 • (WithLp.toLp 2 (nS ω.1 ω.2) : E3) ∂skyProb
      Continuous (fun ω : ℝ × ℝ => H ω.1 ω.2) ∧
      Real.sqrt (‖D‖ ^ 2 + (rnPhi ν Q a / 2) ^ 2) ≤ E ∧
      Real.sqrt (‖D‖ ^ 2 + chargedMass ν Q a ^ 2) ≤ E ∧
      (E = Real.sqrt (‖D‖ ^ 2 + chargedMass ν Q a ^ 2) ↔ extremalRadius ν Q ≤ a ∧
        ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ ∀ θ φ, let x := nS θ φ
          let f := Real.cosh t + Real.sinh t * (v ⬝ᵥ x)
          let V := (Real.sinh t / f) • (v - (v ⬝ᵥ x) • x)
          p₀ x = 0 ∧ ∀ s ∈ Icc 0 (T x),
            let r := cutR L s x
            let R := f * r
            let k := (-s) • V
            let pg := cutP ν L e p₀ W s θ φ + (s * (V ⬝ᵥ V - (1 / f ^ 2 - 1)) +
              2 * (W (s, x) ⬝ᵥ k) - (k ⬝ᵥ k) / r) / r ^ 2
            R = f * s + a ∧ W (s, x) - (1 / r) • k - V = 0 ∧
            R ^ 2 * P (s, x) = q P ∧ R ^ 2 * B (s, x) = q B ∧ R ^ 4 * e (s, x) = Q ^ 2 ∧
            f * pg = -(1 - rnPhi ν Q a / R + ν * R ^ 2 + Q ^ 2 / R ^ 2) / R)) ∧
    ∀ (ν Q a₀ R₀ : ℝ) (N : ℕ), 0 ≤ ν → 0 < Q → Q < a₀ → a₀ < R₀ →
      ∃ ap ∈ Ioo a₀ R₀, ap + ν * ap ^ 3 = a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R₀) ∧
        (∀ x ∈ Ioo a₀ R₀, x + ν * x ^ 3 = a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R₀) →
          x = ap) ∧
        ∃ u G : ℝ → V3 → ℝ, (∀ᶠ δ in 𝓝[>] (0:ℝ),
            ContDiff ℝ (⊤ : ℕ∞) (u δ) ∧ ContDiff ℝ (⊤ : ℕ∞) (G δ) ∧
            Continuous (fun ω : ℝ × ℝ => chDensity ν R₀ (u δ) (G δ) ω.1 ω.2) ∧
            (∀ x : V3, x ⬝ᵥ x = 1 → 0 < u δ x ∧ u δ x < R₀ ∧ 0 ≤ G δ x ∧
              (G δ x ≠ 0 → u δ x = R₀ * (1 - δ ^ 8))) ∧
            ∫ ω, G δ (nS ω.1 ω.2) ∂skyProb = Q ∧
            (∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 ∂skyProb) = ap + ν * ap ^ 3 ∧
            ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N →
              (∫ ω, G δ (nS ω.1 ω.2) * MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb) =
                Q * (∫ ω, MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb) ∧
              (∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 * MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb) =
                (ap + ν * ap ^ 3) * ∫ ω, MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb) ∧
          Tendsto (fun δ => Real.sqrt (∫ ω, u δ (nS ω.1 ω.2) ^ 2 ∂skyProb)) (𝓝[>] 0) (𝓝 ap) := by
  refine ⟨FiniteCut.charged, FiniteCut.charged_sharpness, FiniteCut.resolution, FiniteCut.integralBondi, fun a q ha hq0 hqa => ?_, fun ν Q aC haC hν => ?_, fun aC Q ν T r r' p P e hC => ?_,
    ?_, ?_, fun ν Q a₀ R₀ N hν hQ hQa haR => ?_⟩
  · intro f Rph
    exact ⟨NullPenrose.ChargedPenrose.fQ_horizon ha.ne', NullPenrose.ChargedPenrose.Rph_ge ha hq0 hqa,
      NullPenrose.ChargedPenrose.Rph_le ha hq0 hqa,
      fun R hR => NullPenrose.ChargedPenrose.photon_max ha hq0 hqa hR⟩
  · obtain ⟨hmin, huniq⟩ := NullPenrose.ChargedPenrose.mCharged_isLeast (Q := Q) haC hν
    obtain ⟨hae0, haeq⟩ := NullPenrose.ChargedPenrose.ae_spec (Q := Q) hν
    exact ⟨⟨hae0, haeq, fun x hx h => NullPenrose.ChargedPenrose.ae_unique hν hx h⟩, hmin, huniq,
      fun U₂ haQ hU => NullPenrose.ChargedPenrose.three_terms_ge haC hν haQ hU⟩
  · obtain ⟨haC, hν, hT, hr, hr', hr0, hslope, hmax, hch, hQ, hed, hcross, hp0⟩ := hC
    let C : NullPenrose.NullConstraints.RadialEMCone :=
      { aC := aC, Q := Q, ν := ν, T := T, r := r, r' := r', σ := fun _ => 0, j := fun _ => 0,
        p := p, P := P, e := e, haC := haC, hν := hν, hT := hT.le, hr := hr,
        focus := fun s => (hr' s).congr_deriv (by simp), shear_free := fun _ => rfl,
        no_flux := fun _ => rfl, hr0 := hr0, slope := hslope, maxwell := hmax, charge := hch,
        hQ := hQ, energy_density := hed, cross := hcross, hp0 := hp0 }
    exact C.charge_bound
  · open NullPenrose.NullConstraints in
    obtain ⟨-, -, -, hEq⟩ := rn_witness
    refine ⟨rnCone.T, rnCone.r, rnCone.r', rnCone.p, rnCone.P, rnCone.e,
      ⟨rnCone.haC, rnCone.hν, one_pos, rnCone.hr, fun s => ?_, rnCone.hr0, rnCone.slope,
        rnCone.maxwell, rnCone.charge, rnCone.hQ, rnCone.energy_density, rnCone.cross,
        rnCone.hp0⟩, hEq⟩
    have h := rnCone.focus s
    rw [rnCone.shear_free s, rnCone.no_flux s] at h
    exact h.congr_deriv (by ring)
  · intro ν T p₀ L e P B W hν hT hL hW hp₀ he hP hB hc
    let X : Characteristic.ChargedSheet := {
      ν := ν, T := T, p0 := p₀, ℓ := L, W := W, e := e, P := P, B := B
      hT := hT, hp0 := hp₀, hℓ := hL, hW := hW, he := he, hP := hP, hB := hB
      j := fun _ => 0, hj := fun _ _ _ => le_rfl
      hTpos := fun θ φ => (hc θ φ).1
      hp0nn := fun θ φ => (hc θ φ).2.1
      slope := fun θ φ => (hc θ φ).2.2.1
      hWtan := fun s θ φ => (hc θ φ).2.2.2.1 s
      energy := fun θ φ => (hc θ φ).2.2.2.2.1
      focus := fun θ φ s hs => by
        rw [neg_zero, zero_mul]
        exact ((hc θ φ).2.2.2.2.2 s hs).1
      gaussE := fun θ φ s hs => ((hc θ φ).2.2.2.2.2 s hs).2.2.1
      gaussB := fun θ φ s hs => ((hc θ φ).2.2.2.2.2 s hs).2.2.2 }
    have hj : X.NoNullFlux := fun _ _ _ _ => rfl
    have hm : X.Momentum := by
      intro θ φ s hs
      refine ⟨0, zero_dotProduct _, ?_, ?_⟩
      · change (0 : V3) ⬝ᵥ 0 ≤ 4 * 0 * e (s, nS θ φ) * cutR L s (nS θ φ) ^ 2
        simp
      · rw [add_zero]
        exact ((hc θ φ).2.2.2.2.2 s hs).2.1
    have hd : cutDensity ν T p₀ L e P B W = X.aspect := cutDensity_eq X
    dsimp only
    rw [hd]
    have hp := X.invariant_phi hj hm hν
    have hl := X.thm_charged hj hm hν
    have hr := X.thm_charged_rn hj hm hν
    rw [X.Ech_eq] at hp hl hr
    refine ⟨X.aspect_cont, hp, hl, hr.trans ?_⟩
    refine and_congr_right fun _ => exists_congr fun v => exists_congr fun t =>
      and_congr_right fun hv => forall_congr' fun θ => forall_congr' fun φ =>
        and_congr_right fun _ => forall_congr' fun s => forall_congr' fun _ => ?_
    have hx := SphereCalculus.nVec_dot_self θ φ
    dsimp only [Characteristic.SmoothBalanceSheet.restR, Characteristic.SmoothBalanceSheet.restW,
      Characteristic.SmoothBalanceSheet.restP]
    rw [Characteristic.Boost.grad_cut hv t _ hx, Characteristic.Boost.lap_cut hv t,
      Characteristic.Boost.cut_recover, ← cutP_eq]
    unfold Characteristic.Boost.drift
    rw [Characteristic.Boost.fac_eq hv t hx]
    rfl
  · obtain ⟨ap, hap, hapeq, u, G, hev, haC⟩ :=
      NullPenrose.Characteristic.ChargedResolution.prop_chresolution_exact hν hQ hQa
        haR N
    obtain ⟨x, -, huniq⟩ := NullPenrose.ChargedPenrose.exists_unique_aplus hν hQ hQa haR
    have hxap : ap = x := huniq ap ⟨hap, hapeq⟩
    refine ⟨ap, hap, hapeq, fun y hy hyeq => (huniq y ⟨hy, hyeq⟩).trans hxap.symm, u, G, hev, haC⟩

end NullPenrose.Challenge

/-! ## Axiom audit for the public proofs and bridges -/

/--
info: 'NullPenrose.Challenge.charged_threshold_and_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.charged_threshold_and_resolution
/--
info: 'NullPenrose.Challenge.comparison_identity_at_nonzero_impact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.comparison_identity_at_nonzero_impact
/--
info: 'NullPenrose.Challenge.comparison_rays_and_photon_sphere_delay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.comparison_rays_and_photon_sphere_delay
/--
info: 'NullPenrose.Challenge.instIsProbabilityMeasureProdRealSkyProb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.instIsProbabilityMeasureProdRealSkyProb
/--
info: 'NullPenrose.Challenge.leraySchauder_continuation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.leraySchauder_continuation
/--
info: 'NullPenrose.Challenge.round_generator_penrose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.round_generator_penrose
/--
info: 'NullPenrose.Challenge.sheared_cone_penrose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.sheared_cone_penrose
/--
info: 'NullPenrose.Challenge.sky_fit_apriori_and_degree_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.sky_fit_apriori_and_degree_one
/--
info: 'NullPenrose.Challenge.tau_one_third_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.tau_one_third_sharpness
/--
info: 'NullPenrose.Challenge.nS.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.nS.eq_1
/--
info: 'NullPenrose.Challenge.shearAC.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.shearAC.eq_1
/--
info: 'NullPenrose.Challenge.shearEnergy.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.shearEnergy.eq_1
/--
info: 'NullPenrose.Challenge.sixP.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.sixP.eq_1
/--
info: 'NullPenrose.SharpnessAndBochner.P6.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.P6.eq_1
/--
info: 'NullPenrose.Challenge.FiniteCut.K.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.K.eq_1
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.C_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.C_eq
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.H_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.H_eq
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.J_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.J_eq
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.K_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.K_eq
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.area_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.area_eq
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.cross
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.det_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.det_pos
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.graph
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.hR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.hR
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.hT
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.mk.inj
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.mk.injEq
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.mk.sizeOf_spec
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.normalized
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.size
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.smooth
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.symmetric
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.time
/--
info: 'NullPenrose.Challenge.FiniteCut.Sheet.tr_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.Sheet.tr_pos
/--
info: 'NullPenrose.Challenge.FiniteCut.penrose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.penrose
/--
info: 'NullPenrose.Challenge.FiniteCut.ads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.ads
/--
info: 'NullPenrose.Challenge.FiniteCut.bondi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.bondi
/--
info: 'NullPenrose.Challenge.FiniteCut.charged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.charged
/--
info: 'NullPenrose.Challenge.FiniteCut.charged_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.charged_sharpness
/--
info: 'NullPenrose.Challenge.FiniteCut.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.sharp
/--
info: 'NullPenrose.Challenge.FiniteCut.attainable_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.attainable_eq
/--
info: 'NullPenrose.Challenge.FiniteCut.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.resolution
/--
info: 'NullPenrose.Challenge.FiniteCut.integralBondi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Challenge.FiniteCut.integralBondi
