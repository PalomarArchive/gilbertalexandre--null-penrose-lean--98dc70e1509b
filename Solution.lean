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

/-- **The sky identity, the Bochner maximum principle, Lemma 10 with uniform constants, the seed
and the Green operator.** (i) `prop:green`: for a `C²` field `b` tangent to `𝕊²` with
`|b| < d_c(a)`, the sky integrand `c(a, |b|) - a - div b + L(a, |b|) det ∇b` is integrable with
mean zero. (ii) The Bochner maximum principle: if at every maximum point `x₀` of `|b|` the
great-circle derivatives of `div b` and `curl b` are bounded by `M_E`, then `|b| ≤ 3M_E` on `𝕊²`;
if they vanish there (`M_E = 0`, the round input of Lemma 11), `b ≡ 0` and the fit
`⟨c(a, |b|)⟩ = ū` gives `a = ū`. (iii) Lemma 10 (`lem:apriori`) at a fixed point, from the raw
`eq:crit2` bound with the constants `C₂ = 6000`, `C₁ = 700` of Lemma 9 and no sky-constant moment
bound: let `b` be a `C²` tangent field whose `div b`, `curl b` are differentiable sources
`S_d(x, b(x))`, `S_c(x, b(x))` with frame derivatives bounded by `C_E`, with subcritical impacts,
`⟨c⟩ = ū > 0`, `⟨1/L⟩ζ = ⟨(𝒯⁺ - 1)/L⟩` (the three averaged quantities integrable), the pointwise
`eq:crit2` bound, and at the maxima of `|b|` the trace source
`div b = 2(1 + Re ζ)/L - (∫K s/(DL) + m) + err` (`m ≥ 0`, `|err| ≤ C_E`); then
`ū ≤ a ≤ A_* = max(3C_E, ū + 18C_E²/ū)`, `|ζ| ≤ Z_* = 1 + 6·10⁴e⁹ + 1400e⁹C_E/ū`,
`|b| ≤ 3C_E` and `Δ_c(a, |b|) ≥ δ_* = min(10⁻³, e^{-(3(1 + Z_*) + 128C_E/ū)}) > 0` in every
direction: the constants depend only on `ū` and `C_E`. (iv) Lemma 11: at zero impact
`𝒯₀⁺(a) = 1 + (ū - a)/(2a)` and `𝒮₀ = (1 + ζ - 𝒯₀⁺)/L = 0` (with `ζ = (ū - a)/(2a)`) for every
`a > 0`; along the joint variation `(ū + εȧ, |εḋ|)`, `c - ū` has derivative `ȧ` and `𝒮₀` has
derivative `0`; at fixed `a = ū`, the impact derivatives of `𝒯₀⁺(ū, |εḋ|)` and `L(ū, |εḋ|)` are
`0` (along the joint variation they are `-ȧ/(2ū)` and `-ȧ/(2ū²)`). These are the directional
derivatives behind `D(Id - 𝓕₀)(ū, 0) = Id`. (v) The solution operator of Theorem 12: the
spherical Green operator `G f(x) = ∫ f(y) K(x, y) dσ(y)/(4π)` is a compact linear map
`C⁰(𝕊²) → C⁰(𝕊², ℝ³)` with `‖G‖ ≤ 4` and tangent values; it gains half a derivative,
`|G f(x) - G f(x')| ≤ 14‖f‖_{C⁰}|x - x'|^{1/2}` (the first step of the Schauder bootstrap); and it
inverts the spherical divergence with curl-free output on every source: for every `k ≥ 1` and
every ambient `Cᵏ` function `F`, `G(F|_{𝕊²})` is the trace of an ambient `Cᵏ` tangent field `B`
with `div_S B = F - ⟨F⟩` and `curl_S B = 0` at every sky point (`F` is continuous, so its sky mean
is a genuine integral). On `ℓ = 1` the field is explicit: `G(w·y)` is the trace of
`B_w(x) = -(w - (w·x)x)/2`, `div_S B_w = w·n`, `curl_S B_w = 0`. -/
theorem sky_fit_apriori_and_degree_one :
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
    (∀ (ubar CE a mkm err : ℝ) (b : V3 → V3) (Sd Sc : V3 × V3 → ℝ) (ζ : ℂ) (T : ℝ × ℝ → ℂ),
      let d : ℝ × ℝ → ℝ := fun ω => Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2))
      let Z : ℝ := 1 + 10 * Real.exp 9 * 6000 + 2 * Real.exp 9 * 700 * CE / ubar
      ContDiff ℝ 2 b → (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) →
      (∀ p, DifferentiableAt ℝ Sd p) → (∀ p, DifferentiableAt ℝ Sc p) →
      (∀ x : V3, x ⬝ᵥ x = 1 → divA b x = Sd (x, b x) ∧ curlA b x = Sc (x, b x)) →
      (∀ x e₁ e₂ : V3, x ⬝ᵥ x = 1 → e₁ ⬝ᵥ e₁ = 1 → e₂ ⬝ᵥ e₂ = 1 → e₁ ⬝ᵥ e₂ = 0 →
        e₁ ⨯₃ e₂ = x → ∀ t : ℝ, 0 ≤ t →
        |fderiv ℝ Sd (x, t • e₁) (e₁, -t • x)| + |fderiv ℝ Sc (x, t • e₁) (e₂, 0)| +
          |fderiv ℝ Sd (x, t • e₁) (0, t • e₂)| + |fderiv ℝ Sc (x, t • e₁) (0, t • e₂)| ≤ CE) →
      0 ≤ CE → 0 < a →
      (∀ x : V3, x ⬝ᵥ x = 1 → Real.sqrt (b x ⬝ᵥ b x) < 3 * Real.sqrt 3 / 2 * a) → 0 < ubar →
      Measurable (fun ω => intercept a (d ω)) → Integrable (fun ω => intercept a (d ω)) skyProb →
      Integrable (fun ω => 1 / Lker a (d ω)) skyProb →
      Integrable (fun ω => (T ω - 1) / (Lker a (d ω) : ℂ)) skyProb →
      ∫ ω, intercept a (d ω) ∂skyProb = ubar →
      ((∫ ω, 1 / Lker a (d ω) ∂skyProb : ℝ) : ℂ) * ζ =
        ∫ ω, (T ω - 1) / (Lker a (d ω) : ℂ) ∂skyProb →
      (∀ ω, ‖(T ω - 1) / (Lker a (d ω) : ℂ)‖ ≤
        1 / Lker a (d ω) + (6000 * a * critLog a (d ω) + 700 * CE)) →
      (∀ x₀ : V3, x₀ ⬝ᵥ x₀ = 1 → (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ b x ≤ b x₀ ⬝ᵥ b x₀) →
        let d₀ : ℝ := Real.sqrt (b x₀ ⬝ᵥ b x₀)
        divA b x₀ = 2 * (1 + ζ.re) / Lker a d₀ -
          ((∫ R in Ioi a, Kker a d₀ R * travel a d₀ R / (rayD a d₀ R * Lker a d₀)) + mkm) + err) →
      0 ≤ mkm → |err| ≤ CE →
      ubar ≤ a ∧ a ≤ max (3 * CE) (ubar + 18 * CE ^ 2 / ubar) ∧ ‖ζ‖ ≤ Z ∧
        ∀ ω, d ω ≤ 3 * CE ∧
          min (1 / 1000) (Real.exp (-(3 * (1 + Z) + 128 * CE / ubar))) ≤ critGap a (d ω)) ∧
    (∀ ubar : ℝ, 0 < ubar → ∀ adot ddot : ℝ,
      let T : ℝ → ℝ → ℝ := fun a d => Tcof a d (fun _ => ubar) (fun _ => ubar)
      let S : ℝ → ℝ → ℝ := fun a d => (1 + (ubar - a) / (2 * a) - T a d) / Lker a d
      (∀ a : ℝ, 0 < a → T a 0 = 1 + (ubar - a) / (2 * a) ∧ S a 0 = 0) ∧
        HasDerivAt (fun ε => intercept (ubar + ε * adot) |ε * ddot| - ubar) adot 0 ∧
        HasDerivAt (fun ε => T ubar |ε * ddot|) 0 0 ∧
        HasDerivAt (fun ε => Lker ubar |ε * ddot|) 0 0 ∧
        HasDerivAt (fun ε => S (ubar + ε * adot) |ε * ddot|) 0 0) ∧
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
  refine ⟨fun a b ha hb htan hsub => ?_, fun b ME hb htan hME => ?_, ?_, ?_, ?_⟩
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
  · intro ubar CE a mkm err b Sd Sc ζ T d Z hb htan hSd hSc hfix hCE hCE0 ha hsub hu hm hc hL hT
      hfit hhom hcrit htrace hmk herr
    obtain ⟨h1, h2, h3, h4, h5⟩ := NullPenrose.Lemma10Uniformity.fixed_point_apriori_from_raw_crit2
      hb htan hSd hSc (fun x hx => (hfix x hx).1) (fun x hx => (hfix x hx).2)
      (fun x hx e₁ e₂ hF t ht => hCE x e₁ e₂ hx hF.hu hF.hv hF.huv hF.hx t ht) hCE0 ha hsub hu
      hm hc hL hT hfit hhom hcrit htrace hmk herr
    exact ⟨h1, h2, h3, fun ω => ⟨h4 ω, h5 ω⟩⟩
  · intro ubar hu adot ddot T S
    exact ⟨fun a ha => ⟨(NullPenrose.DelayAndDegree.T0plus_zero a ubar).trans
        (NullPenrose.DelayAndDegree.roundT_eq ha ubar),
        NullPenrose.DelayAndDegree.S0_zero ha ubar⟩,
      NullPenrose.DelayAndDegree.degree_one_full hu adot ddot⟩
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

/-- **Theorem 12 and Theorem 8 for round generators, with Schwarzschild rigidity.** Throughout,
the integration constant `C` is continuous in `(θ, φ)` and `p₀ ≥ 0` is continuous on the closed
rectangle `skyRect = [0, π] × [0, 2π]` (both continuity hypotheses are used: without them the sky
energy can diverge); `2𝓔_* = ⟨u + r_i²p₀ + ∫_0^∞ |w|²⟩` is the energy of `eq:flat` (`r_i = u`)
and `a∘ = ⟨u²⟩^{1/2}`. (i) Given a fit: for every fitted triple (`RoundFit`, at an arbitrary
subcritical impact field) the current energy `∫_0^∞ |w|²` converges on every ray, the intercept and
the sky integrands are integrable, `2𝓔_* ≥ a∘`, and equality forces the Schwarzschild data:
`a = a∘`, `ζ = 0`, `b ≡ 0` on `𝕊²`, `u ≡ a∘`, and `p₀ = 0`, `C = 0`, `w ≡ 0` on every ray of
`skyRect`. (ii) With no fit assumed (Theorem 12 and Theorem 8): for every ambient `C²` delay
`u > 0` on `𝕊²`, of arbitrary amplitude (no smallness, no a priori bound, no regularity hypothesis
on the fit), a fitted triple `(a, b, ζ = 0)` exists, with a `C²` tangent subcritical impact field
`b`, `curl_S b = 0` and an integrable intercept; the current energy converges on every ray, the
sky integrands are integrable, `2𝓔_* ≥ a∘`, and `2𝓔_* = a∘` holds **if and only if** `u ≡ a∘`
and `p₀ = 0`, `C = 0`, `w ≡ 0` on every ray of `skyRect`. (iii) The fit is genuinely nonlinear and
at nonzero impact: for the large-amplitude delay `u(x) = 1 + x₃/2` (fitted triples exist by (ii)),
every fitted triple has an impact field `b` that does not vanish identically on `𝕊²`. -/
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

/-- Every library `ShearCone` whose current energy converges on each ray is a `ShearedFit`. -/
private theorem shearedFit_of_cone (C : NullPenrose.GeneralCoframeReduction.ShearCone)
    (hint : ∀ ω, IntegrableOn (fun s => ‖C.w ω s‖ ^ 2 + (C.ray ω).ρ s * C.e ω s) (Ioi 0)) :
    ShearedFit C.a C.ζ (fun ω => (C.ray ω).T) (fun ω => (C.ray ω).u) (fun ω => (C.ray ω).α)
      (fun ω => (C.ray ω).α₁) (fun ω => (C.ray ω).α₂) (fun ω => (C.ray ω).β)
      (fun ω => (C.ray ω).β₁) (fun ω => (C.ray ω).β₂) (fun ω => (C.ray ω).j) C.e C.p0 C.w
      C.Jm := by
  refine ⟨C.ha, fun ω => ⟨(C.ray ω).hT, (C.ray ω).hTu, (C.ray ω).hα, (C.ray ω).hα₁c,
    (C.ray ω).hα₂, (C.ray ω).hβ, (C.ray ω).hβc, (C.ray ω).hβ₁c, (C.ray ω).hβ₂,
    (C.ray ω).hαtail, (C.ray ω).hβtail, (C.ray ω).hβ₁tail,
    fun s hs => sub_pos.2 ((C.ray ω).hdet s hs), (C.ray ω).hcof, (C.ray ω).htwist,
    (C.ray ω).hjc, (C.ray ω).hj0, (C.ray ω).hjtail, C.he ω, C.hcone ω, C.fit_plus ω, hint ω⟩,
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
`Jb = ⟨b, e_θ⟩e_φ - ⟨b, e_φ⟩e_θ`, the solution of `eq:transport` for this generator with
constant `C`. -/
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

/-- **Theorem 8 for arbitrary shear at zero impact.** For a fitted sheared one-break cone
(`ShearedFit`, whose hypotheses include the continuity of the null energy `j` on the closed
interval `[0, T]` of every ray) and `p₀ ≥ 0`, the moment `𝒯⁺` converges on every ray and
`2𝓔_* = ⟨u + r_i²p₀ + ∫_0^∞ (|w|² + r²e)⟩ ≥ a∘ = ⟨r_i²⟩^{1/2}`, and equality forces `a = a∘` and
`ζ = 0` (this is the rigidity proved here for sheared cones; the full Schwarzschild rigidity
`b ≡ 0`, `u ≡ a∘`, `p₀ = C = w = 0` is the round-generator statement of
`round_generator_penrose`). Non-vacuity with genuine shear: a fitted vacuum cone
(`j = e = J_m = 0`, `w = 0`, `p₀ = 0`) whose shear jumps at the break (`β'(T⁻) ≠ 0 = β'(T⁺)`) has
`a∘² = 3/4` and `2𝓔_* = 1`, so the inequality is strict. Non-vacuity with non-constant delay: a
fitted cone (`u = 1 + cos θ/8`, the coframe `diag(α - m/4, α + m/4)`, `m = (1 - s)₊`, of
`ZeroImpactWitness`) has `u` non-constant on the sky rectangle, shear `β(0) ≠ 0` in every
direction, a current `w` that is nonzero at some sky point of `skyRect` and level `s ≥ 0`,
`ζ = -1/16` and `a∘ < 2𝓔_*`. Beyond zero impact, with every per-ray identity derived: a cone with
the sheared generator `E = diag(φ, s + u)`, `φ = s + u - μm²`, in the frame adapted to a `C²`
tangent subcritical impact field `b` (`ShearedComplete`, which proves Theorem 8 for this whole
class) solves both fitting equations (for this generator `eq:moment` gives
`M⁺ = L(div b/2 + u - c + i curl b/2) - μA_p/2`) with `b ≠ 0`, shear `μ ≠ 0` at a point of
`skyRect`, `ζ ≠ 0`, a continuous tangent `C` and a current `𝔴` that is nonzero at a point of
`skyRect` and a level `s ≥ 0`, whose current energy converges, and has
`a∘ = ⟨r_i²⟩^{1/2} < 2𝓔_* = ⟨u + ∫_0^∞ |𝔴|²⟩` (`r_i² = φ(0)u`). This cone is not vacuum: since
`tr(E''E⁻¹) = -2μ/φ` before the break, it carries the null matter `j = μ/φ ≥ 0` (positive where
`μ ≠ 0`, `s < 1`), with vanishing transverse matter `e = 0` and `p₀ = 0`. -/
theorem sheared_cone_penrose :
    (∀ (a : ℝ) (ζ : ℂ) (T u : ℝ × ℝ → ℝ) (α α₁ α₂ β β₁ β₂ : ℝ × ℝ → ℝ → ℂ)
      (j e : ℝ × ℝ → ℝ → ℝ) (p₀ : ℝ × ℝ → ℝ) (w Jm : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      ShearedFit a ζ T u α α₁ α₂ β β₁ β₂ j e p₀ w Jm → (∀ ω, 0 ≤ p₀ ω) →
      (∀ ω, IntegrableOn (fun t => ((a / (t + a) ^ 3 : ℝ) : ℂ) * α ω t) (Ioi 0)) ∧
      shearAC α β ≤ shearEnergy u α β p₀ w e ∧
      (shearEnergy u α β p₀ w e = shearAC α β → a = shearAC α β ∧ ζ = 0)) ∧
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
      (∀ ω, Cv ω ⬝ᵥ nS ω.1 ω.2 = 0) ∧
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
  refine ⟨fun a ζ T u α α₁ α₂ β β₁ β₂ j e p₀ w Jm hF hp0 => ?_, ?_, ?_, ?_⟩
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
    refine ⟨fun ω => (X ω).integrableOn_kα ha, ?_, fun heq => ?_⟩
    · rw [← hA, ← hE]
      exact C.energy_ge hp0
    · have h := C.toFittedCone.rigidity hp0 C.Cm_nonneg
        (fun ω => (C.ray ω).PicBulk_nonneg C.ha) (fun ω s _ => (C.ray ω).hj0 s)
        (show C.Estar2 = C.aC by rw [hE, hA]; exact heq)
      exact ⟨h.1.trans hA, h.2⟩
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
    have hint : ∀ ω, IntegrableOn (fun s => ‖C.w ω s‖ ^ 2 + (C.ray ω).ρ s * C.e ω s) (Ioi 0) :=
      fun ω => by
        have h := ((NullPenrose.FiniteInequality.integral_Ioi_shift_inv_pow 2 (T := 0) (u := 1)
          (by norm_num)).1).const_mul (Real.sin ω.1 ^ 2 / 64)
        refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
        show _ = ‖NullPenrose.ShearedComplete.zw ω s‖ ^ 2 + (C.ray ω).ρ s * 0
        rw [NullPenrose.ShearedComplete.zw_norm_sq, mul_zero, add_zero]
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
    refine ⟨C.ζ, _, _, _, _, _, _, _, _, _, C.w, shearedFit_of_cone C hint, ?_,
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
      C.fit_mean, hplus, fun ω => ?_, NullPenrose.ShearedComplete.ShearedWitness.witness_b_ne,
      ⟨(π / 2, 0), mE, fun hμ => ?_⟩, NullPenrose.ShearedComplete.ShearedWitness.witness_ζ_ne,
      ⟨(π / 2, 0), mE, 0, le_rfl, ?_⟩, hint, hsky, ?_⟩
    · show NullPenrose.SphereCalculus.eφ ω.1 ω.2 ⬝ᵥ NullPenrose.SphereCalculus.nVec ω.1 ω.2 = 0
      rw [dotProduct_comm]
      exact NullPenrose.SphereCalculus.nVec_dot_eφ _ _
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

/-- **The coefficient `1/3` of Theorem 1 is sharp for every `ν ≥ 0` (Section 6, eq. (64),
`sec:finish`), and the observed four-vector is monotone in `τ`.** (i) The zonal family
`r = s + (1 + εx)²`, `q = r²γ`, `w = Z - d log r`, zero matter, on its nondegenerate domain
`|ε| < 1`, `|x| ≤ 1`, `s ≥ 0` (where `r ≥ (1 - |ε|)² > 0`): focusing `r'' = 0`, the momentum
constraint `w' + θw = d(1/r)` and the transverse constraint `(r²p)' = r²(-K_q + div_q w + |w|_q²)`
hold, the angular divergences being certified by `HasDerivAt`; `r³F_{1/3} = 1 + 2ε² - 3ε²x²` on
every level; `p₀ = 0`; with `a∘ = ⟨r_i²⟩^{1/2}` and `2𝓔_τ = ⟨R̃³F_τ⟩` at the cut `s = T > 0`
(where `θ = 2/R̃`), the terminal density is integrable, `2𝓔_{1/3} > a∘` for `ε ≠ 0` (a scalar
inequality, geometric for `|ε| < 1`), and every `τ < 1/3` has `2𝓔_τ < a∘` for small `ε ≠ 0`.
(ii) With `Λ = -3ν`: on the same domain the rescaled family satisfies the momentum constraint and
`(r²p)' = r²(-K_q + div_q w + |w|_q² - 3ν)`, has `p₀ = 0` and
`R̃³(F_{1/3} + ν) = δ(1 + 2ε² - 3ε²x²) + νδ³(1 + εx)⁶`; its terminal density is integrable; and
for every `ν ≥ 0`, with `2𝓔_τ = ⟨R̃³(F_τ + ν)⟩`, every `τ < 1/3` violates `2𝓔_τ ≥ a∘ + νa∘³` for
some `δ, T > 0`, `0 < |ε| < 1`, while `τ = 1/3` satisfies it strictly for all of them. (iii) For
any sky densities with `R³|Z|² ≥ 0`, the four-vector `𝐏_τ = ½⟨(1, n)R³(F₀ + τ|Z|² + ν)⟩` moves
future-causally as `τ` increases: `𝓔_τ` and `𝓔_τ - |𝐃_τ|` are non-decreasing, and if `𝐏_{τ₁}` is
future causal, so is `𝐏_{τ₂}`, with a larger Minkowski mass. -/
theorem tau_one_third_sharpness :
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

/-- The ambient gradient `∇f(x) = (Df(x)e_i)_i`, the spherical Laplacian
`Δ_S f = div_S ∇f - 2∂_n f` of an ambient function at a sky point, the tangential gradient
`∇_S f(x) = ∇f(x) - ⟨∇f(x), x⟩x`, and the doubled uncorrected energy density
`u + νu³ - Δ_S u + |∇_S u|²/u + G²(1/u - 1/R₀)` at the last cut `r = R₀` of the cylinder of
`prop:chresolution` with first cut `r = u` and charge density `G`. -/
def gradA (f : V3 → ℝ) (x : V3) : V3 := fun i => fderiv ℝ f x (Pi.single i 1)
def lapS (f : V3 → ℝ) (θ φ : ℝ) : ℝ := divS (gradA f) θ φ - 2 * (gradA f (nS θ φ) ⬝ᵥ nS θ φ)
def tgradA (f : V3 → ℝ) (x : V3) : V3 := gradA f x - (gradA f x ⬝ᵥ x) • x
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

/-- **Section 9: the charged threshold and its finite-harmonic resolution.** (i) For
`0 ≤ q ≤ a`, the Reissner–Nordström lapse `f = 1 - a_Q/R + q²/R²` (`a_Q = a + q²/a`) vanishes at
`R = a` and its photon sphere `R_ph ∈ [3a/2, 2a]` maximizes `f/R²` on `R ≥ a`. (ii) `a_e` is the
unique `x ≥ 0` with `x² + 3νx⁴ = Q²`; `φ` attains its minimum on `[a∘, ∞)` only at
`b_* = max(a∘, a_e)`; every restart `U₂ ≥ a∘` with `a∘ ≤ Q` has
`2Q + max(0, Q - U₂)²/U₂ + νU₂³ ≥ φ(b_*)`. (iii) Theorem 17 for radial cones: every shear-free
radial Einstein–Maxwell–`Λ` cone has `𝓔_ch = (r + r²p + νr³ + r³P²)/2 ≥ m_{ν,Q}(a∘)` at every
level `T > 0`, with equality for an exact Reissner–Nordström–AdS cone (`a∘ = ν = 1`, `Q = 1/2`,
`T = 1`). (iv) Proposition 18 (`prop:chresolution`) for every `N`, by a smooth construction (its
upper bound, which uses Theorem 1, and the electrovacuum realization of Appendix A are not
stated): for `0 < Q < a₀ < R₀` and `ν ≥ 0`, a unique `a₊ ∈ (a₀, R₀)` solves
`a₊ + νa₊³ = a₀ + νa₀³ + Q²(1/a₀ - 1/R₀)`; for every `N` there are first cuts `u_δ` and charges
`G_δ`, both `C^∞` on `ℝ³`, with `0 < u_δ < R₀` and `G_δ ≥ 0` on `𝕊²`, `G_δ` supported where
`u_δ = R₀(1 - δ⁸)`, a continuous energy density, exact mean charge `⟨G_δ⟩ = Q` and exact mean
doubled energy `⟨chDensity⟩ = a₊ + νa₊³` (the radial reading) for all small `δ > 0`; their moments
against every polynomial `p` of degree `≤ N` (all spherical harmonics through degree `N`) converge
to the radial values, `⟨G_δ p⟩ → Q⟨p⟩` and `⟨chDensity p⟩ → (a₊ + νa₊³)⟨p⟩` as `δ ↓ 0` (an
asymptotic matching: the manuscript's exact matching through degree `N` is not claimed); and
`a∘(δ) = ⟨u_δ²⟩^{1/2} → a₊`. Every sky integrand here is continuous in `(θ, φ)`, hence integrable
against the compactly supported probability measure `skyProb`. -/
theorem charged_threshold_and_resolution :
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
            ∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 ∂skyProb = ap + ν * ap ^ 3) ∧
          (∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N →
            Tendsto (fun δ => ∫ ω, G δ (nS ω.1 ω.2) * MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb)
              (𝓝[>] 0) (𝓝 (Q * ∫ ω, MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb)) ∧
            Tendsto (fun δ => ∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 *
                MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb) (𝓝[>] 0)
              (𝓝 ((ap + ν * ap ^ 3) * ∫ ω, MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb))) ∧
          Tendsto (fun δ => Real.sqrt (∫ ω, u δ (nS ω.1 ω.2) ^ 2 ∂skyProb)) (𝓝[>] 0) (𝓝 ap) := by
  refine ⟨fun a q ha hq0 hqa => ?_, fun ν Q aC haC hν => ?_, fun aC Q ν T r r' p P e hC => ?_,
    ?_, fun ν Q a₀ R₀ N hν hQ hQa haR => ?_⟩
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
  · obtain ⟨ap, hap, hapeq, u, G, hev, hmom, haC⟩ :=
      NullPenrose.Characteristic.ChargedResolution.prop_chresolution_smooth_general_N hν hQ hQa
        haR N
    obtain ⟨x, -, huniq⟩ := NullPenrose.ChargedPenrose.exists_unique_aplus hν hQ hQa haR
    have hxap : ap = x := huniq ap ⟨hap, hapeq⟩
    refine ⟨ap, hap, hapeq, fun y hy hyeq => (huniq y ⟨hy, hyeq⟩).trans hxap.symm, u, G, ?_,
      hmom, haC⟩
    filter_upwards [hev] with δ h
    obtain ⟨hu, hG, hpt, hQm, hE⟩ := h
    exact ⟨hu, hG, continuous_chDensity (contDiff_infty.1 hu 2) hG.continuous
      (fun x hx => (hpt x hx).1), hpt, hQm, hE⟩

end NullPenrose.Challenge
