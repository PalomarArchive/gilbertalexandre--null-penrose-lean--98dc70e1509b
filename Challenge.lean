module

public import Mathlib

/-!
# A Penrose inequality on a single null hypersurface: flagship statements

**The problem.** The Penrose inequality bounds the area `4πa∘²` of a marginally trapped sphere by
the mass `m` seen from far away, `2m ≥ a∘`. Its proofs on spacelike data use inverse mean
curvature flow (Huisken–Ilmanen 2001) or Bray's conformal flow (2001) in the time-symmetric case,
and Jang-type reductions otherwise; on a null hypersurface the classical route (Ludvigsen–Vickers
1983, Bergqvist 1997, Sauter's shear-free vacuum calculation, Mars–Soria's monotone geodesic
foliations) needs a global foliation that reaches null infinity. The manuscript *A Penrose
inequality on a single null hypersurface* works on one expanding null cylinder between two
spherical cuts `S₀`, `S₁`, with no global foliation and arbitrary intervening shear. With
`|S₀| = 4πa∘²`, cosmological constant `-3ν ≤ 0` and the observed energy–momentum `(𝓔, 𝐃)` of `S₁`
(eq. (2), coefficient `τ = 1/3`), Theorem 1 states `𝓔 ≥ √(|𝐃|² + m_ν(a∘)²)`,
`m_ν = (a∘ + νa∘³)/2`. Its core is the identity of Theorem 8 (`thm:squares`)
`2𝓔_* - a∘ = (a - a∘)²/(2a) + (a/2)|ζ|² + ⟨r_i²p₀ + 𝒞 + 𝒢 + |M⁻|²/L⟩` with `𝒞, 𝒢 ≥ 0`. It comes
from testing the null constraints against Schwarzschild comparison rays of mass `a/2` whose impact
parameters `b(ω)` vary independently over the sky, after fitting `(a, b, ζ)` to the two equations
`eq:fit` (`⟨c⟩ = ⟨u⟩`, `M⁺ = ζ`) by Leray–Schauder continuation (Theorem 12).

**The selected statements.** (1) `comparison_rays_and_photon_sphere_delay`: global Schwarzschild
comparison rays and the two-sided photon-sphere delay of Lemma 9, with integrable coframe moments.
(2) `comparison_identity_at_nonzero_impact`: the kernel moment identity `eq:moment` at every
subcritical impact, with the break atom, and the Picone factorization. (3)
`sky_fit_apriori_and_degree_one`: the sky identity of `prop:green`, the Bochner maximum principle,
Lemma 10 at a fixed point with constants depending only on `ū` and `C_E` (from the raw `eq:crit2`
bound), the seed of Lemma 11, and the compact tangent Green operator, which inverts `div_S` with
curl-free output on every `Cᵏ` source (`k ≥ 1`) and maps `C⁰` into `C^{0,1/2}`.
(4) `leraySchauder_continuation`: the topological engine of Theorem 12. (5)
`round_generator_penrose`: Theorem 12 with no hypothesis beyond the data (a fitted triple exists
for every `C²` positive delay `u`, of any amplitude), and Theorem 8 (`2𝓔_* ≥ a∘`) for round
generators with the Schwarzschild rigidity, both for a given fit and, for `C²` data, with no fit
assumed and equality if and only if the data are Schwarzschild. (6) `sheared_cone_penrose`:
Theorem 8 for arbitrary sheared one-break coframes with matter at zero impact, with witnesses,
including a cone that is at once sheared, at nonzero impact and strictly above the bound
(`ζ ≠ 0`). (7) `tau_one_third_sharpness`: the coefficient `1/3` of Theorem 1 is sharp for every
`ν ≥ 0`, and the observed four-vector is monotone in `τ`. (8) `charged_threshold_and_resolution`:
Section 9, with the smooth construction of Proposition 18 for every `N`.

**Scope.** For round generators with `C²` delay the fitting equations are a conclusion of (5).
Elsewhere they are hypotheses (`RoundFit` in the first part of (5), `ShearedFit` in (6)), and the
witnesses show they are satisfiable, also at `b ≠ 0`. The null constraints enter (5) through the
round-generator form of the momentum constraint (the current `roundCurrent`) and (6) through the
symmetry and trace conditions `eq:parallel`, `eq:twist` on the coframe; (2) assumes neither.

**Conventions.** For `a > 0` and impact `0 ≤ d < d_c(a) = (3√3/2)a`: `f = 1 - a/R`,
`D = √(1 - fd²/R²)`, `k = a/R³`, `λ = 3ad²/(2R⁵)`; a comparison ray solves `R' = D(R)` from the
horizon `R = a`. The sky is the coordinate rectangle `[0, π] × [0, 2π]` with the normalized round
measure `skyProb = sin θ dθ dφ/(4π)` and unit normal `nS θ φ ∈ 𝕊² ⊂ ℝ³`. Every improper or sky
integral bounded or equated below comes with its integrability: proved (or implied by an
accompanying positivity and continuity statement), or an explicit hypothesis, as for the two
Picone densities of (2), the averaged quantities of Lemma 10 in (3) and the densities of the
four-vector in (7).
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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end NullPenrose.Challenge
