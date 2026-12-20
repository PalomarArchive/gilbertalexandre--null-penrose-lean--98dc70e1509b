module

public import Mathlib

/-!
# A Penrose inequality on a single null hypersurface

On a regular affine sheet, the two cuts have normalized area radius a
at the first cut and density R³(K + θp/2 + div Z + |Z|²/3 + ν) at the
second. The sixth statement gives the invariant estimate and recovers
the original constrained fields in equality. It treats arbitrary shear
in a uniformized terminal sky. The AdS proof starts from the asymptotic metric.
The Bondi clause derives the charges from smooth luminosity data.

The first five statements isolate the main steps of the proof, including
the non-zonal perturbative uniformization of Lemma 13. The final two
cover sharpness, the radial and angular Coulomb classes, and smooth
moment matching at every prescribed resolution. See the README for the
map to the paper and remaining geometric assumptions.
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
/-- Trace moment `𝒯⁺ = ½ ∫_a^∞ (k(s + e₁) + K(s + e₂)) dR/D` of the coframe `s Id + diag(e₁, e₂)`. -/
def Tcof (a d : ℝ) (e₁ e₂ : ℝ → ℝ) : ℝ :=
  1 / 2 * ∫ R in Ioi a, (a / R ^ 3 * (travel a d R + e₁ R) + Kker a d R * (travel a d R + e₂ R)) / rayD a d R

abbrev V3 := Fin 3 → ℝ
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
/-- Spherical frame of `𝕊² ⊂ ℝ³`: unit normal `n(θ, φ)` and orthonormal tangents `e_θ, e_φ`. -/
def nS (θ φ : ℝ) : V3 := ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]
def eθ (θ φ : ℝ) : V3 := ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
def eφ (_θ φ : ℝ) : V3 := ![-Real.sin φ, Real.cos φ, 0]
/-- Spherical divergence, curl and Jacobian `⟨n, Db e_θ ⨯ Db e_φ⟩` of an ambient field `b`. -/
def divS (b : V3 → V3) (θ φ : ℝ) : ℝ := fderiv ℝ b (nS θ φ) (eθ θ φ) ⬝ᵥ eθ θ φ + fderiv ℝ b (nS θ φ) (eφ θ φ) ⬝ᵥ eφ θ φ
def curlS (b : V3 → V3) (θ φ : ℝ) : ℝ := fderiv ℝ b (nS θ φ) (eθ θ φ) ⬝ᵥ eφ θ φ - fderiv ℝ b (nS θ φ) (eφ θ φ) ⬝ᵥ eθ θ φ
def detS (b : V3 → V3) (θ φ : ℝ) : ℝ := nS θ φ ⬝ᵥ (fderiv ℝ b (nS θ φ) (eθ θ φ) ⨯₃ fderiv ℝ b (nS θ φ) (eφ θ φ))
/-- Ambient divergence `tr Db(x) - ⟨Db(x) x, x⟩` and normal curl `⟨∇ × b, x⟩` at `x ∈ 𝕊²`. -/
def divA (b : V3 → V3) (x : V3) : ℝ := (∑ i, fderiv ℝ b x (Pi.single i 1) i) - fderiv ℝ b x x ⬝ᵥ x
def curlA (b : V3 → V3) (x : V3) : ℝ :=
  ![fderiv ℝ b x (Pi.single 1 1) 2 - fderiv ℝ b x (Pi.single 2 1) 1, fderiv ℝ b x (Pi.single 2 1) 0 - fderiv ℝ b x (Pi.single 0 1) 2,
    fderiv ℝ b x (Pi.single 0 1) 1 - fderiv ℝ b x (Pi.single 1 1) 0] ⬝ᵥ x
/-- The normalized round sky measure `sin θ dθ dφ/(4π)` on `[0, π] × [0, 2π]` (a probability
measure; all sky means `⟨·⟩` below are integrals against it). -/
def skyProb : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc 0 π ×ˢ Icc 0 (2 * π))).withDensity
    fun p => ENNReal.ofReal (Real.sin p.1 / (4 * π))
/-- The closed coordinate rectangle of the sky (the support of `skyProb`). -/ abbrev skyRect : Set (ℝ × ℝ) := Icc 0 π ×ˢ Icc 0 (2 * π)
/-- Tangential gradient `∇u = Du(e_θ)e_θ + Du(e_φ)e_φ` at a sky point. -/ def gradS (u : V3 → ℝ) (θ φ : ℝ) : V3 :=
  fderiv ℝ u (nS θ φ) (eθ θ φ) • eθ θ φ + fderiv ℝ u (nS θ φ) (eφ θ φ) • eφ θ φ

/-! ## 1. Schwarzschild comparison rays and the photon-sphere delay (Section 4.1, Lemma 9) -/
/-- Lemma 9 and equations (28), (33), (60)–(62). Comparison rays leave the horizon for subcritical impact. The two-sided
estimates for L and the delay include the critical regime and give uniform moments for bounded coframe perturbations. -/
theorem comparison_rays_and_photon_sphere_delay {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < 3 * Real.sqrt 3 / 2 * a) :
    ((∀ R : ℝ, a ≤ R → (1 - a / R) / R ^ 2 ≤ 4 / (27 * a ^ 2)) ∧ (1 - a / (3 * a / 2)) / (3 * a / 2) ^ 2 = 4 / (27 * a ^ 2)) ∧
    (∃ R : ℝ → ℝ, R 0 = a ∧ (∀ s, 0 ≤ s → a ≤ R s) ∧ (∀ s, 0 < s → a < R s) ∧
      (∀ s, 0 ≤ s → HasDerivAt R (rayD a d (R s)) s) ∧ Tendsto R atTop atTop) ∧
    0 < critGap a d ∧ (∀ R, a ≤ R → 0 < rayD a d R) ∧ 0 < Lker a d ∧ IntegrableOn (fun R => 1 / rayD a d R - 1) (Ioi a) ∧
    IntegrableOn (fun R => (1 - a / R) / (R ^ 2 * rayD a d R ^ 3)) (Ioi a) ∧
    IntegrableOn (fun R => (a / R ^ 3 + Kker a d R) / (Lker a d * rayD a d R)) (Ioi a) ∧
    IntegrableOn (fun R => (a / R ^ 3 + Kker a d R) / (Lker a d * rayD a d R) * travel a d R)
      (Ioi a) ∧
    IntegrableOn (fun R => Kker a d R * travel a d R / (rayD a d R * Lker a d)) (Ioi a) ∧
    (∀ R, a ≤ R → IntervalIntegrable (fun t => 1 / rayD a d t) volume a R ∧
      IntervalIntegrable (fun t => (1 - a / t) / (t ^ 2 * rayD a d t ^ 3)) volume a R) ∧
    intercept a d ≤ a ∧ a / 2 * Real.log (1 / critGap a d) ≤ travel a d (2 * a) ∧
      travel a d (2 * a) ≤ 8 * a * critLog a d ∧ Real.log (1 / critGap a d) / 2 ≤ 1 + (a - intercept a d) / a ∧
      1 + (a - intercept a d) / a ≤ 20 * critLog a d ∧
    1 / (2 * a) ≤ Lker a d ∧ Lker a d ≤ 78 / (a * critGap a d) ∧ 1 / Lker a d ≤ 43 * a * critGap a d ∧
      (critGap a d ≤ 3 / 4 → 8 / (343 * a * critGap a d) ≤ Lker a d) ∧
    ∫ R in Ioi a, (a / R ^ 3 + Kker a d R) / (Lker a d * rayD a d R) ≤ 1400 ∧
      ∫ R in Ioi a, (a / R ^ 3 + Kker a d R) / (Lker a d * rayD a d R) * travel a d R ≤ 12000 * a * critLog a d ∧
    (critGap a d ≤ 1 / 1000 → a / 32 * Real.log (1 / critGap a d) ≤ ∫ R in Ioi a, Kker a d R * travel a d R / (rayD a d R * Lker a d)) ∧
    ∀ (CE : ℝ) (e₁ e₂ : ℝ → ℝ), AEStronglyMeasurable e₁ (volume.restrict (Ioi a)) →
      AEStronglyMeasurable e₂ (volume.restrict (Ioi a)) → (∀ R, a < R → |e₁ R| ≤ CE) → (∀ R, a < R → |e₂ R| ≤ CE) →
      IntegrableOn (fun R => (a / R ^ 3 * (travel a d R + e₁ R) + Kker a d R * (travel a d R + e₂ R)) / rayD a d R) (Ioi a) ∧
      ‖((Tcof a d e₁ e₂ : ℂ) - 1) / (Lker a d : ℂ)‖ ≤
        1 / Lker a d + (6000 * a * critLog a d + 700 * CE) := by
  sorry

/-! ## 2. The comparison identity at nonzero impact (Sections 4.2–4.3) -/
/-- The moment identity at every impact includes the derivative jump at T. Both improper integrals converge. The Picone
factorization on a compact interval assumes integrability of its two quadratic densities, which can fail for singular
angular coefficients. Neither argument requires the coframe equations. -/
theorem comparison_identity_at_nonzero_impact :
    (∀ (a d T : ℝ) (R : ℝ → ℝ) (b : Fin 2 → ℝ) (A : M2) (E E₁ E₂ : ℝ → M2), 0 < a → 0 ≤ d → d < 3 * Real.sqrt 3 / 2 * a →
      (∀ s, 0 ≤ s → a ≤ R s) → (∀ s, 0 ≤ s → HasDerivAt R (rayD a d (R s)) s) →
      R 0 = a → d ^ 2 = b 0 ^ 2 + b 1 ^ 2 → 0 < T → (∀ s ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun t => E t i j) (E₁ s i j) s) →
      (∀ s ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun t => E₁ t i j) (E₂ s i j) s) → (∀ i j, ContinuousOn (fun t => E t i j) (Icc 0 T) ∧
        ContinuousOn (fun t => E₁ t i j) (Icc 0 T) ∧ ContinuousOn (fun t => E₂ t i j) (Icc 0 T)) →
      (∀ s, T ≤ s → E s = s • (1 : M2) + A) → ∀ i j : Fin 2,
      let H : ℝ → ℝ := fun s => R s * rayD a d (R s) * lker a d (R s) / Lker a d; let bb : M2 := !![b 0 * b 0, b 0 * b 1; b 1 * b 0, b 1 * b 1]
      let Λ : ℝ → M2 := fun s => (3 * a / (2 * R s ^ 5)) • ((b 0 ^ 2 + b 1 ^ 2) • (1 : M2) - (2 : ℝ) • bb)
      let kp : ℝ → ℝ := fun s => -3 * a * rayD a d (R s) / R s ^ 4
      let K : ℝ → M2 := fun s => (a / R s ^ 3 - d ^ 2 * kp s * lker a d (R s)) • (1 : M2) + (kp s * lker a d (R s)) • bb
      IntegrableOn (fun s => H s * (Λ s * E s) i j) (Ioi T) ∧ IntegrableOn (fun s => (K s * E s) i j) (Ioi 0) ∧
      (∫ s in (0:ℝ)..T, H s * (E₂ s i j + (Λ s * E s) i j)) + (∫ s in Ioi T, H s * (Λ s * E s) i j) + H T * ((1 : M2) i j - E₁ T i j) =
        1 / Lker a d * ((∫ s in Ioi (0:ℝ), (K s * E s) i j) - (1 : M2) i j) + intercept a d * (1 : M2) i j - A i j) ∧
    (∀ (a d s₀ s₁ : ℝ) (R r r₁ r₂ σ2 j ω : ℝ → ℝ) (Y Y' : ℝ → ℂ), 0 < a → 0 ≤ d → d < 3 * Real.sqrt 3 / 2 * a → s₀ ≤ s₁ →
      (∀ s ∈ Icc s₀ s₁, a ≤ R s) → (∀ s ∈ Icc s₀ s₁, HasDerivAt R (rayD a d (R s)) s) →
      (∀ s ∈ Icc s₀ s₁, HasDerivAt r (r₁ s) s) → (∀ s ∈ Icc s₀ s₁, HasDerivAt r₁ (r₂ s) s) →
      let F : ℝ → ℝ := fun s => 1 - a / R s; let G : ℝ → ℝ := fun s => R s * rayD a d (R s)
      let k : ℝ → ℝ := fun s => a / R s ^ 3; let F1 : ℝ → ℝ := fun s => k s * G s
      let G1 : ℝ → ℝ := fun s => 1 - k s * d ^ 2 / 2; let h0 : ℝ → ℝ := fun s => r s * Real.sqrt (F s)
      let h0' : ℝ → ℝ := fun s => r₁ s * Real.sqrt (F s) + r s * (F1 s / (2 * Real.sqrt (F s)))
      let δ : ℝ → ℝ := fun s => r₁ s / r s + F1 s / (2 * F s) - G1 s / G s
      let lhs : ℝ → ℝ := fun s => (Complex.normSq (Y' s - I * ω s * Y s - ((G1 s / G s : ℝ) : ℂ) * Y s) - σ2 s * Complex.normSq (Y s)) / F s
      let bulk : ℝ → ℝ := fun s => h0 s ^ 2 / F s *
            Complex.normSq ((Y' s - ((h0' s / h0 s : ℝ) : ℂ) * Y s) / (h0 s : ℂ) - I * ω s * Y s / (h0 s : ℂ)) +
          Complex.normSq (Y s) / F s * (j s + 3 / 4 * ((F1 s / F s) ^ 2 + d ^ 2 * k s ^ 2 / F s))
      let flux : ℝ → ℝ := fun s => δ s / F s * Complex.normSq (Y s)
      (∀ s ∈ Icc s₀ s₁, 0 < F s) → (∀ s ∈ Icc s₀ s₁, 0 < r s) →
        (∀ s ∈ Icc s₀ s₁, r₂ s = (-σ2 s - j s) * r s) → (∀ s ∈ Icc s₀ s₁, HasDerivAt Y (Y' s) s) →
        IntervalIntegrable lhs volume s₀ s₁ → IntervalIntegrable bulk volume s₀ s₁ →
        ∫ s in s₀..s₁, lhs s = (∫ s in s₀..s₁, bulk s) + (flux s₁ - flux s₀)) := by
  sorry

/-! ## 3. Fitting on the sky: `prop:green`, Lemma 10 and Lemma 11 (Section 5) -/
/-- The unit sphere of `E³ = EuclideanSpace ℝ (Fin 3)`, its normalized area measure `σ/(4π)` (the image of `skyProb` under
`(θ, φ) ↦ n(θ, φ)`), the spherical Green kernel `K(x, y) = ((x·y)x - y)/(1 - x·y)` (the negative tangential gradient in `x`
of the Green function `-log(1 - x·y)` of `-Δ` on `𝕊²`) and the `ℓ = 1` field `B_w(x) = -(w - (w·x)x)/2`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Sph := Metric.sphere (0 : E3) 1
def sphProb : Measure Sph := (skyProb.map fun ω => (WithLp.toLp 2 (nS ω.1 ω.2) : E3)).comap Subtype.val
def greenK (x y : E3) : E3 := (1 - WithLp.ofLp x ⬝ᵥ WithLp.ofLp y)⁻¹ • ((WithLp.ofLp x ⬝ᵥ WithLp.ofLp y) • x - y)
def greenB (w x : V3) : V3 := (-(1 / 2 : ℝ)) • (w - (w ⬝ᵥ x) • x)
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
/-- Global conformal relabeling for every positive tangential metric on the sphere. -/ def GlobalUniformization : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ q : V3 → V3 →L[ℝ] V3, ContDiff ℝ (k+5 : ℕ) q → (∀ x, x ⬝ᵥ x = 1 → ∀ u v, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 → q x u ⬝ᵥ v = q x v ⬝ᵥ u) →
    (∀ x, x ⬝ᵥ x = 1 → ∀ u, u ⬝ᵥ x = 0 → u ≠ 0 → 0 < q x u ⬝ᵥ u) →
    ∃ φ : V3 → V3, ContDiff ℝ (k+2 : ℕ) φ ∧ Set.BijOn φ {x | x ⬝ᵥ x = 1} {x | x ⬝ᵥ x = 1} ∧
      ∀ x, x ⬝ᵥ x = 1 → ∃ c : ℝ, 0 < c ∧ ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 → q (φ x) (fderiv ℝ φ x u) ⬝ᵥ fderiv ℝ φ x v = c * (u ⬝ᵥ v)
/-- Lemma 13. Non-zonal uniformization of nearby metrics in the Hölder scale. The radial extension controls derivatives
through order k. Orthogonality to the six conformal Killing fields fixes the displacement locally. -/
def ClassicalUniformization : Prop :=
    ∀ α : Ioo (0:ℝ) 1, ∀ k : ℕ,
    let μ := sphProb; let p : Sph → V3 := fun x => WithLp.ofLp (x : E3); let P (x : Sph) (u : V3) := u - (p x ⬝ᵥ u) • p x
    let R (q : E3) : Sph :=
      if h : q = 0 then
        ⟨WithLp.toLp 2 (nS 0 0), by
          rw [mem_sphere_zero_iff_norm]
          simp [EuclideanSpace.norm_eq, nS, Fin.sum_univ_three]⟩
      else ⟨‖q‖⁻¹ • q, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    let D (f : Sph → ℝ) (i : Fin 3) (x : Sph) :=
      fderiv ℝ (fun q => f (R q)) x (WithLp.toLp 2 (Pi.single i 1))
    let B := Nat.rec (motive := fun _ => ℝ → (Sph → ℝ) → Prop)
      (fun r f => (∀ x, ‖f x‖ ≤ r) ∧ ∀ x y, ‖f x - f y‖ ≤ r * ‖(x : E3) - y‖ ^ α.val)
      (fun _ b r f => b r f ∧ ContDiffOn ℝ 1 (fun q => f (R q)) {q | q ≠ 0} ∧ ∀ i, b r (D f i)) k
    let F (Y : V3 → V3) (q : V3) :=
      let R := Real.sqrt (Y q ⬝ᵥ Y q)
      Real.cos R • q + Real.sinc R • Y q
    let fits (r : ℝ) (h : Sph → V3 →L[ℝ] V3) (a : Sph → ℝ) (Y : V3 → V3) :=
      B r a ∧ (∀ x, ContDiffAt ℝ 1 Y (p x) ∧ p x ⬝ᵥ Y (p x) = 0 ∧ fderiv ℝ Y (p x) (p x) = 0) ∧
      (∀ i, B r (fun x => Y (p x) i)) ∧ (∀ i j, B r (fun x => fderiv ℝ Y (p x) (Pi.single j 1) i)) ∧
      (∀ ω w : V3, ∫ x, Y (p x) ⬝ᵥ (ω ⨯₃ p x + (w - (w ⬝ᵥ p x) • p x)) ∂μ = 0) ∧
      ∀ x u v, p x ⬝ᵥ u = 0 → p x ⬝ᵥ v = 0 → h x u ⬝ᵥ v = Real.exp (2 * a x) * (fderiv ℝ (F Y) (p x) u ⬝ᵥ fderiv ℝ (F Y) (p x) v)
    ∃ ε > 0, ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → r < ε → ∀ h : Sph → V3 →L[ℝ] V3, (∀ x, h x (p x) = 0) → (∀ x u v, h x u ⬝ᵥ v = h x v ⬝ᵥ u) →
      (∀ i j, B r (fun x => h x (Pi.single j 1) i - P x (Pi.single j 1) i)) → ∃ a : Sph → ℝ, ∃ Y : V3 → V3, fits (C * r) h a Y ∧ fits δ h a Y ∧
        (∀ x, ContDiffAt ℝ (k+1 : ℕ) (F Y) (p x)) ∧ (∃ φ : Sph ≃ₜ Sph, ∃ G : V3 → V3, ContDiff ℝ (k+1 : ℕ) G ∧
          (∀ x, p (φ x) = F Y (p x)) ∧ ∀ x, p (φ.symm x) = G (p x)) ∧
        (∀ x u v, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 → u ⨯₃ v = p x → 0 < fderiv ℝ (F Y) (p x) u ⬝ᵥ (fderiv ℝ (F Y) (p x) v ⨯₃ F Y (p x))) ∧
        ∀ b Z, fits δ h b Z → b = a ∧ ∀ x, Z (p x) = Y (p x)
/-- The sky equation and continuation estimates. ClassicalUniformization gives the non-zonal near-round chart. The identity
for divergence, curl and Jacobian leads to Bochner's maximum principle. The impact estimates of Lemma 10 use uniform
constants at a fixed point. The remaining clauses give the full continuation, the compact Green operator, its divergence and
curl, and its Hölder bound. -/
theorem sky_fit_apriori_and_degree_one : GlobalUniformization ∧ ClassicalUniformization ∧
    (∀ (a : ℝ) (b : V3 → V3), 0 < a → ContDiff ℝ 2 b → (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) →
      (∀ θ φ, b (nS θ φ) ⬝ᵥ b (nS θ φ) < (3 * Real.sqrt 3 / 2 * a) ^ 2) →
      let F : ℝ × ℝ → ℝ := fun ω => intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2))) - a - divS b ω.1 ω.2 +
          Lker a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2))) * detS b ω.1 ω.2
      Integrable F skyProb ∧ ∫ ω, F ω ∂skyProb = 0) ∧
    (∀ (b : V3 → V3) (ME : ℝ), ContDiff ℝ 2 b → (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) →
      (∀ x₀ : V3, x₀ ⬝ᵥ x₀ = 1 → (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ b x ≤ b x₀ ⬝ᵥ b x₀) →
        ∀ e₁ e₂ : V3, e₁ ⬝ᵥ e₁ = 1 → e₂ ⬝ᵥ e₂ = 1 → x₀ ⬝ᵥ e₁ = 0 → x₀ ⬝ᵥ e₂ = 0 →
        ∀ F' C' : ℝ, HasDerivAt (fun t => divA b (Real.cos t • x₀ + Real.sin t • e₁)) F' 0 →
          HasDerivAt (fun t => curlA b (Real.cos t • x₀ + Real.sin t • e₂)) C' 0 → |F'| + |C'| ≤ ME) →
      (∀ x : V3, x ⬝ᵥ x = 1 → Real.sqrt (b x ⬝ᵥ b x) ≤ 3 * ME) ∧ (ME = 0 → ∀ a ubar : ℝ,
        ∫ ω, intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2))) ∂skyProb = ubar → (∀ x : V3, x ⬝ᵥ x = 1 → b x = 0) ∧ a = ubar)) ∧
    SkyContinuation ∧
    ∃ G : C(Sph, ℝ) →L[ℝ] C(Sph, E3), IsCompactOperator G ∧ ‖G‖ ≤ 4 ∧
      (∀ (f : C(Sph, ℝ)) (x : Sph), Integrable (fun y : Sph => f y • greenK x y) sphProb ∧ G f x = ∫ y, f y • greenK x y ∂sphProb) ∧
      (∀ f x, WithLp.ofLp (G f x) ⬝ᵥ WithLp.ofLp (x : E3) = 0) ∧ (∀ (f : C(Sph, ℝ)) (x x' : Sph),
        ‖G f x - G f x'‖ ≤ 14 * ‖f‖ * Real.sqrt ‖(x : E3) - (x' : E3)‖) ∧
      (∀ (k : ℕ∞) (F : V3 → ℝ), 1 ≤ k → ContDiff ℝ k F → ∀ f : C(Sph, ℝ),
        (∀ y, f y = F (WithLp.ofLp (y : E3))) → ∃ B : V3 → V3, ContDiff ℝ k B ∧ (∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0) ∧
          (∀ x, WithLp.ofLp (G f x) = B (WithLp.ofLp (x : E3))) ∧ Integrable (fun ω => F (nS ω.1 ω.2)) skyProb ∧
          ∀ θ φ, divS B θ φ = F (nS θ φ) - ∫ ω, F (nS ω.1 ω.2) ∂skyProb ∧ curlS B θ φ = 0) ∧
      ∀ w : V3, (∀ f : C(Sph, ℝ), (∀ y, f y = w ⬝ᵥ WithLp.ofLp (y : E3)) → ∀ x, WithLp.ofLp (G f x) = greenB w (WithLp.ofLp (x : E3))) ∧
        ∀ θ φ, divS (greenB w) θ φ = w ⬝ᵥ nS θ φ ∧ curlS (greenB w) θ φ = 0 := by
  sorry

/-! ## 4. Leray–Schauder continuation (the topological engine of Theorem 12) -/
/-- Leray–Schauder continuation for a compact homotopy without boundary fixed points.
The bounded open domain is star-convex about the unique initial fixed point, where
the initial residual derivative is the identity. The planar example fails contraction. -/
theorem leraySchauder_continuation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    (∀ (O : Set X) (x₀ : X) (H : ℝ → X → X), IsOpen O → Bornology.IsBounded O → x₀ ∈ O →
      StarConvex ℝ x₀ O → ContinuousOn (uncurry H) (Icc 0 1 ×ˢ closure O) → (∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (closure O) K) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier O, H t x ≠ x) → H 0 x₀ = x₀ → (∀ x ∈ O, H 0 x = x → x = x₀) →
      HasFDerivAt (fun x => x - H 0 x) (ContinuousLinearMap.id ℝ X) x₀ → ∃ x ∈ O, H 1 x = x) ∧
    ∃ p ∈ ball (0 : ℝ × ℝ) 1, (Real.sin (3 * p.2) / 2, Real.cos (3 * p.1) / 2) = p ∧
      ¬ LipschitzWith 1 (fun q : ℝ × ℝ => (Real.sin (3 * q.2) / 2, Real.cos (3 * q.1) / 2)) := by
  sorry

/-! ## 5. Theorem 8 for round generators at an arbitrary impact field -/
/-- **A fitted round-generator triple.** `a > 0`; a `C²` impact field `b` tangent to `𝕊²` with
`|b| < d_c(a)`; a `C¹` function `u > 0` on the sky (the generators are round, `E = (s + u) Id`);
and the two fitting equations `eq:fit`: `⟨c(a, |b|)⟩ = ⟨u⟩`, and `M⁺ = ζ` on every ray, where for
round generators `M⁺ = L(a, |b|)(div b/2 + u - c(a, |b|) + i curl b/2)` (`eq:moment`). -/
def RoundFit (a : ℝ) (b : V3 → V3) (u : V3 → ℝ) (ζ : ℂ) : Prop :=
  0 < a ∧ ContDiff ℝ 2 b ∧ (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) ∧
    (∀ θ φ, b (nS θ φ) ⬝ᵥ b (nS θ φ) < (3 * Real.sqrt 3 / 2 * a) ^ 2) ∧ ContDiff ℝ 1 u ∧ (∀ θ φ, 0 < u (nS θ φ)) ∧
    ∫ ω, intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2))) ∂skyProb = ∫ ω, u (nS ω.1 ω.2) ∂skyProb ∧
    ∀ θ φ, (Lker a (Real.sqrt (b (nS θ φ) ⬝ᵥ b (nS θ φ))) : ℂ) *
      (((divS b θ φ / 2 + (u (nS θ φ) - intercept a (Real.sqrt (b (nS θ φ) ⬝ᵥ b (nS θ φ)))) :
        ℝ) : ℂ) + ((curlS b θ φ / 2 : ℝ) : ℂ) * Complex.I) = ζ
/-- The normal connection of round generators, `w(s) = (C + (u - s)∇u)/(s + u)²`: the general solution of the momentum
constraint `(r²w)' = -du` (eq. (12) with `q = (s + u)²γ`, no matter), with integration constant `C(ω)`. -/
def roundCurrent (u : V3 → ℝ) (Cv : ℝ × ℝ → V3) (ω : ℝ × ℝ) (s : ℝ) : V3 :=
  ((s + u (nS ω.1 ω.2)) ^ 2)⁻¹ • (Cv ω + (u (nS ω.1 ω.2) - s) • gradS u ω.1 ω.2)
/-- Theorem 12 and Theorem 8 for round generators. The fitting equations have a subcritical solution for every positive C²
delay. Every fit gives the bound, and equality is equivalent to the stated Schwarzschild data. -/
theorem round_generator_penrose : (∀ (a : ℝ) (b : V3 → V3) (u : V3 → ℝ) (ζ : ℂ) (Cv : ℝ × ℝ → V3) (p₀ : ℝ × ℝ → ℝ),
      RoundFit a b u ζ → Continuous Cv → (∀ ω, 0 ≤ p₀ ω) → ContinuousOn p₀ skyRect →
      let aC : ℝ := Real.sqrt (∫ ω, u (nS ω.1 ω.2) ^ 2 ∂skyProb)
      let flat : ℝ × ℝ → ℝ := fun ω => ∫ s in Ioi (0:ℝ), roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s
      let E2 : ℝ := ∫ ω, (u (nS ω.1 ω.2) + u (nS ω.1 ω.2) ^ 2 * p₀ ω + flat ω) ∂skyProb
      (∀ ω, IntegrableOn (fun s => roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s) (Ioi 0)) ∧
      Integrable (fun ω => intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2)))) skyProb ∧
      Integrable (fun ω => u (nS ω.1 ω.2) + u (nS ω.1 ω.2) ^ 2 * p₀ ω + flat ω) skyProb ∧
      Integrable (fun ω => u (nS ω.1 ω.2) ^ 2) skyProb ∧ aC ≤ E2 ∧ (E2 = aC → a = aC ∧ ζ = 0 ∧ (∀ x : V3, x ⬝ᵥ x = 1 → b x = 0) ∧
        (∀ ω : ℝ × ℝ, u (nS ω.1 ω.2) = aC) ∧ ∀ ω ∈ skyRect, p₀ ω = 0 ∧ Cv ω = 0 ∧ ∀ s, roundCurrent u Cv ω s = 0)) ∧
    (∀ (u : V3 → ℝ) (Cv : ℝ × ℝ → V3) (p₀ : ℝ × ℝ → ℝ), ContDiff ℝ 2 u →
      (∀ x : V3, x ⬝ᵥ x = 1 → 0 < u x) → Continuous Cv → (∀ ω, 0 ≤ p₀ ω) → ContinuousOn p₀ skyRect →
      let aC : ℝ := Real.sqrt (∫ ω, u (nS ω.1 ω.2) ^ 2 ∂skyProb)
      let flat : ℝ × ℝ → ℝ := fun ω => ∫ s in Ioi (0:ℝ), roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s
      let E2 : ℝ := ∫ ω, (u (nS ω.1 ω.2) + u (nS ω.1 ω.2) ^ 2 * p₀ ω + flat ω) ∂skyProb
      (∃ (a : ℝ) (b : V3 → V3), RoundFit a b u 0 ∧ (∀ θ φ, curlS b θ φ = 0) ∧
        Integrable (fun ω => intercept a (Real.sqrt (b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2)))) skyProb)
      ∧ (∀ ω, IntegrableOn (fun s => roundCurrent u Cv ω s ⬝ᵥ roundCurrent u Cv ω s) (Ioi 0)) ∧
      Integrable (fun ω => u (nS ω.1 ω.2) + u (nS ω.1 ω.2) ^ 2 * p₀ ω + flat ω) skyProb ∧
      Integrable (fun ω => u (nS ω.1 ω.2) ^ 2) skyProb ∧ aC ≤ E2 ∧ (E2 = aC ↔ (∀ ω : ℝ × ℝ, u (nS ω.1 ω.2) = aC) ∧ ∀ ω ∈ skyRect,
          p₀ ω = 0 ∧ Cv ω = 0 ∧ ∀ s, roundCurrent u Cv ω s = 0)) ∧
    ∀ (a : ℝ) (b : V3 → V3) (ζ : ℂ), RoundFit a b (fun x => 1 + x 2 / 2) ζ →
      ∃ x : V3, x ⬝ᵥ x = 1 ∧ b x ≠ 0 := by
  sorry

/-! ## 6. Theorem 8 for sheared one-break cones at zero impact, and a sheared cone at `b ≠ 0` -/
/-- `det E = |α|² - |β|² = r²` for the coframe with complex-linear part `α = E⁺` and antilinear part `β = E⁻`. -/
def shearDet (α β : ℝ × ℝ → ℝ → ℂ) (ω : ℝ × ℝ) (s : ℝ) : ℝ := Complex.normSq (α ω s) - Complex.normSq (β ω s)
/-- The area radius `a∘ = ⟨r_i²⟩^{1/2}` and the energy `2𝓔_* = ⟨u + r_i²p₀ + ∫_0^∞ (|w|² + r²e)⟩`
of `eq:flat`, with `r² = det E`. -/
def shearAC (α β : ℝ × ℝ → ℝ → ℂ) : ℝ := Real.sqrt (∫ ω, shearDet α β ω 0 ∂skyProb)
def shearEnergy (u : ℝ × ℝ → ℝ) (α β : ℝ × ℝ → ℝ → ℂ) (p₀ : ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ × ℝ → ℝ → ℝ) : ℝ :=
  ∫ ω, (u ω + shearDet α β ω 0 * p₀ ω + ∫ s in Ioi (0:ℝ), (‖w ω s‖ ^ 2 + shearDet α β ω s * e ω s)) ∂skyProb
/-- A fitted zero-impact cone with shear and matter. At the break T the trace has continuous derivative. The shear
derivative on the left can differ from its value on the affine tail. The null energy is continuous up to the break from the
left. Each ray and the sky carry explicit integrability assumptions for the initial data and the current energy. -/
def ShearedFit (a : ℝ) (ζ : ℂ) (T u : ℝ × ℝ → ℝ) (α α₁ α₂ β β₁ β₂ : ℝ × ℝ → ℝ → ℂ)
    (j e : ℝ × ℝ → ℝ → ℝ) (p₀ : ℝ × ℝ → ℝ) (w Jm : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  0 < a ∧ (∀ ω, 0 < T ω ∧ 0 < T ω + u ω ∧ (∀ s, 0 ≤ s → HasDerivAt (α ω) (α₁ ω s) s) ∧ ContinuousOn (α₁ ω) (Ici 0) ∧
    (∀ s ∈ Ioo 0 (T ω), HasDerivAt (α₁ ω) (α₂ ω s) s) ∧ (∀ s ∈ Ico 0 (T ω), HasDerivAt (β ω) (β₁ ω s) s) ∧ ContinuousOn (β ω) (Icc 0 (T ω)) ∧
    ContinuousOn (β₁ ω) (Icc 0 (T ω)) ∧ (∀ s ∈ Ioo 0 (T ω), HasDerivAt (β₁ ω) (β₂ ω s) s) ∧
    (∀ s, T ω ≤ s → α ω s = ((s + u ω : ℝ) : ℂ)) ∧ (∀ s, T ω ≤ s → β ω s = 0) ∧
    (∀ s, T ω < s → β₁ ω s = 0) ∧ (∀ s, 0 ≤ s → 0 < shearDet α β ω s) ∧ (∀ s ∈ Ioo 0 (T ω), ((starRingEnd ℂ) (α ω s) * α₁ ω s -
      (starRingEnd ℂ) (β ω s) * β₁ ω s).im = 0) ∧
    (∀ s ∈ Ioo 0 (T ω), (starRingEnd ℂ) (α ω s) * α₂ ω s - (starRingEnd ℂ) (β ω s) * β₂ ω s = ((-(j ω s * shearDet α β ω s) : ℝ) : ℂ)) ∧
    ContinuousOn (j ω) (Icc 0 (T ω)) ∧ (∀ s, 0 ≤ j ω s) ∧ (∀ s, T ω < s → j ω s = 0) ∧
    (∀ s, 0 ≤ e ω s) ∧ (∀ s, ‖Jm ω s‖ ^ 2 ≤ 4 * j ω s * e ω s) ∧ (∫ t in Ioi (0:ℝ), ((a / (t + a) ^ 3 : ℝ) : ℂ) * α ω t) - 1 = ζ ∧
    IntegrableOn (fun s => ‖w ω s‖ ^ 2 + shearDet α β ω s * e ω s) (Ioi 0)) ∧
  ∫ ω, u ω ∂skyProb = a ∧ Integrable u skyProb ∧ Integrable (fun ω => shearDet α β ω 0) skyProb ∧
  Integrable (fun ω => shearDet α β ω 0 * p₀ ω) skyProb ∧ Integrable (fun ω => ∫ s in Ioi (0:ℝ), (‖w ω s‖ ^ 2 + shearDet α β ω s * e ω s)) skyProb
/-- A positive-impact example in the frame adapted to b. The first component of the diagonal coframe is φ = s + u −
μ(1−s)₊² with μ = κ|b|². The profile moment uses the travel-time inverse. The example takes C = b on the sphere. -/
def shM (s : ℝ) : ℝ := max (1 - s) 0
def shPhi (u μ s : ℝ) : ℝ := s + u - μ * shM s ^ 2
def shAp (a y : ℝ) : ℝ := ∫ s in Ioi (0:ℝ), a / Function.invFunOn (travel a (Real.sqrt y)) (Ioi (a / 2)) s ^ 3 * shM s ^ 2
def shCur (b : V3 → V3) (u : V3 → ℝ) (κ : ℝ × ℝ → ℝ) (Cv : ℝ × ℝ → V3) (ω : ℝ × ℝ) (s : ℝ) : V3 :=
  let n := nS ω.1 ω.2; let μ := κ ω * (b n ⬝ᵥ b n); let J := (b n ⬝ᵥ eθ ω.1 ω.2) • eφ ω.1 ω.2 - (b n ⬝ᵥ eφ ω.1 ω.2) • eθ ω.1 ω.2
  (Real.sqrt (shPhi (u n) μ s * (s + u n)) * shPhi (u n) μ s)⁻¹ •
    (Cv ω + (2 * shPhi (u n) μ 0 - shPhi (u n) μ s) • gradS u ω.1 ω.2 +
      (shPhi (u n) μ s * shM s ^ 2 - 2 * ((1 - shM s ^ 3) / 3 + μ * (1 - shM s ^ 4) / 2)) •
        ((κ ω * (fderiv ℝ b n J ⬝ᵥ J) / (b n ⬝ᵥ b n)) • b n))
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
def dr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : B → F) (z : B) := fderiv ℝ f z (1,0)
def proj (x v : V3) := v - (v ⬝ᵥ x) • x
def πx (x : V3) : Lin := ContinuousLinearMap.id ℝ V3 - (LinearMap.toContinuousLinearMap
  { toFun := fun v => v ⬝ᵥ x, map_add' := fun _ _ => add_dotProduct _ _ _,
    map_smul' := fun _ _ => smul_dotProduct _ _ _ } : V3 →L[ℝ] ℝ).smulRight x
def tang (x : V3) (M : Lin) := (πx x).comp (M.comp (πx x))
def tr (x : V3) (M : Lin) : ℝ := (∑ i, M (Pi.single i 1) i) - M x ⬝ᵥ x
def adj (x : V3) (M : Lin) := tang x (tr x M • ContinuousLinearMap.id ℝ V3 - M)
/-- Area density relative to the round metric. -/ def area (q : Field) (z : B) :=
  let A := tang z.2 (q z)
  √(((tr z.2 A)^2 - tr z.2 (A.comp A))/2)
/-- Adjugate of the positive square-root coframe, connection flux and Gauss curvature. -/ def C (q : Field) (z : B) :=
  let r := area q z
  adj z.2 ((1 / √(tr z.2 (q z) + 2*r)) • tang z.2 (q z + r • ContinuousLinearMap.id ℝ V3))
def H (q : Field) (z : B) : V3 :=
  let d : V3 := fun i => tr z.2 (((fderiv ℝ (C q) z).comp
    (ContinuousLinearMap.inr ℝ ℝ V3)).flip (Pi.single i 1))
  (1 / area q z) • proj z.2 (C q z (proj z.2 d))
/-- Round divergence of an angular field. -/ def div (w : B → V3) (s : ℝ) (ω : Sky) :=
  fderiv ℝ w (s,n ω) (0,eθ ω.1 ω.2) ⬝ᵥ eθ ω.1 ω.2 +
  fderiv ℝ w (s,n ω) (0,eφ ω.1 ω.2) ⬝ᵥ eφ ω.1 ω.2
def K (q : Field) (s : ℝ) (ω : Sky) := (1 - div (H q) s ω) / area q (s,n ω)
/-- Raised connection multiplied by the area density. -/ def J (q : Field) (W : B → V3) (z : B) := (1 / area q z) • adj z.2 (q z) (W z)
/-- Angular derivative of the tangential metric in a round frame. -/ def jet (q : Field) (ω : Sky) (s : ℝ) (i : Fin 2) := block ω (fderiv ℝ (fun y => tang y (q (s,y))) (n ω) (U ω i))
/-- A family of positive two-metrics, with terminal graph and affine gauge. Only the restriction of q to tangent vectors
enters the construction. The trace condition at the graph is equivalent to θ(T)=2/R. -/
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
  normalized : ∀ ω, Matrix.trace (g (dr q) ω (T (n ω))) = 4 * R (n ω)
/-- Shape, focusing and Codazzi contractions in a round normal frame. -/ def Sheet.optics (S : Sheet) (W : B → V3) (ω : Sky) (s : ℝ) :=
  let z := (s,n ω); let A := inv₂ (g S.q ω s); let L := (1/2 : ℝ) • (A * g (dr S.q) ω s)
  let j := -(trace ((1/2 : ℝ) • (A * g (dr (dr S.q)) ω s)) - trace (L * L)) / 2; let D := jet S.q ω s
  let Γ := fun i => Matrix.of fun b c => (∑ a, A b a * (D i a c + D c a i - D a i c)) / 2
  let d := fun i => A * ((1/2 : ℝ) • jet (dr S.q) ω s i - D i * L)
  let β := fun b => (∑ i, (d i + Γ i * L - L * Γ i) i b) - trace (d b); let I := project ω (dr W z) + trace L • project ω (W z) + β
  (L, j, I)
def Sheet.Dominant (S : Sheet) (W : B → V3) (e : B → ℝ) : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (S.T (n ω)),
    let A := inv₂ (g S.q ω s); let o := S.optics W ω s
    0 ≤ o.2.1 ∧ 0 ≤ e (s,n ω) ∧ (A *ᵥ o.2.2) ⬝ᵥ o.2.2 ≤ 4 * o.2.1 * e (s,n ω)
/-- Equality in one common rest frame, expressed in the original affine levels. -/
def Sheet.Rest (S : Sheet) (W : B → V3) (e p : B → ℝ) (a ν : ℝ) : Prop :=
  ∃ v : V3, ∃ t : ℝ, v ⬝ᵥ v = 1 ∧ ∀ ω, ∀ s ∈ Icc 0 (S.T (n ω)),
    let x := n ω; let f := Real.cosh t + Real.sinh t * (v ⬝ᵥ x); let u := a / f; let r := s + u
    let b := (Real.sinh t / f) • proj x v; let o := S.optics W ω s
    g S.q ω s = r^2 • (1 : M2) ∧ o.1 = (1/r) • (1 : M2) ∧ proj x (W (s,x)) = (u/r) • b ∧
      p (s,x) = (-s + (u*s/r) * (b ⬝ᵥ b) - ν*(r^3-u^3))/r^2 ∧ o.2.1 = 0 ∧ o.2.2 = 0 ∧ e (s,x) = 0
/-- Cross-focusing equation in area-density form. -/ def Sheet.Cross (S : Sheet) (W : B → V3) (e p : B → ℝ) (ν : ℝ) : Prop :=
  ∀ s θ φ, s ∈ Ioo 0 (S.T (nS θ φ)) →
    let z := (s,nS θ φ); let r := area S.q z
    HasDerivAt (fun t => area S.q (t,nS θ φ) * p (t,nS θ φ)) (r * (-K S.q s (θ,φ) + div (J S.q W) s (θ,φ)/r + J S.q W z ⬝ᵥ W z/r + e z - 3*ν)) s
/-- Normal connection after graph tilt and normalization. -/ def Sheet.Z (S : Sheet) (W : B → V3) (x : V3) :=
  let z := (S.T x,x); let k := tgradA S.T x; let v : V3 := fun i => dr S.q z (Pi.single i 1) ⬝ᵥ k
  proj x (W z) - (1/(2*S.R x ^ 2)) • proj x v + (1/S.R x) • tgradA S.R x
def Sheet.observed (S : Sheet) (W : B → V3) (p : B → ℝ) (ν : ℝ) (ω : Sky) :=
  let x := n ω; let z := (S.T x,x); let k := tgradA S.T x; let r := S.R x
  let G := (1 - lapS (fun y => Real.log (S.R y)) ω.1 ω.2) / r^2; let P := p z + (lapS S.T ω.1 ω.2 + 2 * (k ⬝ᵥ W z) - k ⬝ᵥ k / r) / r^2
  r^3 * G + r^2 * P + r * divS (S.Z W) ω.1 ω.2 + r * (S.Z W x ⬝ᵥ S.Z W x) / 3 + ν * r^3
/-- Finite observation at the graph. The density, area radius and dipole are computed
from the level metric, angular connection and transverse expansion. -/
def Penrose : Prop :=
  ∀ (S : Sheet) (W : B → V3) (e p : B → ℝ) (ν : ℝ), ContDiff ℝ 1 W → Continuous e → Continuous p → S.Dominant W e →
    (∀ x, x ⬝ᵥ x = 1 → 0 ≤ p (0,x)) → S.Cross W e p ν → 0 ≤ ν →
    let A := fun ω => √(g S.q ω 0).det; let a := √(∫ ω, A ω ∂skyProb); let F := S.observed W p ν
    let V := fun ω => F ω • (WithLp.toLp 2 (n ω) : E3); let D := (1 / 2 : ℝ) • ∫ ω, V ω ∂skyProb; let E := (∫ ω, F ω ∂skyProb) / 2
    Integrable A skyProb ∧ 0 < a ∧ Integrable F skyProb ∧ Integrable V skyProb ∧
      ‖D‖ < E ∧ √(‖D‖^2 + ((a + ν*a^3)/2)^2) ≤ E ∧ (E = √(‖D‖^2 + ((a + ν*a^3)/2)^2) ↔ S.Rest W e p a ν)
/-- The same sheet compared at the proposed coefficient τ and at 1/3. -/ def Sharp : Prop := ∀ ν τ : ℝ, 0 ≤ ν → τ < 1/3 →
  ∃ (S : Sheet) (W : B → V3) (p : B → ℝ), ContDiff ℝ 1 W ∧ Continuous p ∧
    S.Dominant W 0 ∧ (∀ x, x ⬝ᵥ x = 1 → p (0,x) = 0) ∧ S.Cross W 0 p ν ∧ (∀ ω, ∀ s ∈ Icc 0 (S.T (n ω)), (S.optics W ω s).2 = (0,0)) ∧
    let a := √(∫ ω, √(g S.q ω 0).det ∂skyProb); let F := fun ω => S.observed W p ν ω + (τ - 1/3) * S.R (n ω) * (S.Z W (n ω) ⬝ᵥ S.Z W (n ω))
    Integrable F skyProb ∧ (∫ ω, F ω ∂skyProb) < a + ν*a^3 ∧ a + ν*a^3 < (∫ ω, S.observed W p ν ω ∂skyProb)
abbrev Event := ℝ × ℝ × V3
abbrev FGForm := Event →L[ℝ] Event →L[ℝ] ℝ
abbrev Tensor := Event → FGForm
/-- Generating coordinate vector. -/ def ℓ : Event := (1,0,0)
/-- Transverse coordinate vector. -/ def ℓ' : Event := (0,1,0)
/-- Angular lift in product coordinates. -/ def hor (x : V3) : Event := (0,0,x)
/-- Christoffel form with last index lowered. -/ def Γ (M : Tensor) (y a b c : Event) := (fderiv ℝ M y a b c + fderiv ℝ M y b a c - fderiv ℝ M y c a b)/2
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
/-- Fefferman–Graham graph and its metric and Maxwell identification with the Gaussian sheet. -/ def AdSData (L t₀ : ℝ) (φ : B → ℝ) (tt : Event → ℝ) (ta : Event → V3) (aa : Event → Matrix (Fin 3) (Fin 3) ℝ)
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
/-- Length of the initial electric and magnetic flux pair. -/ def adsQ (q : Field) (W : Tensor) : ℝ := √((∫ w, √(g q w 0).det * W (0,0,n w) ℓ ℓ' ∂skyProb)^2 + (∫ w, W (0,0,n w) (hor (U w 0)) (hor (U w 1)) ∂skyProb)^2)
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
/-- Angular contraction with the generating null vector. -/ def radiation (F : Tensor) (z : B) : V3 := proj z.2 (fun i => F (z.1,0,z.2) ℓ (hor (Pi.single i 1)))
/-- Angular two-form in the oriented unit area element. -/ def polar (F : Tensor) (z : B) := let T (i j : Fin 3) := F (z.1,0,z.2) (hor (Pi.single i 1)) (hor (Pi.single j 1))
  ![T 1 2,T 2 0,T 0 1] ⬝ᵥ z.2
/-- Flux per luminosity area on a tilted section. -/ def density (F : Tensor) (C : V3 → ℝ) (x : V3) := (polar F (C x,x) + fderiv ℝ C x (radiation F (C x,x) ⨯₃ x))/C x^2
/-- Integral of the tilted flux over the initial sky. -/ def chargeOf (μ : Measure Sph) (C : V3 → ℝ) (F : Tensor) := ∫ x : Sph, let y := WithLp.ofLp (x:E3)
  C y^2*density F C y ∂μ
open scoped ContDiff in
/-- Skew field with the exterior closure law and a smooth inverse-radius radiation profile. -/ def Maxwell (a : ℝ) (F : Tensor) := ContDiff ℝ ∞ F ∧ (∀ y u v, F y u v = - F y v u) ∧
  (∀ r > a, ∀ x : Sph, let y := WithLp.ofLp (x:E3); let D := fderiv ℝ F (r,0,y)
    ∀ u v z : Event, u.2.2 ⬝ᵥ y = 0 → v.2.2 ⬝ᵥ y = 0 → z.2.2 ⬝ᵥ y = 0 → D u v z + D v z u + D z u v = 0) ∧
  ∃ f : B → V3, ContDiff ℝ ∞ f ∧ ∀ᶠ r : ℝ in atTop, ∀ y, radiation F (r,y) = (r⁻¹)^1 • f (r⁻¹,y)
/-- Rest-frame pullback of the exterior metric and Koszul connection on the affine cuts. -/
def ExteriorMatch (θ a : ℝ) (h : Fin 3 → Fin 3 → B → ℝ) (w : Fin 3 → B → ℝ)
    (κ : ℝ → V3 → ℝ) (C : V3 → ℝ) (Q : ℝ × E3) (J₀ : Fin 3 → B → ℝ) (j e₀ : B → ℝ)
    (fields : Option (Tensor × Tensor)) : Prop :=
  let f (z : ℝ) := (1-z)*(1-θ^2*z); let H (p : B) (i j : Fin 3) := h i j p - ((if i=j then 1 else 0) - p.2 i*p.2 j)
  let L (p : B) (u : V3) : V3 := fun i => (fun k => H p k i) ⬝ᵥ u
  let A (r : ℝ) (x u : V3) := let D := dr (fun p => L p u) (r,x)
    r⁻¹ • u + (1/2:ℝ) • (D - (L (r,x) D - (∑ i, L (r,x) (Pi.single i 1) i) • D))
  ∃ (v : V3) (t : ℝ) (b : V3 → V3) (φ : V3 → ℝ),
    let V : E3 := WithLp.toLp 2 v
    v ⬝ᵥ v = 1 ∧ Q.2 + ((Real.cosh t-1)*inner ℝ V Q.2 + Real.sinh t*Q.1) • V = 0 ∧ 0 < a ∧
    ContDiff ℝ 2 b ∧ (∀ y : V3, y ⬝ᵥ y = 1 → b y ⬝ᵥ y = 0) ∧ (∀ ω : Sky, b (n ω) ⬝ᵥ b (n ω) < a^2 / sSup ((fun z => z^2*f z) '' Icc 0 1)) ∧
    ContDiff ℝ 3 φ ∧ (∀ y : V3, y ⬝ᵥ y = 1 → ∀ u, y ⬝ᵥ u = 0 → fderiv ℝ φ y u = b y ⬝ᵥ u) ∧
    let G (s : ℝ) (x : V3) : Event := let y := b x ⬝ᵥ b x
      let r := invFun (fun R => ∫ u in a..max (20*a/21) R, 1 / √(1-y*f (a/u)/u^2)) s
      let σ (z : ℝ) := √(1-(y/a^2)*(z^2*f z)); let J := (∫ z in (0:ℝ)..a/r, 1/σ z)/a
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
      let e (i : Fin 2) : V3 := fun k => Λ (Pi.single k 1) ⬝ᵥ E i; let T (s : ℝ) (i : Fin 2) := fderiv ℝ (G s) y (E i)
      let g (s : ℝ) (u v : Event) := let r := (G s y).2.1
        (-f (a/r))*u.1*v.1 - u.1*v.2.1 - u.2.1*v.1 + r^2*(u.2.2 ⬝ᵥ v.2.2)
      let P (s : ℝ) (i : Fin 2) := -g s ℓ (T s i); let M (s : ℝ) : M2 := Matrix.of fun i j => g s (T s i) (T s j)
      ∀ s ≥ 0, let r := R s x/F t x; let l := (d/F t x) • proj x v
        let a' := r • (-l + (R s x)⁻¹ • tgradA (R s) x)
        let W (i : Fin 2) := let u := e i
          F t x*((fun k => w k (r,x)) ⬝ᵥ u + κ r x*(a' ⬝ᵥ u) - (a' ⬝ᵥ A r x u) - (l ⬝ᵥ u) - fderiv ℝ (fun z => Real.log (N z (R s z))) x u)
        M s = Matrix.of (fun i j => R s x ^ 2 * ((e j-(x ⬝ᵥ e j) • x+L (r,x) (e j)) ⬝ᵥ e i)) ∧
        (0 < s → ∃ V : Fin 2 → ℝ, M s *ᵥ V = P s ∧ ∀ i, HasDerivAt (fun u => -P u i + (M u *ᵥ V) i) (-2*W i) s) ∧
        (0 < s → ∀ W U : Tensor, fields = some (W,U) →
          let Z := deriv (fun t => G t y) s; let R' := (G s y).2.1
          let ℱ (u v : Event) := θ*a/R'^2*(u.2.1*v.1-u.1*v.2.1); let α (i : Fin 2) := ℱ Z (T s i)
          let ρ := √(M s).det; let E' (A : Tensor) := density A (fun z => R s z/F t z) x
          let B' := -l + (R s x)⁻¹ • tgradA (R s) x; let k := B' - (L (r,x) B' - (∑ i, L (r,x) (Pi.single i 1) i) • B')
          let q := F t x * N x (R s x); let β (i : Fin 2) := F t x*((q⁻¹ • radiation U (r,x)) ⬝ᵥ e i)
          ∃ V d : Fin 2 → ℝ, M s *ᵥ V = P s ∧ M s *ᵥ d = α ∧ β = ρ • ![-d 1,d 0] ∧
            E' U = ℱ Z ℓ + (V ⬝ᵥ α) ∧ E' W = ℱ (T s 0) (T s 1)/ρ ∧ j (r,x)/q^2 = (θ*a*√(b y ⬝ᵥ b y)/R'^3)^2 ∧
            e₀ (r,x)+(k ⬝ᵥ (fun i => J₀ i (r,x)))/r + j (r,x)*(k ⬝ᵥ B') = (E' U)^2+(E' W)^2)
/-- Dominant cone after subtracting both Maxwell contributions. -/ def Residual (a : ℝ) (h : Fin 3 → Fin 3 → B → ℝ) (J : Fin 3 → B → ℝ) (j e : B → ℝ) (W U : Tensor) :=
  ∀ r > a, ∀ x : Sph, let y := WithLp.ofLp (x:E3); let z := (r,y)
    let H (i k : Fin 3) := h i k z - ((if i=k then 1 else 0) - y i*y k)
    let L (v : V3) : V3 := fun i => (fun k => H k i) ⬝ᵥ v; let B (v : V3) := v - (L v - (∑ i, L (Pi.single i 1) i) • v)
    let u := radiation U z; let w := radiation W z; let p := polar U z/r^2; let b := polar W z/r^2
    let I := j z - (B u ⬝ᵥ u)/r^2; let K := e z - (p^2+b^2); let V := (fun i => J i z) - (2:ℝ) • (p • w - b • u)
    u ⨯₃ y = B w ∧ w ⨯₃ y = -(B u) ∧ 0 ≤ I ∧ 0 ≤ K ∧ B V ⬝ᵥ V ≤ 4*r^2*(I*K)
open scoped ContDiff in
/-- Intrinsic luminosity equations, graph inequality, conformal skies, rigidity and Bondi–Sachs limits. -/ def Bondi : Prop :=
  ∀ (h : Fin 3 → Fin 3 → B → ℝ) (w J : Fin 3 → B → ℝ) (p j e : B → ℝ) (C : V3 → ℝ) (a : ℝ),
    0 < a → (∀ i k, ContDiff ℝ ∞ (h i k)) → (∀ i, ContDiff ℝ ∞ (w i)) →
    (∀ i, ContDiff ℝ ∞ (J i)) → ContDiff ℝ ∞ p → ContDiff ℝ ∞ j → ContDiff ℝ ∞ e → ContDiff ℝ 4 C → (∀ y, 0 < C y) →
    let I := Fin 3; let T := I → I → V3 → ℝ; let n (x : Sph) := WithLp.ofLp (x : E3)
    let E (y : V3) (i : I) := (Pi.single i 1 : V3) - (y ⬝ᵥ (Pi.single i 1 : V3)) • y
    let D (i : I) (f : V3 → ℝ) y := fderiv ℝ f y (E y i); let g (i k : I) (y : V3) := (if i = k then 1 else 0) - y i * y k
    let H (r : ℝ) (i k : I) (y : V3) := h i k (r,y) - g i k y; let z (b : B) := b.1^2 * p b + b.1
    let profile (k : ℕ) (f : B → ℝ) := ∃ u : B → ℝ, ContDiff ℝ ∞ u ∧ ∀ᶠ r : ℝ in atTop, ∀ y, f (r,y) = (r⁻¹)^k * u (r⁻¹,y)
    (∀ i k, profile 1 (fun b => H b.1 i k b.2)) → (∀ i, profile 1 (w i)) → profile 4 j → profile 4 e → profile 0 z →
    let A (r : ℝ) (i k : I) y := (if i = k then 1 else 0) + ((∑ l, H r l l y) * g i k y - H r i k y)
    let B₁ (L : T) (l i k : I) y := D l (L i k) y + y i * L l k y + y k * L i l y
    let Γ (r : ℝ) (l i k : I) y := ∑ b, A r l b y * ((B₁ (H r) i k b y + B₁ (H r) k i b y - B₁ (H r) b i k y) / 2)
    let B₂ (r : ℝ) (l b i k : I) y := D l (Γ r b i k) y + y b * Γ r l i k y + y i * Γ r b l k y + y k * Γ r b i l y
    let K (r : ℝ) (y : V3) := (∑ i, ∑ k, A r i k y * (g i k y + ∑ l, (B₂ r l l i k y - B₂ r k l i l y + ∑ b,
        (Γ r l l b y * Γ r b i k y - Γ r l k b y * Γ r b i l y)))) / 2
    let S (r : ℝ) (i k : I) (y : V3) := ∑ l, A r l i y * dr (h k l) (r,y)
    let κ (r : ℝ) (y : V3) := r/2 * ((∑ i, ∑ k, (S r i k y/2) * (S r k i y/2)) + 2*j (r,y))
    let L (r : ℝ) (k : I) (y : V3) := ∑ i, (B₁ (S r) i i k y + ∑ b, (Γ r i i b y * S r b k y - Γ r b i k y * S r i b y)) / 2
    let up (f : I → B → ℝ) (r : ℝ) (i : I) (y : V3) := ∑ k, A r i k y * f k (r,y)
    let sq (f : I → B → ℝ) (r : ℝ) (y : V3) := ∑ i, f i (r,y) * up f r i y
    let divW (r : ℝ) (y : V3) := ∑ i, (D i (up w r i) y + y i * up w r i y + ∑ k, Γ r i i k y * up w r k y)
    (∀ r > a, ∀ x : Sph, let y := n x; let b := (r,y)
      (∀ i k, h i k b = h k i b) ∧ (∀ k, ∑ i, y i * h i k b = 0) ∧ (∑ i, ∑ k, (h i i b * h k k b - h i k b * h i k b)) = 2 ∧
      ∑ i, y i * w i b = 0 ∧ ∑ i, y i * J i b = 0 ∧ 0 ≤ j b ∧ 0 ≤ e b ∧ sq J r y ≤ 4*r^2*(j b * e b)) →
    (∀ r > a, ∀ x : Sph, ∀ i, let y := n x
      2*r*w i (r,y) + r^2*dr (w i) (r,y) = r^2*(-L r i y + D i (κ r) y + J i (r,y))) →
    (∀ r > a, ∀ x : Sph, let y := n x
      dr z (r,y) + κ r y * z (r,y) = 1 - K r y + divW r y + sq w r y + r * κ r y + r^2 * e (r,y)) →
    let d := tgradA (fun y => Real.log (C y)); let v (y : V3) (i : I) := d y i - ((∑ k, H (C y) k i y * d y k) - (∑ k, H (C y) k k y) * d y i)
    let pressure (y : V3) := let r := C y
      p (r,y) + (∑ i, fderiv ℝ v y (E y i) i)/r + 2*((fun i => w i (r,y)) ⬝ᵥ v y)/r + κ r y * (d y ⬝ᵥ v y)
    (∀ x, a < C (n x)) → (∀ x, 0 ≤ pressure (n x)) →
    let M (ρ : Sph → ℝ) (F : Sph → E3) (f : Sph → ℝ) := ((∫ x, ρ x * f x ∂sphProb)/2, (2:ℝ)⁻¹ • ∫ x, (ρ x * f x) • F x ∂sphProb)
    let N := M (fun _ => 1) (fun x => (x : E3)); let P (r : ℝ) := N (fun x => z (r,n x)); let R := √(∫ x, C (n x)^2 ∂sphProb)
    (∀ r, Integrable (fun x => z (r,n x)) sphProb ∧ Integrable (fun x => z (r,n x) • (x:E3)) sphProb) ∧
    IntegrableOn (deriv P) (Ioi a) ∧ ∃ Q : ℝ × E3, Tendsto P atTop (𝓝 Q) ∧
    ‖Q.2‖ < Q.1 ∧ √(‖Q.2‖^2 + (R/2)^2) ≤ Q.1 ∧ (Q.1 = √(‖Q.2‖^2 + (R/2)^2) ↔ (∀ x, pressure (n x) = 0) ∧
      (∀ x, ∀ r ≥ C (n x), j (r,n x) = 0 ∧ e (r,n x) = 0 ∧ ∀ i, J i (r,n x) = 0) ∧ ExteriorMatch 0 R h w κ C Q J j e none) ∧
    (∀ W U, Maxwell a W → Maxwell a U → Residual a h J j e W U →
      let good (T : Tensor) := Integrable (fun x => C (n x)^2*density T C (n x)) sphProb
      good W ∧ good U ∧ let q := √((chargeOf sphProb C U)^2+(chargeOf sphProb C W)^2); let b := max R q
      let L := √(‖Q.2‖^2 + ((b+q^2/b)/2)^2)
      L ≤ Q.1 ∧ (Q.1 = L ↔ (∀ x, pressure (n x) = 0) ∧ ∃ c k θ : ℝ, c^2+k^2 = 1 ∧ θ ∈ Icc 0 1 ∧ θ*R = q ∧
        let U' : Tensor := fun y => c • U y + k • W y; let W' : Tensor := fun y => c • W y + (-k) • U y
        chargeOf sphProb C U' = q ∧ chargeOf sphProb C W' = 0 ∧ ExteriorMatch θ R h w κ C Q J j e (some (W',U'))) ∧ (R < q → L < Q.1)) ∧
    (∀ (q V : B → ℝ) (U : I → B → ℝ), ContDiff ℝ ∞ q → ContDiff ℝ ∞ V → (∀ i, ContDiff ℝ ∞ (U i)) →
      (∀ r > a, ∀ x : Sph, let y := n x; let b := (r,y)
        ∑ i, y i * U i b = 0 ∧ dr q b = κ r y * q b ∧ (∀ i, r^2 * (∑ k, h k i b * dr (U k) b) = 2*q b*w i b - D i (fun t => q (r,t)) y) ∧
        q b * p b = (∑ i, D i (fun t => U i (r,t)) y) - V b/r^2) →
      Tendsto (fun r => ∫ x, ‖q (r,n x)-1‖ ∂sphProb) atTop (𝓝 0) →
      Tendsto (fun r => ∫ x, ‖(WithLp.toLp 2 (fun i => U i (r,n x)) : E3)‖ ∂sphProb) atTop (𝓝 0) →
      (∀ r, Integrable (fun x => r - V (r,n x)) sphProb ∧ Integrable (fun x => (r - V (r,n x)) • (x:E3)) sphProb) ∧
      Tendsto (fun r => N (fun x => r - V (r,n x))) atTop (𝓝 Q) ∧ ∀ m : Sph → ℝ, Integrable m sphProb →
        Tendsto (fun r => ∫ x, ‖(r - V (r,n x))/2 - m x‖ ∂sphProb) atTop (𝓝 0) → Q = (∫ x, m x ∂sphProb, ∫ x, m x • (x:E3) ∂sphProb)) ∧
    ∃ (ρ : ℝ → Sph → ℝ) (F : ℝ → V3 → V3) (b : ℝ → ℝ),
      let Z (τ r : ℝ) (x : Sph) := let y := n x
        z (r,y) + r * (K r y - 1 + divW r y + τ * sq w r y)
      let Y (r : ℝ) (x : Sph) := (WithLp.toLp 2 (F r (n x)) : E3)
      Tendsto (fun r => √r * b r) atTop (𝓝 0) ∧ (∀ᶠ r in atTop, (∀ x, |ρ r x - 1| ≤ b r) ∧
        (∀ i x, |F r (n x) i - n x i| ≤ b r ∧ ∀ k, |D k (fun y => F r y i - y i) (n x)| ≤ b r) ∧
        (∀ x, 0 < ρ r x) ∧ (∀ x, ContDiffAt ℝ 1 (F r) (n x)) ∧ (∃ φ : Sph ≃ₜ Sph, ∃ G : V3 → V3, ContDiff ℝ 1 G ∧
          (∀ x, n (φ x) = F r (n x)) ∧ ∀ x, n (φ.symm x) = G (n x)) ∧
        (∀ x u v, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 → u ⨯₃ v = n x → 0 < fderiv ℝ (F r) (n x) u ⬝ᵥ (fderiv ℝ (F r) (n x) v ⨯₃ F r (n x))) ∧
        (∀ x u v, n x ⬝ᵥ u = 0 → n x ⬝ᵥ v = 0 →
          (∑ i, (∑ k, h k i (r,n x) * u k) * v i) = ρ r x ^ 2 * (fderiv ℝ (F r) (n x) u ⬝ᵥ fderiv ℝ (F r) (n x) v)) ∧
        ∀ τ, Integrable (fun x => ρ r x * Z τ r x) sphProb ∧ Integrable (fun x => (ρ r x * Z τ r x) • Y r x) sphProb) ∧
      ∀ τ, Tendsto (fun r => M (ρ r) (Y r) (Z τ r)) atTop (𝓝 Q)
end FiniteCut
/-- The finite theorem for arbitrary shear, including equality in one rest frame. The asymptotic clauses cover transported
AdS graphs and smooth Bondi fields. The fitted examples include a vacuum break, a nonconstant delay and an
explicit positive-impact shear profile. -/
theorem sheared_cone_penrose :
    FiniteCut.Penrose ∧ FiniteCut.AdS ∧ FiniteCut.Bondi ∧ (∀ (a : ℝ) (ζ : ℂ) (T u : ℝ × ℝ → ℝ) (α α₁ α₂ β β₁ β₂ : ℝ × ℝ → ℝ → ℂ)
      (j e : ℝ × ℝ → ℝ → ℝ) (p₀ : ℝ × ℝ → ℝ) (w Jm : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      ShearedFit a ζ T u α α₁ α₂ β β₁ β₂ j e p₀ w Jm → (∀ ω, 0 ≤ p₀ ω) →
      (∀ ω, IntegrableOn (fun t => ((a / (t + a) ^ 3 : ℝ) : ℂ) * α ω t) (Ioi 0)) ∧ shearAC α β ≤ shearEnergy u α β p₀ w e ∧
      (shearEnergy u α β p₀ w e = shearAC α β ↔ a = shearAC α β ∧ ζ = 0 ∧ ∀ᵐ ω ∂skyProb, p₀ ω = 0 ∧ u ω = a ∧
          (∀ s, 0 ≤ s → α ω s = ((s + a : ℝ) : ℂ) ∧ β ω s = 0 ∧ j ω s = 0) ∧
          ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), w ω s = 0 ∧ e ω s = 0 ∧ Jm ω s = 0)) ∧
    (∃ (ζ : ℂ) (T u : ℝ × ℝ → ℝ) (α α₁ α₂ β β₁ β₂ : ℝ × ℝ → ℝ → ℂ) (j e : ℝ × ℝ → ℝ → ℝ) (Jm : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      ShearedFit 1 ζ T u α α₁ α₂ β β₁ β₂ j e (fun _ => 0) (fun _ _ => 0) Jm ∧ (∀ ω, β₁ ω (T ω) ≠ 0) ∧ (∀ ω s, j ω s = 0 ∧ e ω s = 0 ∧ Jm ω s = 0) ∧
      shearAC α β ^ 2 = 3 / 4 ∧ shearEnergy u α β (fun _ => 0) (fun _ _ => 0) e = 1 ∧ shearAC α β < shearEnergy u α β (fun _ => 0) (fun _ _ => 0) e) ∧
    (∃ (ζ : ℂ) (T u : ℝ × ℝ → ℝ) (α α₁ α₂ β β₁ β₂ : ℝ × ℝ → ℝ → ℂ) (j : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      ShearedFit 1 ζ T u α α₁ α₂ β β₁ β₂ j (fun _ _ => 0) (fun _ => 0) w (fun _ _ => 0) ∧
      ζ = -1 / 16 ∧ (∃ ω ∈ skyRect, ∃ ω' ∈ skyRect, u ω ≠ u ω') ∧ (∀ ω, β ω 0 ≠ 0) ∧
      (∃ ω ∈ skyRect, ∃ s : ℝ, 0 ≤ s ∧ w ω s ≠ 0) ∧ shearAC α β < shearEnergy u α β (fun _ => 0) w (fun _ _ => 0)) ∧
    ∃ (a : ℝ) (b : V3 → V3) (u : V3 → ℝ) (κ : ℝ × ℝ → ℝ) (Cv : ℝ × ℝ → V3) (ζ : ℂ),
      let y : ℝ × ℝ → ℝ := fun ω => b (nS ω.1 ω.2) ⬝ᵥ b (nS ω.1 ω.2); let un : ℝ × ℝ → ℝ := fun ω => u (nS ω.1 ω.2)
      let flat : ℝ × ℝ → ℝ := fun ω => ∫ s in Ioi (0:ℝ), shCur b u κ Cv ω s ⬝ᵥ shCur b u κ Cv ω s
      0 < a ∧ ContDiff ℝ 2 b ∧ (∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) ∧ (∀ ω, y ω < (3 * Real.sqrt 3 / 2 * a) ^ 2) ∧ ContDiff ℝ 1 u ∧ (∀ ω, 0 < un ω) ∧
      (∀ ω, 0 ≤ κ ω * y ω ∧ κ ω * y ω ≤ un ω / 2) ∧ Continuous Cv ∧ (∀ ω, Cv ω ⬝ᵥ nS ω.1 ω.2 = 0) ∧ (∀ ω, Cv ω = b (nS ω.1 ω.2)) ∧
      (∃ F : ℝ → V3 → V3, (∀ s, 0 ≤ s → ContinuousOn (F s) {x | x ⬝ᵥ x = 1}) ∧
        (∀ s x, x ⬝ᵥ x = 1 → F s x ⬝ᵥ x = 0) ∧ (∀ s ω, shCur b u κ Cv ω s = F s (nS ω.1 ω.2))) ∧
      ∫ ω, intercept a (Real.sqrt (y ω)) ∂skyProb = ∫ ω, un ω ∂skyProb ∧ (∀ ω, (Lker a (Real.sqrt (y ω)) : ℂ) * (((divS b ω.1 ω.2 / 2 +
          (un ω - intercept a (Real.sqrt (y ω))) : ℝ) : ℂ) + ((curlS b ω.1 ω.2 / 2 : ℝ) : ℂ) * I) -
        ((κ ω * y ω * shAp a (y ω) / 2 : ℝ) : ℂ) = ζ) ∧
      (∀ ω, IntegrableOn (fun s => a / Function.invFunOn (travel a (Real.sqrt (y ω)))
        (Ioi (a / 2)) s ^ 3 * shM s ^ 2) (Ioi 0)) ∧
      (∃ x : V3, x ⬝ᵥ x = 1 ∧ b x ≠ 0) ∧ (∃ ω ∈ skyRect, κ ω * y ω ≠ 0) ∧ ζ ≠ 0 ∧ (∃ ω ∈ skyRect, ∃ s : ℝ, 0 ≤ s ∧ shCur b u κ Cv ω s ≠ 0) ∧
      (∀ ω, IntegrableOn (fun s => shCur b u κ Cv ω s ⬝ᵥ shCur b u κ Cv ω s) (Ioi 0)) ∧
      Integrable (fun ω => un ω + flat ω) skyProb ∧ Real.sqrt (∫ ω, shPhi (un ω) (κ ω * y ω) 0 * un ω ∂skyProb) <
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
  3 * ε * (-2 * x * (1 + ε * x) ^ 3 / (s + (1 + ε * x) ^ 2) ^ 2 + 3 * ε * (1 - x ^ 2) * (1 + ε * x) ^ 2 / (s + (1 + ε * x) ^ 2) ^ 2 -
    4 * ε * (1 - x ^ 2) * (1 + ε * x) ^ 4 / (s + (1 + ε * x) ^ 2) ^ 3)
def sixLap (ε s x : ℝ) : ℝ :=
  2 * ε * (-2 * x * (1 + ε * x) / (s + (1 + ε * x) ^ 2) + ε * (1 - x ^ 2) / (s + (1 + ε * x) ^ 2) -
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
  (sixP ε x - sixR ε s x - sixR ε s x * sixDivW ε s x - sixR ε s x * sixZsq ε s x / 3) / sixR ε s x ^ 2
def sixF (τ ε s x : ℝ) : ℝ :=
  sixK ε s x + (2 / sixR ε s x) * sixp ε s x / 2 + sixDivZ ε s x / sixR ε s x ^ 2 + τ * sixZsq ε s x / sixR ε s x ^ 2
/-- The rescaled cosmological family (`sec:finish`) at scale `δ > 0` with `Λ = -3ν`: `r_δ = s + δ(1 + εx)² = δ r(s/δ)`, the
one-forms and angular quantities of the family above evaluated at `s/δ`, the curvature `K_q = (1 - Δ_γ log r_δ)/r_δ²`, the
transverse expansion `p_δ = p(s/δ)/δ - ν(r_δ³ - r_δ(0)³)/r_δ²` (integrated from `p₀ = 0`) and the doubled terminal density
`R̃³(F_τ + ν)`. -/
def cosR (δ ε s x : ℝ) : ℝ := s + δ * (1 + ε * x) ^ 2
def cosK (δ ε s x : ℝ) : ℝ := (1 - sixLap ε (s / δ) x) / cosR δ ε s x ^ 2
def cosp (ν δ ε s x : ℝ) : ℝ := sixp ε (s / δ) x / δ - ν * (cosR δ ε s x ^ 3 - cosR δ ε 0 x ^ 3) / cosR δ ε s x ^ 2
def cosDens (τ ν δ ε T x : ℝ) : ℝ :=
  cosR δ ε T x ^ 3 * (cosK δ ε T x + (2 / cosR δ ε T x) * cosp ν δ ε T x / 2 +
    sixDivZ ε (T / δ) x / cosR δ ε T x ^ 2 + τ * sixZsq ε (T / δ) x / cosR δ ε T x ^ 2 + ν)
/-- Sharpness of the coefficient 1/3 in Theorem 1. The deformed cuts give counterexamples for every smaller coefficient,
including at Λ < 0. Increasing the coefficient adds a future causal vector to the observed four-momentum. -/
theorem tau_one_third_sharpness : FiniteCut.Sharp ∧ (∀ ε s x : ℝ, |ε| < 1 → |x| ≤ 1 → 0 ≤ s → HasDerivAt (fun s => sixR ε s x) 1 s ∧
      HasDerivAt (fun x => (1 - x ^ 2) * sixZ ε s x) (sixDivZ ε s x) x ∧ HasDerivAt (fun x => Real.log (sixR ε s x)) (sixDlogR ε s x) x ∧
      HasDerivAt (fun x => (1 - x ^ 2) * sixDlogR ε s x) (sixLap ε s x) x ∧ HasDerivAt (fun x => (1 - x ^ 2) * sixW ε s x) (sixDivW ε s x) x ∧
      HasDerivAt (fun x => 1 / sixR ε s x) (-(2 * ε * (1 + ε * x)) / sixR ε s x ^ 2) x ∧ HasDerivAt (fun s => sixW ε s x)
        (-(2 / sixR ε s x) * sixW ε s x + -(2 * ε * (1 + ε * x)) / sixR ε s x ^ 2) s ∧
      HasDerivAt (fun s => sixR ε s x ^ 2 * sixp ε s x) (sixR ε s x ^ 2 * (-sixK ε s x + sixDivW ε s x / sixR ε s x ^ 2 +
          sixWsq ε s x / sixR ε s x ^ 2)) s ∧
      sixR ε s x ^ 3 * sixF (1 / 3) ε s x = sixP ε x) ∧
    (∀ ε x : ℝ, |ε| < 1 → |x| ≤ 1 → sixp ε 0 x = 0) ∧ (∀ τ ε T : ℝ, 0 < T →
      IntervalIntegrable (fun x => sixR ε T x ^ 3 * sixF τ ε T x) volume (-1) 1) ∧
    (∀ ε T : ℝ, 0 < T → ε ≠ 0 → Real.sqrt (zonalAvg fun x => sixR ε 0 x ^ 2) < zonalAvg fun x => sixR ε T x ^ 3 * sixF (1 / 3) ε T x) ∧
    (∀ τ T : ℝ, τ < 1 / 3 → 0 < T → ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ → (zonalAvg fun x => sixR ε T x ^ 3 * sixF τ ε T x) <
        Real.sqrt (zonalAvg fun x => sixR ε 0 x ^ 2)) ∧
    (∀ ν δ ε s x : ℝ, 0 < δ → |ε| < 1 → |x| ≤ 1 → 0 ≤ s → HasDerivAt (fun x => 1 / cosR δ ε s x) (-(2 * δ * ε * (1 + ε * x)) / cosR δ ε s x ^ 2) x ∧
      HasDerivAt (fun s => sixW ε (s / δ) x) (-(2 / cosR δ ε s x) * sixW ε (s / δ) x + -(2 * δ * ε * (1 + ε * x)) / cosR δ ε s x ^ 2) s ∧
      HasDerivAt (fun s => cosR δ ε s x ^ 2 * cosp ν δ ε s x) (cosR δ ε s x ^ 2 * (-cosK δ ε s x + sixDivW ε (s / δ) x / cosR δ ε s x ^ 2 +
          sixWsq ε (s / δ) x / cosR δ ε s x ^ 2 - 3 * ν)) s ∧
      cosp ν δ ε 0 x = 0 ∧ cosDens (1 / 3) ν δ ε s x = δ * sixP ε x + ν * δ ^ 3 * (1 + ε * x) ^ 6) ∧
    (∀ τ ν δ ε T : ℝ, 0 < δ → 0 < T → IntervalIntegrable (cosDens τ ν δ ε T) volume (-1) 1) ∧ (∀ ν : ℝ, 0 ≤ ν →
      let aC : ℝ → ℝ → ℝ := fun δ ε => Real.sqrt (zonalAvg fun x => cosR δ ε 0 x ^ 2)
      (∀ τ : ℝ, τ < 1 / 3 → ∃ δ T ε : ℝ, 0 < δ ∧ 0 < T ∧ 0 < |ε| ∧ |ε| < 1 ∧ zonalAvg (cosDens τ ν δ ε T) < aC δ ε + ν * aC δ ε ^ 3) ∧
      ∀ δ T ε : ℝ, 0 < δ → 0 < T → 0 < |ε| → |ε| < 1 → aC δ ε + ν * aC δ ε ^ 3 < zonalAvg (cosDens (1 / 3) ν δ ε T)) ∧
    ∀ (R F₀ Zsq : ℝ × ℝ → ℝ) (ν τ₁ τ₂ : ℝ),
      let E : ℝ → ℝ := fun τ => 1 / 2 * ∫ ω, R ω ^ 3 * (F₀ ω + τ * Zsq ω + ν) ∂skyProb
      let D : ℝ → V3 := fun τ i => 1 / 2 * ∫ ω, nS ω.1 ω.2 i * (R ω ^ 3 * (F₀ ω + τ * Zsq ω + ν)) ∂skyProb
      let N : ℝ → ℝ := fun τ => Real.sqrt (D τ ⬝ᵥ D τ)
      τ₁ ≤ τ₂ → (∀ ω, 0 ≤ R ω ^ 3 * Zsq ω) → Integrable (fun ω => R ω ^ 3 * Zsq ω) skyProb →
      Integrable (fun ω => R ω ^ 3 * (F₀ ω + ν)) skyProb → (∀ i, Integrable (fun ω => nS ω.1 ω.2 i * (R ω ^ 3 * Zsq ω)) skyProb) →
      (∀ i, Integrable (fun ω => nS ω.1 ω.2 i * (R ω ^ 3 * (F₀ ω + ν))) skyProb) →
      E τ₁ ≤ E τ₂ ∧ E τ₁ - N τ₁ ≤ E τ₂ - N τ₂ ∧ (N τ₁ ≤ E τ₁ → N τ₂ ≤ E τ₂ ∧
        Real.sqrt (E τ₁ ^ 2 - N τ₁ ^ 2) ≤ Real.sqrt (E τ₂ ^ 2 - N τ₂ ^ 2)) := by
  sorry

/-! ## 8. Charge: the Reissner–Nordström threshold and the finite-harmonic resolution (Sec. 9) -/
/-- The extremal radius `a_e(ν, Q)` (the root of `x² + 3νx⁴ = Q²`) and `φ(b) = b + νb³ + Q²/b`, twice the mass of a radial
Reissner–Nordström–AdS sheet of horizon radius `b`; the threshold is `m_{ν,Q}(a∘) = φ(max(a∘, a_e))/2`. -/
def extremalRadius (ν Q : ℝ) : ℝ := Real.sqrt (2 * Q ^ 2 / (1 + Real.sqrt (1 + 12 * ν * Q ^ 2)))
def rnPhi (ν Q b : ℝ) : ℝ := b + ν * b ^ 3 + Q ^ 2 / b
def chargedMass (ν Q aC : ℝ) : ℝ := rnPhi ν Q (max aC (extremalRadius ν Q)) / 2
namespace FiniteCut
/-- The uncharged and Maxwell bounds from the outgoing Einstein row of one Gaussian sheet. -/
def IntegralSheet (h : Fin 3 → Fin 3 → B → ℝ) (w J : Fin 3 → B → ℝ)
    (p j e : B → ℝ) (a : ℝ) (limit : ℝ × E3 → Prop) : Prop :=
  ∀ (M : Tensor) (q : Field) (T b : ℝ → V3 → ℝ) (N : ℝ → V3 → Event),
  let S := {x : V3 | x ⬝ᵥ x = 1}; let n (x : Sph) := WithLp.ofLp (x : E3); let proj (x u : V3) := u - (x ⬝ᵥ u) • x
  let pair (y : Event) (u v : V3) := u ⬝ᵥ y.2.2 = 0 ∧ v ⬝ᵥ y.2.2 = 0 ∧
    M y (hor u) (hor u) = 1 ∧ M y (hor u) (hor v) = 0 ∧ M y (hor v) (hor v) = 1
  let future (y c : Event) := c.2.2 ⬝ᵥ y.2.2 = 0 ∧ 0 ≤ c.1 ∧ 0 ≤ c.2.1 ∧ M y c c ≤ 0; let cut (r : ℝ) (x : V3) : Event := (T r x,0,x)
  let V (r : ℝ) (x u : V3) : Event := (fderiv ℝ (T r) x u,0,u)
  let χ (r : ℝ) (x u : V3) := M (cut r x) (fderiv ℝ (N r) x u) (V r x u) + Γ M (cut r x) (V r x u) (N r x) (V r x u)
  ContDiff ℝ 6 M → (∀ y u v, M y u v = M y v u) → (∀ y, y.2.2 ∈ S → ∀ u, M y (hor y.2.2) u = 0) →
  (∀ x u v, q (0,x) u ⬝ᵥ v = M (0,0,x) (hor v) (hor u)) → (∀ s ≥ 0, ∀ x ∈ S, let y := (s,0,x)
    (∀ c, M y ℓ c = -c.2.1 ∧ M y ℓ' c = -c.1) ∧ (∀ u, u ⬝ᵥ x = 0 → u ≠ 0 → 0 < M y (hor u) (hor u)) ∧
    (s = 0 → ∃ u v, pair y u v ∧ 0 ≤ Γ M y (hor u) ℓ' (hor u) + Γ M y (hor v) ℓ' (hor v))) →
  ContDiff ℝ 3 (fun z : B => T z.1 z.2) → ContDiff ℝ 2 (fun z : B => N z.1 z.2) →
  (∀ r > a, ContDiff ℝ 6 (T r) ∧ ContDiff ℝ 1 (b r) ∧ ∀ x ∈ S,
    let y := cut r x; let l := b r x • ℓ; let m := N r x
    0 < T r x ∧ 0 < b r x ∧ HasDerivAt (fun t => T t x) (b r x) r ∧ m.2.2 ⬝ᵥ x = 0 ∧
    M y m m = 0 ∧ M y m l = -1 ∧ ∀ u, u ⬝ᵥ x = 0 → M y m (V r x u) = 0) → (∀ r > a, ∀ t : Sph, let x := n t; let y := cut r x
    (∑ i, ∑ k, (h i i (r,x) * h k k (r,x) - h i k (r,x) * h i k (r,x))) = 2 ∧ (∀ u v, M y (hor (proj x u)) (hor (proj x v)) =
      r^2 * (∑ i, (∑ k, h k i (r,x) * u k) * v i)) ∧ (∀ u v, pair y u v → χ r x u + χ r x v = p (r,x)) ∧ (∀ u, (fun i => w i (r,x)) ⬝ᵥ u =
      -(M y (fderiv ℝ (b r) x (proj x u) • ℓ) (N r x) + Γ M y (V r x (proj x u)) (b r x • ℓ) (N r x))) ∧
    (∃ u v, pair y u v ∧ let G (c : Event) := b r x * stress M 0 y (hor u) (hor v) c
      G (b r x • ℓ) = 2 * j (r,x) ∧ G (N r x) = e (r,x) ∧ ∀ d, G (V r x (proj x d)) = (fun i => J i (r,x)) ⬝ᵥ d)) →
  let A (x : Sph) := area q (0,n x); let R := √(∫ x, A x ∂sphProb)
  ((∀ s ≥ 0, ∀ x ∈ S, let y := (s,0,x)
    ∃ u v, pair y u v ∧ ∀ c, future y c → 0 ≤ stress M 0 y (hor u) (hor v) c) → ∃ P, limit P ∧ Integrable A sphProb ∧ 0 < R ∧
      ‖P.2‖ < P.1 ∧ √(‖P.2‖^2 + (R/2)^2) ≤ P.1) ∧ ∀ W U : Tensor, ContDiff ℝ 2 W → ContDiff ℝ 2 U →
  (∀ y c d, W y c d = -W y d c) → (∀ y c d, U y c d = -U y d c) →
  let closed (F : Tensor) (y : Event) := ∀ c d f : Event, c.2.2 ⬝ᵥ y.2.2 = 0 → d.2.2 ⬝ᵥ y.2.2 = 0 → f.2.2 ⬝ᵥ y.2.2 = 0 →
    fderiv ℝ F y c d f + fderiv ℝ F y d f c + fderiv ℝ F y f c d = 0
  (∀ s ≥ 0, ∀ x ∈ S, let y := (s,0,x)
    closed W y ∧ closed U y ∧ ∃ u v, pair y u v ∧
    let i := hor u; let j := hor v; let tr₂ (f : Event → Event → ℝ) := f i i + f j j - f ℓ ℓ' - f ℓ' ℓ
    let dot (f g : Event → ℝ) := f i*g i + f j*g j - f ℓ*g ℓ' - f ℓ'*g ℓ; let row (c : Event) := ![-M y c ℓ',-M y c ℓ,M y c i,M y c j]
    let vol c d f g := (Matrix.of ![row c,row d,row f,row g]).det; let Z (c d : Event) := dot (W y c) (W y d)
    (∀ c d : Event, c.2.2 ⬝ᵥ x = 0 → d.2.2 ⬝ᵥ x = 0 → U y c d = tr₂ (fun f g => dot (vol c d f) (W y g)) / 2) ∧
    ∀ c, future y c → 0 ≤ stress M 0 y i j c - 2 * (Z ℓ c - (M y ℓ c / 4) * tr₂ Z)) →
  let E (t : Sph) := A t * W (0,0,n t) ℓ ℓ'
  let B' (t : Sph) := let x := n t; let f i j := W (0,0,x) (hor (Pi.single i 1)) (hor (Pi.single j 1))
    ![f 1 2,f 2 0,f 0 1] ⬝ᵥ x
  let Q := √((∫ x, E x ∂sphProb)^2 + (∫ x, B' x ∂sphProb)^2)
  ∃ P, limit P ∧ Integrable A sphProb ∧ 0 < R ∧ ‖P.2‖ < P.1 ∧
    Integrable E sphProb ∧ Integrable B' sphProb ∧ √(‖P.2‖^2 + chargedMass 0 Q R ^ 2) ≤ P.1
open scoped ContDiff in
/-- Integral Bondi limit from either the luminosity constraints or a measured spacetime sheet. -/
def IntegralBondi : Prop :=
  ∀ (h : Fin 3 → Fin 3 → B → ℝ) (w J : Fin 3 → B → ℝ) (p j e : B → ℝ) (a t : ℝ),
    0 < a → 2 < t → (∀ i k, ContDiff ℝ ∞ (h i k)) → (∀ i, ContDiff ℝ ∞ (w i)) →
    (∀ i, ContDiff ℝ ∞ (J i)) → ContDiff ℝ ∞ p → ContDiff ℝ ∞ j → ContDiff ℝ ∞ e →
    let I := Fin 3; let T := I → I → V3 → ℝ; let n (x : Sph) := WithLp.ofLp (x : E3)
    let E (y : V3) (i : I) := (Pi.single i 1 : V3) - (y ⬝ᵥ (Pi.single i 1 : V3)) • y; let D (i : I) (f : V3 → ℝ) y := fderiv ℝ f y (E y i)
    let g (i k : I) (y : V3) := (if i = k then 1 else 0) - y i * y k; let H (r : ℝ) (i k : I) (y : V3) := h i k (r,y) - g i k y
    let z (b : B) := b.1^2 * p b + b.1
    let A (r : ℝ) (i k : I) y := (if i = k then 1 else 0) + ((∑ l, H r l l y) * g i k y - H r i k y)
    let B₁ (L : T) (l i k : I) y := D l (L i k) y + y i * L l k y + y k * L i l y
    let Γ (r : ℝ) (l i k : I) y := ∑ b, A r l b y *
      ((B₁ (H r) i k b y + B₁ (H r) k i b y - B₁ (H r) b i k y) / 2)
    let B₂ (r : ℝ) (l b i k : I) y := D l (Γ r b i k) y + y b * Γ r l i k y + y i * Γ r b l k y + y k * Γ r b i l y
    let K (r : ℝ) (y : V3) := (∑ i, ∑ k, A r i k y * (g i k y + ∑ l, (B₂ r l l i k y - B₂ r k l i l y + ∑ b,
        (Γ r l l b y * Γ r b i k y - Γ r l k b y * Γ r b i l y)))) / 2
    let S (r : ℝ) (i k : I) (y : V3) := ∑ l, A r l i y * dr (h k l) (r,y)
    let κ (r : ℝ) (y : V3) := r/2 * ((∑ i, ∑ k, (S r i k y/2) * (S r k i y/2)) + 2*j (r,y))
    let L (r : ℝ) (k : I) (y : V3) := ∑ i, (B₁ (S r) i i k y + ∑ b, (Γ r i i b y * S r b k y - Γ r b i k y * S r i b y)) / 2
    let up (f : I → B → ℝ) (r : ℝ) (i : I) (y : V3) := ∑ k, A r i k y * f k (r,y)
    let sq (f : I → B → ℝ) (r : ℝ) (y : V3) := ∑ i, f i (r,y) * up f r i y
    let divW (r : ℝ) (y : V3) := ∑ i, (D i (up w r i) y + y i * up w r i y + ∑ k, Γ r i i k y * up w r k y)
    let axis (i : I) (y : V3) := ![![0,-y 2,y 1],![y 2,0,-y 0],![-y 1,y 0,0]] i
    let lp (f : V3 → ℝ) := (∫ x : Sph, |f (n x)| ^ t ∂sphProb) ^ (1/t)
    let W (f : B → ℝ) (r : ℝ) := lp (fun y => f (r,y)) + ‖fun i => lp (fun y => fderiv ℝ f (r,y) (0,axis i y))‖
    (∀ i k (φ : E3 → ℝ), ContDiff ℝ ∞ φ → Tendsto (fun r => ∫ x : Sph, H r i k (n x) * φ (x:E3) ∂sphProb) atTop (𝓝 0)) →
    IntegrableOn (fun r => r^2 * ((∑ i, ∑ k, W (dr (h i k)) r)^2 + W j r + ∫ x : Sph, ‖e (r,n x)‖ ∂sphProb)) (Ioi a) →
    let M (ρ : Sph → ℝ) (F : Sph → E3) (f : Sph → ℝ) := ((∫ x, ρ x * f x ∂sphProb)/2, (2:ℝ)⁻¹ • ∫ x, (ρ x * f x) • F x ∂sphProb)
    let N := M (fun _ => 1) (fun x => (x : E3)); let P (r : ℝ) := N (fun x => z (r,n x))
    let limit (Q : ℝ × E3) := (∀ r, Integrable (fun x => z (r,n x)) sphProb ∧ Integrable (fun x => z (r,n x) • (x:E3)) sphProb) ∧
      IntegrableOn (deriv P) (Ioi a) ∧ Tendsto P atTop (𝓝 Q) ∧
      (∀ (q V : B → ℝ) (U : I → B → ℝ), ContDiff ℝ ∞ q → ContDiff ℝ ∞ V → (∀ i, ContDiff ℝ ∞ (U i)) →
        (∀ r > a, ∀ x : Sph, let y := n x; let b := (r,y)
          ∑ i, y i * U i b = 0 ∧ dr q b = κ r y * q b ∧ (∀ i, r^2 * (∑ k, h k i b * dr (U k) b) = 2*q b*w i b - D i (fun t => q (r,t)) y) ∧
          q b * p b = (∑ i, D i (fun t => U i (r,t)) y) - V b/r^2) → Tendsto (fun r => ∫ x, ‖q (r,n x)-1‖ ∂sphProb) atTop (𝓝 0) →
        Tendsto (fun r => ∫ x, ‖(WithLp.toLp 2 (fun i => U i (r,n x)) : E3)‖ ∂sphProb) atTop (𝓝 0) →
        (∀ r, Integrable (fun x => r - V (r,n x)) sphProb ∧ Integrable (fun x => (r - V (r,n x)) • (x:E3)) sphProb) ∧
        Tendsto (fun r => N (fun x => r - V (r,n x))) atTop (𝓝 Q) ∧ ∀ m : Sph → ℝ, Integrable m sphProb →
          Tendsto (fun r => ∫ x, ‖(r - V (r,n x))/2 - m x‖ ∂sphProb) atTop (𝓝 0) → Q = (∫ x, m x ∂sphProb, ∫ x, m x • (x:E3) ∂sphProb)) ∧
      ∃ (ρ : ℝ → Sph → ℝ) (F : ℝ → V3 → V3) (b : ℝ → ℝ),
        let Z (τ r : ℝ) (x : Sph) := let y := n x
          z (r,y) + r * (K r y - 1 + divW r y + τ * sq w r y)
        let Y (r : ℝ) (x : Sph) := (WithLp.toLp 2 (F r (n x)) : E3)
        Tendsto (fun r => √r * b r) atTop (𝓝 0) ∧ (∀ᶠ r in atTop, (∀ x, |ρ r x - 1| ≤ b r) ∧
          (∀ i x, |F r (n x) i - n x i| ≤ b r ∧ ∀ k, |D k (fun y => F r y i - y i) (n x)| ≤ b r) ∧
          (∀ x, 0 < ρ r x) ∧ (∀ x, ContDiffAt ℝ 1 (F r) (n x)) ∧ (∃ φ : Sph ≃ₜ Sph, ∃ G : V3 → V3, ContDiff ℝ 1 G ∧
            (∀ x, n (φ x) = F r (n x)) ∧ ∀ x, n (φ.symm x) = G (n x)) ∧ (∀ x u v, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 → u ⨯₃ v = n x →
            0 < fderiv ℝ (F r) (n x) u ⬝ᵥ (fderiv ℝ (F r) (n x) v ⨯₃ F r (n x))) ∧
          (∀ x u v, n x ⬝ᵥ u = 0 → n x ⬝ᵥ v = 0 → (∑ i, (∑ k, h k i (r,n x) * u k) * v i) = ρ r x ^ 2 *
              (fderiv ℝ (F r) (n x) u ⬝ᵥ fderiv ℝ (F r) (n x) v)) ∧
          ∀ τ, Integrable (fun x => ρ r x * Z τ r x) sphProb ∧ Integrable (fun x => (ρ r x * Z τ r x) • Y r x) sphProb) ∧
        ∀ τ, Tendsto (fun r => M (ρ r) (Y r) (Z τ r)) atTop (𝓝 Q)
    ((∀ r > a, ∀ x : Sph, let y := n x; let b := (r,y)
      (∀ i k, h i k b = h k i b) ∧ (∀ k, ∑ i, y i * h i k b = 0) ∧ (∑ i, ∑ k, (h i i b * h k k b - h i k b * h i k b)) = 2 ∧
      ∑ i, y i * w i b = 0 ∧ ∑ i, y i * J i b = 0 ∧ 0 ≤ j b ∧ 0 ≤ e b ∧ sq J r y ≤ 4*r^2*(j b * e b)) →
    (∀ r > a, ∀ x : Sph, ∀ i, let y := n x
      2*r*w i (r,y) + r^2*dr (w i) (r,y) = r^2*(-L r i y + D i (κ r) y + J i (r,y))) → (∀ r > a, ∀ x : Sph, let y := n x
      dr z (r,y) + κ r y * z (r,y) = 1 - K r y + divW r y + sq w r y + r * κ r y + r^2 * e (r,y)) →
      ∃ Q, limit Q) ∧ IntegralSheet h w J p j e a limit
/-- Theorem 17 with arbitrary shear. Both Maxwell fluxes are computed on the tilted graph. Only the stress remaining after
subtraction of the Maxwell stress tensor is required to satisfy the dominant energy condition. -/
def Charged : Prop :=
  ∀ (S : Sheet) (W : B → V3) (e p : B → ℝ) (ν : ℝ) (X Y : B → ℝ) (V : B → V3),
    ContDiff ℝ 1 W → Continuous e → Continuous p → (∀ x, x ⬝ᵥ x = 1 → 0 ≤ p (0,x)) →
    S.Cross W e p ν → 0 ≤ ν → Continuous X → Continuous Y → ContDiff ℝ 2 V → (∀ z, z.2 ⬝ᵥ z.2 = 1 → V z ⬝ᵥ z.2 = 0) →
    let A := area S.q; let U := J S.q V; let H := fun z : B => crossProduct (V z) z.2
    (∀ w : Sky, ∀ s ∈ Ioo 0 (S.T (n w)), HasDerivAt (fun t => A (t,n w) * X (t,n w)) (div U s w) s ∧
      HasDerivAt (fun t => A (t,n w) * Y (t,n w)) (div H s w) s) →
    (∀ w : Sky, ∀ s ∈ Icc 0 (S.T (n w)),
      let z := (s,n w); let M := inv₂ (g S.q w s); let o := S.optics W w s; let T := project w (V z)
      let I := o.2.2 - (2:ℝ) • (X z • T - Y z • project w (crossProduct z.2 (U z)))
      let j := o.2.1 - (M *ᵥ T) ⬝ᵥ T; let b := e z - (X z ^ 2 + Y z ^ 2)
      0 ≤ j ∧ 0 ≤ b ∧ (M *ᵥ I) ⬝ᵥ I ≤ 4*j*b) →
    let a := √(∫ w, √(g S.q w 0).det ∂skyProb); let Q := fun f : B → ℝ => ∫ w, A (0,n w) * f (0,n w) ∂skyProb; let q := √(Q X ^ 2 + Q Y ^ 2)
    let F := fun w : Sky =>
      let x := n w; let z := (S.T x,x); let l := fderiv ℝ S.T x
      S.observed W p ν w + ((A z * X z + l (U z))^2 + (A z * Y z + l (H z))^2) / S.R x
    let Z := fun w => F w • (WithLp.toLp 2 (n w) : E3); let D := (1/2 : ℝ) • ∫ w, Z w ∂skyProb; let E := (∫ w, F w ∂skyProb)/2
    Integrable (fun w => √(g S.q w 0).det) skyProb ∧ 0 < a ∧ (∀ f : B → ℝ, Continuous f → Integrable (fun w => A (0,n w) * f (0,n w)) skyProb) ∧
    Integrable F skyProb ∧ Integrable Z skyProb ∧ ‖D‖ < E ∧ √(‖D‖^2 + chargedMass ν q a ^ 2) ≤ E ∧
      (E = √(‖D‖^2 + chargedMass ν q a ^ 2) ↔ extremalRadius ν q ≤ a ∧ ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ ∀ ω, ∀ s ∈ Icc 0 (S.T (n ω)),
          let x := n ω; let f := Real.cosh t + Real.sinh t * (v ⬝ᵥ x); let u := a / f; let r := s + u
          let b := (Real.sinh t / f) • proj x v; let o := S.optics W ω s
          g S.q ω s = r^2 • (1 : M2) ∧ o.1 = (1/r) • (1 : M2) ∧ proj x (W (s,x)) = (u/r) • b ∧
            p (s,x) = (-s + (u*s/r) * (b ⬝ᵥ b) - ν*(r^3-u^3) + (q/f^2)^2 * (1/u - 1/r))/r^2 ∧ o.2.1 = 0 ∧
            o.2.2 = 0 ∧ e (s,x) = (q/(f*r)^2)^2 ∧ V (s,x) = 0 ∧ X (s,x) = Q X / (f*r)^2 ∧ Y (s,x) = Q Y / (f*r)^2)
/-- Sharp charged examples on sheets of prescribed affine duration. -/
def ChargedSharpness : Prop := ∀ a Q ν T ε : ℝ, 0 < a → 0 ≤ Q → 0 ≤ ν → 0 < T → 0 < ε →
    ∃ (S : Sheet) (p X : B → ℝ) (m : ℝ), S.T = (fun _ => T) ∧ ContDiff ℝ (⊤ : ℕ∞) S.q ∧ ContDiff ℝ (⊤ : ℕ∞) p ∧ ContDiff ℝ (⊤ : ℕ∞) X ∧
      (∀ x, p (0,x) = 0) ∧ S.Cross 0 (fun z => X z ^ 2) p ν ∧ (∀ w, g S.q w 0 = a^2 • (1:M2) ∧ S.observed 0 p ν w + Q^2 / S.R (n w) = 2*m ∧
        ∀ s ∈ Icc 0 T, area S.q (s,n w) * X (s,n w) = Q ∧ 0 ≤ (S.optics 0 w s).2.1 ∧ (S.optics 0 w s).2.2 = 0) ∧
      chargedMass ν Q a ≤ m ∧ m < chargedMass ν Q a + ε ∧ (m = chargedMass ν Q a ↔ extremalRadius ν Q ≤ a)
/-- Transverse expansion on the terminal graph. -/ def Sheet.pg (S : Sheet) (W : B → V3) (p : B → ℝ) (w : Sky) :=
  let x := n w; let z := (S.T x,x); let k := tgradA S.T x
  p z + (lapS S.T w.1 w.2 + 2*(k ⬝ᵥ W z) - k ⬝ᵥ k / S.R x)/S.R x^2
open scoped ContDiff in
/-- Both classes fix a round terminal cut of radius R with metric derivative 2R times
the round unit metric, zero normal connection and divergence. The larger allows interior
shear and flux. The smaller imposes smooth pure electric data and zero initial pressure. -/
def attainable (ν Q E R : ℝ) (N : ℕ) (pure : Bool) : Set ℝ :=
  {a | ∃ (S : Sheet) (W : B → V3) (e p X : B → ℝ),
    a = √(∫ w, √(g S.q w 0).det ∂skyProb) ∧ ContDiff ℝ 1 W ∧ Continuous e ∧ Continuous p ∧ Continuous X ∧
    S.Dominant W e ∧ (∀ x, x ⬝ᵥ x = 1 → 0 ≤ p (0,x)) ∧ S.Cross W e p ν ∧ (∀ x, x ⬝ᵥ x = 1 → X (S.T x,x)^2 ≤ e (S.T x,x)) ∧
    (∀ w, let x := n w
      S.R x = R ∧ (1 - lapS (Real.log ∘ S.R) w.1 w.2)/S.R x^2 = 1/R^2 ∧ S.Z W x = 0 ∧
      divS (S.Z W) w.1 w.2 = 0 ∧ g (dr S.q) w (S.T x) = (2*R) • (1:M2)) ∧
    (∀ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ N → let h := fun w => MvPolynomial.eval (n w) f
      (∫ w, X (S.T (n w),n w) * h w ∂skyProb) = Q / R^2 * (∫ w, h w ∂skyProb) ∧
      (∫ w, S.pg W p w * h w ∂skyProb) = (E-R-ν*R^3)/R^2 * (∫ w, h w ∂skyProb)) ∧
    (pure = true → ContDiff ℝ ∞ S.T ∧ ContDiff ℝ ∞ S.q ∧ ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ X ∧ (∀ x, p (0,x) = 0) ∧
      ∀ w, let x := n w
        ∀ s ∈ Icc 0 (S.T x), (S.optics W w s).2.1 = 0 ∧ (S.optics W w s).2.2 = 0 ∧
        e (s,x) = X (s,x)^2 ∧ area S.q (s,x) * X (s,x) = area S.q (0,x) * X (0,x))}
/-- Common unattained supremum at each fixed angular resolution. -/ def Resolution : Prop := ∀ ν Q a₀ R : ℝ, 0 ≤ ν → 0 < Q → Q < a₀ → a₀ < R → ∀ N : ℕ,
  let E := a₀ + ν*a₀^3 + Q^2*(1/a₀-1/R)
  ∃ a ∈ Ioo a₀ R, a + ν*a^3 = E ∧ ∀ z, IsLUB (attainable ν Q E R N z) a ∧ a ∉ attainable ν Q E R N z
end FiniteCut
/-- A shear-free radial Einstein–Maxwell–`Λ` null cone observed at a positive separation `T > 0`: focusing `r'' = -(σ² +
j)r` with `σ = j = 0` (so `r'' = 0`), affine normalization `r' → 1`, `r(0) = a∘`, Gauss's law `(r²P)' = 0` with charge
`a∘²P(0) = Q`, Maxwell energy density `e = P²`, the transverse constraint `(r²p)' = r²(-1/r² + e - 3ν)` (eq. (13) with `K_q
= 1/r²`, `w = 0`) and `p(0) ≥ 0`. -/
def RadialEMCone (aC Q ν T : ℝ) (r r' p P e : ℝ → ℝ) : Prop :=
  0 < aC ∧ 0 ≤ ν ∧ 0 < T ∧ (∀ s, HasDerivAt r (r' s) s) ∧ (∀ s, HasDerivAt r' 0 s) ∧ r 0 = aC ∧ Tendsto r' atTop (𝓝 1) ∧
    (∀ s, 0 ≤ s → HasDerivAt (fun t => r t ^ 2 * P t) 0 s) ∧ aC ^ 2 * P 0 = Q ∧ 0 ≤ Q ∧ (∀ s, e s = P s ^ 2) ∧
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
def cutDensity (ν : ℝ) (T p₀ : V3 → ℝ) (L e P B : ℝ × V3 → ℝ) (W : ℝ × V3 → V3) (θ φ : ℝ) : ℝ :=
  let x := nS θ φ; let R y := cutR L (T y) y; let Z y := W (T y, y) + (1 / R y) • tgradA (fun z => R z - T z) y; let d := tgradA T x
  let p := cutP ν L e p₀ W (T x) θ φ + (lapS T θ φ + 2 * (d ⬝ᵥ W (T x, x)) - (d ⬝ᵥ d) / R x) / R x ^ 2
  R x * (1 - lapS (fun y => L (T y, y)) θ φ) + R x ^ 2 * p + R x * divS Z θ φ +
    R x * (Z x ⬝ᵥ Z x) / 3 + ν * R x ^ 3 + R x ^ 3 * (P (T x, x) ^ 2 + B (T x, x) ^ 2)
/-- The uncorrected F = R₀ + R₀²p + νR₀³ for initial radius u, p₀ = 0 and
terminal P = G/R₀². The Coulomb integral stops at R₀, with no terminal flux correction. -/
def chDensity (ν R₀ : ℝ) (u G : V3 → ℝ) (θ φ : ℝ) : ℝ :=
  u (nS θ φ) + ν * u (nS θ φ) ^ 3 - lapS u θ φ + tgradA u (nS θ φ) ⬝ᵥ tgradA u (nS θ φ) / u (nS θ φ) + G (nS θ φ) ^ 2 * (1 / u (nS θ φ) - 1 / R₀)
/-- The charged bound, sharpness, resolution and both asymptotic estimates. The remaining clauses give the photon
sphere bound, radial minimum and witness, and the unrestricted mass bound for shear-free graphs. -/
theorem charged_threshold_and_resolution :
    FiniteCut.Charged ∧ FiniteCut.ChargedSharpness ∧ FiniteCut.Resolution ∧ FiniteCut.IntegralBondi ∧ (∀ a q : ℝ, 0 < a → 0 ≤ q → q ≤ a →
      let f : ℝ → ℝ := fun R => 1 - (a + q ^ 2 / a) / R + q ^ 2 / R ^ 2
      let Rph : ℝ := (3 * (a + q ^ 2 / a) + Real.sqrt (9 * (a + q ^ 2 / a) ^ 2 - 32 * q ^ 2)) / 4
      f a = 0 ∧ 3 * a / 2 ≤ Rph ∧ Rph ≤ 2 * a ∧ ∀ R, a ≤ R → f R / R ^ 2 ≤ f Rph / Rph ^ 2) ∧
    (∀ ν Q aC : ℝ, 0 < aC → 0 ≤ ν → (0 ≤ extremalRadius ν Q ∧ extremalRadius ν Q ^ 2 + 3 * ν * extremalRadius ν Q ^ 4 = Q ^ 2 ∧
        ∀ x, 0 ≤ x → x ^ 2 + 3 * ν * x ^ 4 = Q ^ 2 → x = extremalRadius ν Q) ∧
      IsLeast (rnPhi ν Q '' Ici aC) (2 * chargedMass ν Q aC) ∧
      (∀ b, aC ≤ b → rnPhi ν Q b = 2 * chargedMass ν Q aC → b = max aC (extremalRadius ν Q)) ∧
      ∀ U₂, aC ≤ Q → aC ≤ U₂ → 2 * chargedMass ν Q aC ≤ 2 * Q + (max 0 (Q - U₂)) ^ 2 / U₂ + ν * U₂ ^ 3) ∧
    (∀ (aC Q ν T : ℝ) (r r' p P e : ℝ → ℝ), RadialEMCone aC Q ν T r r' p P e →
      chargedMass ν Q aC ≤ (r T + r T ^ 2 * p T + ν * r T ^ 3 + r T ^ 3 * P T ^ 2) / 2) ∧
    (∃ (T : ℝ) (r r' p P e : ℝ → ℝ), RadialEMCone 1 (1 / 2) 1 T r r' p P e ∧
      (r T + r T ^ 2 * p T + 1 * r T ^ 3 + r T ^ 3 * P T ^ 2) / 2 = chargedMass 1 (1 / 2) 1) ∧
    (∀ (ν : ℝ) (T p₀ : V3 → ℝ) (L e P B : ℝ × V3 → ℝ) (W : ℝ × V3 → V3),
      0 ≤ ν → ContDiff ℝ 2 T → ContDiff ℝ 2 L → ContDiff ℝ 1 W → Continuous p₀ → Continuous e → Continuous P → Continuous B →
      (∀ θ φ, let x := nS θ φ
        0 < T x ∧ 0 ≤ p₀ x ∧ cutR L (T x) x * cutRate L (T x) x = 1 ∧ (∀ s, W (s, x) ⬝ᵥ x = 0) ∧
        (∀ s ∈ Icc 0 (T x), P (s, x) ^ 2 + B (s, x) ^ 2 ≤ e (s, x)) ∧
        ∀ s ∈ Ioo 0 (T x), HasDerivAt (fun z => cutR L z x * cutRate L z x) 0 s ∧ HasDerivAt (fun z => cutR L z x ^ 2 • W (z, x))
            (cutR L s x ^ 2 • tgradA (cutRate L s) x) s ∧
          HasDerivAt (fun z => cutR L z x ^ 2 * P (z, x)) 0 s ∧ HasDerivAt (fun z => cutR L z x ^ 2 * B (z, x)) 0 s) →
      let H := cutDensity ν T p₀ L e P B W; let a := Real.sqrt (∫ ω, cutR L 0 (nS ω.1 ω.2) ^ 2 ∂skyProb)
      let q (F : ℝ × V3 → ℝ) := ∫ ω, cutR L 0 (nS ω.1 ω.2) ^ 2 * F (0, nS ω.1 ω.2) ∂skyProb
      let Q := Real.sqrt (q P ^ 2 + q B ^ 2); let E := (∫ ω, H ω.1 ω.2 ∂skyProb) / 2
      let D := (1 / 2 : ℝ) • ∫ ω, H ω.1 ω.2 • (WithLp.toLp 2 (nS ω.1 ω.2) : E3) ∂skyProb
      Continuous (fun ω : ℝ × ℝ => H ω.1 ω.2) ∧ Real.sqrt (‖D‖ ^ 2 + (rnPhi ν Q a / 2) ^ 2) ≤ E ∧
      Real.sqrt (‖D‖ ^ 2 + chargedMass ν Q a ^ 2) ≤ E ∧ (E = Real.sqrt (‖D‖ ^ 2 + chargedMass ν Q a ^ 2) ↔ extremalRadius ν Q ≤ a ∧
        ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ ∀ θ φ, let x := nS θ φ
          let f := Real.cosh t + Real.sinh t * (v ⬝ᵥ x); let V := (Real.sinh t / f) • (v - (v ⬝ᵥ x) • x)
          p₀ x = 0 ∧ ∀ s ∈ Icc 0 (T x),
            let r := cutR L s x; let R := f * r; let k := (-s) • V
            let pg := cutP ν L e p₀ W s θ φ + (s * (V ⬝ᵥ V - (1 / f ^ 2 - 1)) + 2 * (W (s, x) ⬝ᵥ k) - (k ⬝ᵥ k) / r) / r ^ 2
            R = f * s + a ∧ W (s, x) - (1 / r) • k - V = 0 ∧ R ^ 2 * P (s, x) = q P ∧ R ^ 2 * B (s, x) = q B ∧ R ^ 4 * e (s, x) = Q ^ 2 ∧
            f * pg = -(1 - rnPhi ν Q a / R + ν * R ^ 2 + Q ^ 2 / R ^ 2) / R)) ∧
    ∀ (ν Q a₀ R₀ : ℝ) (N : ℕ), 0 ≤ ν → 0 < Q → Q < a₀ → a₀ < R₀ → ∃ ap ∈ Ioo a₀ R₀, ap + ν * ap ^ 3 = a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R₀) ∧
        (∀ x ∈ Ioo a₀ R₀, x + ν * x ^ 3 = a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R₀) → x = ap) ∧
        ∃ u G : ℝ → V3 → ℝ, (∀ᶠ δ in 𝓝[>] (0:ℝ), ContDiff ℝ (⊤ : ℕ∞) (u δ) ∧ ContDiff ℝ (⊤ : ℕ∞) (G δ) ∧
            Continuous (fun ω : ℝ × ℝ => chDensity ν R₀ (u δ) (G δ) ω.1 ω.2) ∧
            (∀ x : V3, x ⬝ᵥ x = 1 → 0 < u δ x ∧ u δ x < R₀ ∧ 0 ≤ G δ x ∧ (G δ x ≠ 0 → u δ x = R₀ * (1 - δ ^ 8))) ∧
            ∫ ω, G δ (nS ω.1 ω.2) ∂skyProb = Q ∧ (∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 ∂skyProb) = ap + ν * ap ^ 3 ∧
            ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N →
              (∫ ω, G δ (nS ω.1 ω.2) * MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb) = Q * (∫ ω, MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb) ∧
              (∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 * MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb) =
                (ap + ν * ap ^ 3) * ∫ ω, MvPolynomial.eval (nS ω.1 ω.2) p ∂skyProb) ∧
          Tendsto (fun δ => Real.sqrt (∫ ω, u δ (nS ω.1 ω.2) ^ 2 ∂skyProb)) (𝓝[>] 0) (𝓝 ap) := by
  sorry
end NullPenrose.Challenge
