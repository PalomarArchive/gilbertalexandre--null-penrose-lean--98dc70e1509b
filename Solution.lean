module

public import NullPenrose

/-!
# Proofs of the advertised statements

Each declaration below repeats, verbatim, a statement of `Challenge.lean` and proves it from the
library `NullPenrose`. The bridge proofs only instantiate the library's hypothesis records
(`IsRay`, `Subcrit`, `SymTF`, `BochnerMax`) and unfold its definitions, which are definitionally
equal to the Mathlib expressions used in the Challenge. `lake comparator` checks that every
statement here matches the Challenge exactly and uses only `propext`, `Classical.choice` and
`Quot.sound`.
-/

public section

open MeasureTheory Set Filter Topology Complex Matrix

namespace NullPenrose.Challenge

/-! ## Schwarzschild comparison rays and the photon sphere (Section 4.1, Lemma 9) -/

/-- **Photon-sphere inequality.** Outside the horizon, `f(R)/R² = (1 - a/R)/R²` is bounded by
its value `4/(27 a²) = 1/d_c²` at `R = 3a/2`, making every impact `d < d_c` strictly subcritical. -/
theorem photon_sphere_inequality {a : ℝ} (ha : 0 < a) :
    (∀ R : ℝ, a ≤ R → (1 - a / R) / R ^ 2 ≤ 4 / (27 * a ^ 2)) ∧
      (1 - a / (3 * a / 2)) / (3 * a / 2) ^ 2 = 4 / (27 * a ^ 2) := by
  exact ⟨fun R hR => NullPenrose.Schwarzschild.photon_sphere ha hR,
    NullPenrose.Schwarzschild.photon_sphere_attained ha⟩

/-- **Existence of comparison rays (eq. (28)).** For every `a > 0` and strictly subcritical impact
`0 ≤ d < d_c(a)`, there is a global ray `R : ℝ → ℝ` with `R(0) = a`, `R(s) ≥ a` on `[0, ∞)`,
`R(s) > a` on `(0, ∞)`, `R'(s) = D(R(s))` on `[0, ∞)`, and `R(s) → ∞` as `s → ∞`. -/
theorem comparison_ray_exists {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d)
    (hd : d < 3 * Real.sqrt 3 / 2 * a) :
    ∃ R : ℝ → ℝ, R 0 = a ∧ (∀ s, 0 ≤ s → a ≤ R s) ∧ (∀ s, 0 < s → a < R s) ∧
      (∀ s, 0 ≤ s → HasDerivAt R (Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2)) s) ∧
      Tendsto R atTop atTop := by
  exact NullPenrose.Schwarzschild.comparison_ray_exists ha hd0 hd

/-- **Ray identities (eq. (31)).** Along a strictly subcritical comparison ray `R' = D(R)` on
`[0, ∞)`, with `g = R D(R)`, `k = a/R³` and `λ = 3 a d²/(2R⁵)`: for `s > 0`, `f' = k g`,
`g' = 1 - k d²/2` and `g'' = λ g`. -/
theorem ray_identities {a d : ℝ} {R : ℝ → ℝ} (ha : 0 < a) (hd0 : 0 ≤ d)
    (hd : d < 3 * Real.sqrt 3 / 2 * a) (hge : ∀ t, 0 ≤ t → a ≤ R t)
    (hR : ∀ t, 0 ≤ t → HasDerivAt R (Real.sqrt (1 - (1 - a / R t) * d ^ 2 / R t ^ 2)) t)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => 1 - a / R t)
        (a / R s ^ 3 * (R s * Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2))) s ∧
      HasDerivAt (fun t => R t * Real.sqrt (1 - (1 - a / R t) * d ^ 2 / R t ^ 2))
        (1 - a / R s ^ 3 * d ^ 2 / 2) s ∧
      deriv (deriv fun t => R t * Real.sqrt (1 - (1 - a / R t) * d ^ 2 / R t ^ 2)) s =
        3 * a * d ^ 2 / (2 * R s ^ 5) *
          (R s * Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2)) := by
  have hr : NullPenrose.Schwarzschild.IsRay a d R := ⟨ha, hd0, hd, hge, hR⟩
  exact ⟨hr.hasDerivAt_f hs.le, hr.hasDerivAt_g hs.le, hr.deriv2_g hs⟩

/-- **Photon-sphere delay (eq. (33) and Lemma 9, eq. (60)).** For strictly subcritical impact,
`c = a - ∫_a^∞ (1/D(R) - 1) dR` satisfies `c ≤ a`, `∫_a^{2a} dR/D(R) ≥ (a/2) log(1/Δ_c)`, and
`log(1/Δ_c)/2 ≤ 1 + (a - c)/a`. -/
theorem photon_sphere_delay {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d)
    (hd : d < 3 * Real.sqrt 3 / 2 * a) :
    let D : ℝ → ℝ := fun R => Real.sqrt (1 - (1 - a / R) * d ^ 2 / R ^ 2)
    let Δ : ℝ := 1 - d ^ 2 / (3 * Real.sqrt 3 / 2 * a) ^ 2
    let c : ℝ := a - ∫ R in Ioi a, (1 / D R - 1)
    c ≤ a ∧ a / 2 * Real.log (1 / Δ) ≤ ∫ R in a..(2 * a), 1 / D R ∧
      Real.log (1 / Δ) / 2 ≤ 1 + (a - c) / a := by
  intro D Δ c
  have h : NullPenrose.Schwarzschild.Subcrit a d := ⟨ha, hd0, hd⟩
  exact ⟨h.intercept_le, h.travel_two_log, h.delay_ratio_log⟩

/-- **The radial kernel `L` (eq. (33) and Lemma 9, eq. (60)).** For strictly subcritical impact,
`L = ∫_a^∞ f(R)/(R² D(R)³) dR` satisfies `1/(2a) ≤ L ≤ 1/(Δ_c^{3/2} a)`, and `L ≥ 8/(343 a Δ_c)`
when `Δ_c ≤ 3/4`. -/
theorem kernel_L_bounds {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d)
    (hd : d < 3 * Real.sqrt 3 / 2 * a) :
    let D : ℝ → ℝ := fun R => Real.sqrt (1 - (1 - a / R) * d ^ 2 / R ^ 2)
    let Δ : ℝ := 1 - d ^ 2 / (3 * Real.sqrt 3 / 2 * a) ^ 2
    let L : ℝ := ∫ R in Ioi a, (1 - a / R) / (R ^ 2 * D R ^ 3)
    1 / (2 * a) ≤ L ∧ L ≤ 1 / (Real.sqrt Δ ^ 3 * a) ∧
      (Δ ≤ 3 / 4 → 8 / (343 * a * Δ) ≤ L) := by
  intro D Δ L
  have h : NullPenrose.Schwarzschild.Subcrit a d := ⟨ha, hd0, hd⟩
  exact ⟨h.Lker_ge, h.Lker_le, h.Lker_ge_crit⟩

/-- **Logarithmic divergence of the trace-kernel moment (Lemma 9, eq. (62)).** With
`l(R) = ∫_a^R f/(t² D³) dt`, `L = l(∞)`, `s(R) = ∫_a^R dt/D(t)` and `K = a/R³ + 3 a d² D l / R⁴`,
the normalized moment `∫_a^∞ K s dR/(D L)` is at least `(a/32) log(1/Δ_c)` for `0 < Δ_c ≤ 1/1000`. -/
theorem trace_moment_log_divergence {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d)
    (hd : d < 3 * Real.sqrt 3 / 2 * a)
    (hΔ : 1 - d ^ 2 / (3 * Real.sqrt 3 / 2 * a) ^ 2 ≤ 1 / 1000) :
    let D : ℝ → ℝ := fun R => Real.sqrt (1 - (1 - a / R) * d ^ 2 / R ^ 2)
    let Δ : ℝ := 1 - d ^ 2 / (3 * Real.sqrt 3 / 2 * a) ^ 2
    let l : ℝ → ℝ := fun R => ∫ t in a..R, (1 - a / t) / (t ^ 2 * D t ^ 3)
    let L : ℝ := ∫ R in Ioi a, (1 - a / R) / (R ^ 2 * D R ^ 3)
    let s : ℝ → ℝ := fun R => ∫ t in a..R, 1 / D t
    let K : ℝ → ℝ := fun R => a / R ^ 3 + 3 * a * d ^ 2 * D R * l R / R ^ 4
    a / 32 * Real.log (1 / Δ) ≤ ∫ R in Ioi a, K R * s R / (D R * L) := by
  intro D Δ l L s K
  have h : NullPenrose.Schwarzschild.Subcrit a d := ⟨ha, hd0, hd⟩
  exact h.momentK_ge hΔ

/-! ## The `2 × 2` conformal algebra and the break jump (Sections 3–4, Lemma 5) -/

/-- **Conformal splitting of a real `2 × 2` matrix.** Identify `ℝ²` with `ℂ` via `v ↦ v₀ + i v₁`,
and set `N⁺ = (N₀₀ + N₁₁ + i(N₁₀ - N₀₁))/2`, `N⁻ = (N₀₀ - N₁₁ + i(N₁₀ + N₀₁))/2`. Then `N` acts
as `ξ ↦ N⁺ ξ + N⁻ ξ̄` and `det N = |N⁺|² - |N⁻|²`. -/
theorem conformal_splitting (N : Matrix (Fin 2) (Fin 2) ℝ) :
    let Np : ℂ := ⟨(N 0 0 + N 1 1) / 2, (N 1 0 - N 0 1) / 2⟩
    let Nm : ℂ := ⟨(N 0 0 - N 1 1) / 2, (N 1 0 + N 0 1) / 2⟩
    (∀ v : Fin 2 → ℝ, (⟨(N *ᵥ v) 0, (N *ᵥ v) 1⟩ : ℂ) =
        Np * ⟨v 0, v 1⟩ + Nm * (starRingEnd ℂ) ⟨v 0, v 1⟩) ∧
      N.det = Complex.normSq Np - Complex.normSq Nm := by
  intro Np Nm
  exact ⟨NullPenrose.Matrix2x2.toC_mulVec N, NullPenrose.Matrix2x2.det_eq N⟩

/-- **Break jump (Lemma 5).** Let `J` be rotation by `π/2` and `cof E` the cofactor matrix of a
coframe `E`. For every symmetric trace-free `S`, `J (S E) J = S cof(E)` (the angular-jump factor
when `[E'] = S E`), and the normalized atom `[E'] E⁻¹ = S` has zero conformal part `S⁺ = 0`. -/
theorem break_jump {S : Matrix (Fin 2) (Fin 2) ℝ} (hsymm : S 0 1 = S 1 0)
    (htr : S 0 0 + S 1 1 = 0) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * (S * E) * !![0, -1; 1, 0] =
        S * !![E 1 1, -E 1 0; -E 0 1, E 0 0] ∧
      (⟨(S 0 0 + S 1 1) / 2, (S 1 0 - S 0 1) / 2⟩ : ℂ) = 0 := by
  have hS : NullPenrose.Matrix2x2.SymTF S := And.intro hsymm htr
  exact ⟨NullPenrose.Matrix2x2.seam_jump_general hS E, NullPenrose.Matrix2x2.plus_eq_zero hS⟩

/-! ## The radial Dirichlet form: orthogonality and capacity (Section 4.2, eqs. (43)–(45)) -/

/-- **Orthogonality `𝒬(H₀, v) = 0`.** For `F, G > 0` on `(0, ∞)`, a primitive `l` of `F/G²`, and
`L ≠ 0`, the weight `(G²/F) · F/(G² L)` is `1/L`. For `v : ℝ → ℂ` (representing the normalized
ratio `v/g` on a smooth ray without derivative jump) right-continuous at `0` with `v(0) = 0`,
`v → 0` at `∞` and integrable derivative `w = v'`, the pairing reduces to the endpoint difference
and vanishes. -/
theorem dirichlet_orthogonality {F G l : ℝ → ℝ} {Lc : ℝ} {v w : ℝ → ℂ} (hL : Lc ≠ 0)
    (hF : ∀ s, 0 < s → 0 < F s) (hG : ∀ s, 0 < s → 0 < G s)
    (hlv : ∀ s, 0 < s → HasDerivAt l (F s / G s ^ 2) s)
    (hv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt v (w s) s) (hv0 : ContinuousWithinAt v (Ici 0) 0)
    (hvz : v 0 = 0) (hvinf : Tendsto v atTop (𝓝 0)) (hw : IntegrableOn w (Ioi 0)) :
    ∫ s in Ioi (0 : ℝ), ((G s ^ 2 / F s * (F s / (G s ^ 2 * Lc)) : ℝ) : ℂ) * w s = 0 := by
  exact NullPenrose.Green.Q_orthogonal hL hF hG hlv hv hv0 hvz hvinf hw

/-- **Capacity `𝒬(H₀) = 1/L`.** With `F, G > 0` on `(0, ∞)` and `L = ∫_0^∞ F/G² ≠ 0`, the
expanded weighted energy `∫_0^∞ (G²/F)(F/(G² L))²` equals `1/L` (the Dirichlet energy of the ramp
`H₀ = G l / L` whenever `F/G²` admits a primitive `l`). -/
theorem dirichlet_capacity {F G : ℝ → ℝ} {Lc : ℝ} (hF : ∀ s, 0 < s → 0 < F s)
    (hG : ∀ s, 0 < s → 0 < G s) (hLdef : Lc = ∫ s in Ioi (0 : ℝ), F s / G s ^ 2)
    (hL : Lc ≠ 0) :
    ∫ s in Ioi (0 : ℝ), G s ^ 2 / F s * (F s / (G s ^ 2 * Lc)) ^ 2 = 1 / Lc := by
  exact NullPenrose.Green.Q_capacity hF hG hLdef hL

/-! ## The Picone factorization (Section 4.3, proof of Theorem 8) -/

/-- **Pointwise Picone potential.** Along a strictly subcritical ray on `[0, ∞)` with `r' = r₁`,
`r₁' = r₂`, `h₀ = r √f` and `δ = r₁/r + f'/(2f) - g'/g`: at any `s ≥ 0` where `f(R(s)), r(s) > 0`
and focusing `r₂(s) = (-σ²(s) - j(s)) r(s)` holds, `(h₀² δ / f)'(s) = Ψ₁(s)` and
`δ² - (f/h₀²) Ψ₁ - σ² = j + (3/4)((f'/f)² + d² k²/f)`. -/
theorem picone_pointwise {a d : ℝ} {R r r₁ r₂ σ2 j : ℝ → ℝ} (ha : 0 < a) (hd0 : 0 ≤ d)
    (hd : d < 3 * Real.sqrt 3 / 2 * a) (hge : ∀ t, 0 ≤ t → a ≤ R t)
    (hR : ∀ t, 0 ≤ t → HasDerivAt R (Real.sqrt (1 - (1 - a / R t) * d ^ 2 / R t ^ 2)) t)
    (hr0 : ∀ t, 0 ≤ t → HasDerivAt r (r₁ t) t) (hr1 : ∀ t, 0 ≤ t → HasDerivAt r₁ (r₂ t) t)
    {s : ℝ} (hs : 0 ≤ s) :
    let F : ℝ → ℝ := fun t => 1 - a / R t
    let G : ℝ → ℝ := fun t => R t * Real.sqrt (1 - (1 - a / R t) * d ^ 2 / R t ^ 2)
    let k : ℝ → ℝ := fun t => a / R t ^ 3
    let lam : ℝ → ℝ := fun t => 3 * a * d ^ 2 / (2 * R t ^ 5)
    let F1 : ℝ → ℝ := fun t => k t * G t
    let G1 : ℝ → ℝ := fun t => 1 - k t * d ^ 2 / 2
    let U : ℝ → ℝ := fun t => F t * lam t - k t * (1 - k t * d ^ 2 / 2)
    let F2 : ℝ → ℝ := fun t => 2 * U t - 3 / 2 * d ^ 2 * k t ^ 2
    let h0 : ℝ → ℝ := fun t => r t * Real.sqrt (F t)
    let δ : ℝ → ℝ := fun t => r₁ t / r t + F1 t / (2 * F t) - G1 t / G t
    let δ1 : ℝ → ℝ := fun t =>
      (r₂ t * r t - r₁ t * r₁ t) / r t ^ 2 +
        (F2 t * (2 * F t) - F1 t * (2 * F1 t)) / (2 * F t) ^ 2 -
        (lam t * G t * G t - G1 t * G1 t) / G t ^ 2
    let Ψ1 : ℝ → ℝ := fun t => 2 * r t * r₁ t * δ t + r t ^ 2 * δ1 t
    0 < F s → 0 < r s → r₂ s = (-σ2 s - j s) * r s →
      HasDerivAt (fun t => h0 t ^ 2 * δ t / F t) (Ψ1 s) s ∧
        δ s ^ 2 - F s / h0 s ^ 2 * Ψ1 s - σ2 s =
          j s + 3 / 4 * ((F1 s / F s) ^ 2 + d ^ 2 * k s ^ 2 / F s) := by
  intro F G k lam F1 G1 U F2 h0 δ δ1 Ψ1 hf hrs hfocus
  have hray : NullPenrose.Schwarzschild.IsRay a d R := ⟨ha, hd0, hd, hge, hR⟩
  exact ⟨NullPenrose.Picone.hasDerivAt_h0sq_δ_div_f hray hr0 hr1 hs hf hrs,
    NullPenrose.Picone.picone_pointwise (r := r) (r₁ := r₁) (r₂ := r₂) hray hs hf hrs hfocus⟩

/-- **Integrated Picone identity.** On any smooth interval `[s₀, s₁]` along a strictly subcritical
ray where `f, r > 0`, `r'' = (-σ² - j) r`, and `Y` has derivative `Y'`,
`∫ lhs = ∫ bulk + [δ |Y|²/f]_{s₀}^{s₁}` (with `bulk ≥ 0` when `j ≥ 0`), assuming interval
integrability of `lhs` and `bulk` (single-interval form, without gluing across a break). -/
theorem picone_integrated {a d : ℝ} {R r r₁ r₂ σ2 j ω : ℝ → ℝ} {Y Y' : ℝ → ℂ} {s₀ s₁ : ℝ}
    (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < 3 * Real.sqrt 3 / 2 * a) (hle : s₀ ≤ s₁)
    (hge : ∀ s ∈ Icc s₀ s₁, a ≤ R s)
    (hR : ∀ s ∈ Icc s₀ s₁, HasDerivAt R (Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2)) s)
    (hr0 : ∀ s ∈ Icc s₀ s₁, HasDerivAt r (r₁ s) s)
    (hr1 : ∀ s ∈ Icc s₀ s₁, HasDerivAt r₁ (r₂ s) s) :
    let F : ℝ → ℝ := fun s => 1 - a / R s
    let G : ℝ → ℝ := fun s => R s * Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2)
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
      ∫ s in s₀..s₁, lhs s = (∫ s in s₀..s₁, bulk s) + (flux s₁ - flux s₀) := by
  intro F G k F1 G1 h0 h0' δ lhs bulk flux hf hrs hfocus hY hL hB
  exact NullPenrose.Picone.picone_integrated (σ2 := σ2) (j := j) (ω := ω)
    ha hd0 hd hle hge hR hr0 hr1 hf hrs hfocus hY hL hB

/-! ## Dominant energy and the matter square (eq. (5), Theorem 8) -/

/-- **Dominant-energy cone.** If `j, e ≥ 0` and `|J_m|² ≤ 4 j e`, then `e - ⟨J_m, V⟩ + j |V|² ≥ 0`
for every vector `V` in a real inner product space. -/
theorem dominant_energy_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j e : ℝ} {Jm V : E} (hj : 0 ≤ j) (he : 0 ≤ e) (hJ : ‖Jm‖ ^ 2 ≤ 4 * j * e) :
    0 ≤ e - inner ℝ Jm V + j * ‖V‖ ^ 2 := by
  exact NullPenrose.Squares.cone_nonneg hj he hJ

/-- **Matter square.** With `Y₀ = √η v̂` and `r = √η |α|` (`η > 0`, `α ≠ 0`, `f ≠ 0`),
`(j/f)|Y₀ + f r α/|α||² = j|Y₀|²/f + 2 j η Re(v̂̄ α) + f j r²`. -/
theorem matter_square (j f η : ℝ) (vhat α : ℂ) (hη : 0 < η) (hα : α ≠ 0) (hf : f ≠ 0) :
    j / f * Complex.normSq ((Real.sqrt η : ℂ) * vhat +
        ((f * (Real.sqrt η * ‖α‖) / ‖α‖ : ℝ) : ℂ) * α) =
      j * Complex.normSq ((Real.sqrt η : ℂ) * vhat) / f +
        2 * j * η * ((starRingEnd ℂ) vhat * α).re + f * j * (Real.sqrt η * ‖α‖) ^ 2 := by
  exact NullPenrose.Squares.matter_square j f η vhat α hη hα hf

/-! ## Bochner maximum algebra (Lemma 10, eq. (63)) -/

/-- **Bochner bound at a maximum.** If `d ≥ 0`, `d² + F² + C² + d(n_xF - m_xC) + C F_ϑ - F C_ϑ ≤ 0`
and `|n_xF| + |m_xC| + |F_ϑ| + |C_ϑ| ≤ M_E`, then `d + |F| + |C| ≤ 3 M_E`, independent of `a` and
`Δ_c`. -/
theorem bochner_maximum {d F C nF mC Fθ Cθ ME : ℝ} (hd : 0 ≤ d)
    (hboch : d ^ 2 + F ^ 2 + C ^ 2 + d * (nF - mC) + C * Fθ - F * Cθ ≤ 0)
    (hM : |nF| + |mC| + |Fθ| + |Cθ| ≤ ME) :
    d + |F| + |C| ≤ 3 * ME := by
  exact NullPenrose.BochnerFit.bochner_max ⟨hd, hboch, hM⟩

/-! ## Terminal cost, Lorentz boost and sharpness (Sections 2 and 6) -/

/-- **Terminal cost of the forced tail (eq. (20)).** For `Z, du` in a real inner product space and
`R̃ = T + u > 0`, `∫_T^∞ |R̃² Z/(s+u)² - du/(s+u)|² ds = |du|²/R̃ - ⟨Z, du⟩ + R̃|Z|²/3 ≥ R̃|Z|²/12`. -/
theorem terminal_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z du : E) {T u : ℝ} (hR : 0 < T + u) :
    let cost : ℝ := ∫ s in Ioi T, ‖((T + u) ^ 2 / (s + u) ^ 2) • Z - (1 / (s + u)) • du‖ ^ 2
    cost = ‖du‖ ^ 2 / (T + u) - inner ℝ Z du + (T + u) * ‖Z‖ ^ 2 / 3 ∧
      (T + u) * ‖Z‖ ^ 2 / 12 ≤ cost := by
  intro cost
  have h := NullPenrose.FiniteInequality.terminal_cost Z du hR
  exact ⟨h, (NullPenrose.FiniteInequality.terminal_cost_ge Z du hR).trans_eq h.symm⟩

/-- **Lorentz boost maximization.** If `m > 0` and `𝓔 - ⟨v, 𝐃⟩ ≥ m √(1 - |v|²)` for every
`v ∈ ℝ³` with `|v| < 1`, then `𝓔 ≥ √(|𝐃|² + m²)`. -/
theorem lorentz_boost_mass_bound {En m : ℝ} {Dv : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m)
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ < 1 →
      m * Real.sqrt (1 - ‖v‖ ^ 2) ≤ En - inner ℝ v Dv) :
    Real.sqrt (‖Dv‖ ^ 2 + m ^ 2) ≤ En := by
  exact NullPenrose.FiniteInequality.lorentz_invariant_mass_bound hm h

/-- **Sharpness of `τ = 1/3` (eq. (64)).** With sphere average `⟨φ⟩ = ½ ∫_{-1}^1 φ`, family
`f = 1 + εx`, area radius `a∘(ε) = √⟨f⁴⟩`, correction `W(ε, T) = ⟨9ε² f⁶ (1-x²)/(T+f²)³⟩` and
`2𝓔_τ = 1 + ε² + (τ - 1/3) W`: `(⟨1 + 2ε² - 3ε²x²⟩)² - ⟨f⁴⟩ = 4ε⁴/5`; `2𝓔_{1/3} > a∘` for `ε ≠ 0`;
and for every `τ < 1/3` and `T > 0`, all sufficiently small `ε ≠ 0` satisfy `2𝓔_τ < a∘`. -/
theorem tau_one_third_sharp :
    let avg : (ℝ → ℝ) → ℝ := fun φ => 1 / 2 * ∫ x in (-1 : ℝ)..1, φ x
    let aCirc : ℝ → ℝ := fun ε => Real.sqrt (avg fun x => (1 + ε * x) ^ 4)
    let W : ℝ → ℝ → ℝ := fun ε T =>
      avg fun x => 9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) / (T + (1 + ε * x) ^ 2) ^ 3
    let twoE : ℝ → ℝ → ℝ → ℝ := fun τ ε T => 1 + ε ^ 2 + (τ - 1 / 3) * W ε T
    (∀ ε : ℝ, (avg fun x => 1 + 2 * ε ^ 2 - 3 * ε ^ 2 * x ^ 2) ^ 2 -
        avg (fun x => (1 + ε * x) ^ 4) = 4 * ε ^ 4 / 5) ∧
      (∀ ε T : ℝ, twoE (1 / 3) ε T = 1 + ε ^ 2 ∧ (ε ≠ 0 → aCirc ε < twoE (1 / 3) ε T)) ∧
      (∀ τ T : ℝ, τ < 1 / 3 → 0 < T → ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        twoE τ ε T < aCirc ε) := by
  intro avg aCirc W twoE
  exact ⟨NullPenrose.FiniteInequality.quartic_excess,
    NullPenrose.FiniteInequality.tau_one_third_sharp.1,
    NullPenrose.FiniteInequality.tau_one_third_sharp.2⟩

end NullPenrose.Challenge
