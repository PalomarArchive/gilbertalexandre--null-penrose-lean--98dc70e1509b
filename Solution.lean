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
its value `4/(27 a²) = 1/d_c²` at the photon sphere `R = 3a/2`, where it is attained. This is
what makes every impact `d < d_c` strictly subcritical along the whole ray. -/
theorem photon_sphere_inequality {a : ℝ} (ha : 0 < a) :
    (∀ R : ℝ, a ≤ R → (1 - a / R) / R ^ 2 ≤ 4 / (27 * a ^ 2)) ∧
      (1 - a / (3 * a / 2)) / (3 * a / 2) ^ 2 = 4 / (27 * a ^ 2) := by
  exact ⟨fun R hR => NullPenrose.Schwarzschild.photon_sphere ha hR, NullPenrose.Schwarzschild.photon_sphere_attained ha⟩

/-- **Ray identities (eq. (31)).** Along a strictly subcritical
comparison ray `R' = D(R)`, with `g = R D(R)`, `k = a/R³` and `λ = 3 a d²/(2R⁵)`:
`f' = k g`, `g' = 1 - k d²/2` and `g'' = λ g`. -/
theorem ray_identities {a d : ℝ} {R : ℝ → ℝ} (ha : 0 < a) (hd0 : 0 ≤ d)
    (hd : d < 3 * Real.sqrt 3 / 2 * a) (hge : ∀ s, a ≤ R s)
    (hR : ∀ s, HasDerivAt R (Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2)) s) (s : ℝ) :
    HasDerivAt (fun s => 1 - a / R s)
        (a / R s ^ 3 * (R s * Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2))) s ∧
      HasDerivAt (fun s => R s * Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2))
        (1 - a / R s ^ 3 * d ^ 2 / 2) s ∧
      deriv (deriv fun s => R s * Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2)) s =
        3 * a * d ^ 2 / (2 * R s ^ 5) *
          (R s * Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2)) := by
  have hr : NullPenrose.Schwarzschild.IsRay a d R := ⟨ha, hd0, hd, hge, hR⟩
  exact ⟨hr.hasDerivAt_f s, hr.hasDerivAt_g s, hr.deriv2_g s⟩

/-- **Photon-sphere delay (eq. (33) and Lemma 9, eq. (60)).** For strictly subcritical impact
let `c = a - ∫_a^∞ (1/D(R) - 1) dR` be the intercept of the comparison ray. Then `c ≤ a`; the
travel time across `[a, 2a]` diverges logarithmically at the photon sphere,
`∫_a^{2a} dR/D(R) ≥ (a/2) log(1/Δ_c)`; and consequently the delay ratio controls the distance
to criticality, `log(1/Δ_c)/2 ≤ 1 + (a - c)/a`. -/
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

/-- **The radial kernel `L` (eq. (33) and Lemma 9, eq. (60)).** For strictly subcritical impact, the kernel
`L = ∫_a^∞ f(R) / (R² D(R)³) dR` satisfies `1/(2a) ≤ L ≤ 1/(Δ_c^{3/2} a)`, and near the photon
sphere (`Δ_c ≤ 3/4`) it diverges at least like `8/(343 a Δ_c)`. -/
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
`l(R) = ∫_a^R f/(t² D³) dt`, `L = l(∞)`, travel time `s(R) = ∫_a^R dt/D(t)` and trace kernel
`K = a/R³ + 3 a d² D l / R⁴`, the normalized first moment `∫_a^∞ K s dR/(D L)` is at least
`(a/32) log(1/Δ_c)` whenever `0 < Δ_c ≤ 1/1000`. -/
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

/-- **Conformal splitting of a real `2 × 2` matrix.** Identify `ℝ²` with `ℂ` by
`v ↦ v₀ + i v₁`, and put `N⁺ = (N₀₀ + N₁₁ + i(N₁₀ - N₀₁))/2`,
`N⁻ = (N₀₀ - N₁₁ + i(N₁₀ + N₀₁))/2`. Then `N` acts as `ξ ↦ N⁺ ξ + N⁻ ξ̄`, and
`det N = |N⁺|² - |N⁻|²`. -/
theorem conformal_splitting (N : Matrix (Fin 2) (Fin 2) ℝ) :
    let Np : ℂ := ⟨(N 0 0 + N 1 1) / 2, (N 1 0 - N 0 1) / 2⟩
    let Nm : ℂ := ⟨(N 0 0 - N 1 1) / 2, (N 1 0 + N 0 1) / 2⟩
    (∀ v : Fin 2 → ℝ, (⟨(N *ᵥ v) 0, (N *ᵥ v) 1⟩ : ℂ) =
        Np * ⟨v 0, v 1⟩ + Nm * (starRingEnd ℂ) ⟨v 0, v 1⟩) ∧
      N.det = Complex.normSq Np - Complex.normSq Nm := by
  intro Np Nm
  exact ⟨NullPenrose.Matrix2x2.toC_mulVec N, NullPenrose.Matrix2x2.det_eq N⟩

/-- **Break jump (Lemma 5).** Let `J` be the rotation by `π/2` and `cof E` the cofactor matrix
of a coframe `E`. For every symmetric trace-free `S`, `J (S E) J = S cof(E)` (the jump of the
transported coframe across the join), and the complex-linear part `S⁺` vanishes, so the jump
carries no Dirac atom in the conformal part. -/
theorem break_jump {S : Matrix (Fin 2) (Fin 2) ℝ} (hsymm : S 0 1 = S 1 0)
    (htr : S 0 0 + S 1 1 = 0) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * (S * E) * !![0, -1; 1, 0] =
        S * !![E 1 1, -E 1 0; -E 0 1, E 0 0] ∧
      (⟨(S 0 0 + S 1 1) / 2, (S 1 0 - S 0 1) / 2⟩ : ℂ) = 0 := by
  have hS : NullPenrose.Matrix2x2.SymTF S := And.intro hsymm htr
  exact ⟨NullPenrose.Matrix2x2.seam_jump_general hS E, NullPenrose.Matrix2x2.plus_eq_zero hS⟩

/-! ## The radial Dirichlet form: orthogonality and capacity (Section 4.2, eqs. (43)–(45)) -/

/-- **Orthogonality `𝒬(H₀, v) = 0`.** Let `F, G > 0` on `(0, ∞)`, let `l` be a primitive of
`F/G²`, and `H₀ = G l / L`, so that the weight `(G²/F)(H₀/G)' = (G²/F) · F/(G² L)` is the
constant `1/L`. Then for every complex `v` with `v(0) = 0`, `v → 0` at infinity and integrable
derivative `w = v'`, the pairing `∫_0^∞ (G²/F)(H₀/G)' w` vanishes. -/
theorem dirichlet_orthogonality {F G l : ℝ → ℝ} {Lc : ℝ} {v w : ℝ → ℂ} (hL : Lc ≠ 0)
    (hF : ∀ s, 0 < s → 0 < F s) (hG : ∀ s, 0 < s → 0 < G s)
    (hlv : ∀ s, 0 < s → HasDerivAt l (F s / G s ^ 2) s)
    (hv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt v (w s) s) (hv0 : ContinuousWithinAt v (Ici 0) 0)
    (hvz : v 0 = 0) (hvinf : Tendsto v atTop (𝓝 0)) (hw : IntegrableOn w (Ioi 0)) :
    ∫ s in Ioi (0 : ℝ), ((G s ^ 2 / F s * (F s / (G s ^ 2 * Lc)) : ℝ) : ℂ) * w s = 0 := by
  exact NullPenrose.Green.Q_orthogonal hL hF hG hlv hv hv0 hvz hvinf hw

/-- **Capacity `𝒬(H₀) = 1/L`.** With `F, G > 0` on `(0, ∞)` and
`L = ∫_0^∞ F/G² ≠ 0`, the Dirichlet energy `∫_0^∞ (G²/F) ((H₀/G)')²` of `H₀ = G l / L`, whose
weighted derivative is `(H₀/G)' = F/(G² L)`, equals `1/L`. -/
theorem dirichlet_capacity {F G : ℝ → ℝ} {Lc : ℝ} (hF : ∀ s, 0 < s → 0 < F s)
    (hG : ∀ s, 0 < s → 0 < G s) (hLdef : Lc = ∫ s in Ioi (0 : ℝ), F s / G s ^ 2)
    (hL : Lc ≠ 0) :
    ∫ s in Ioi (0 : ℝ), G s ^ 2 / F s * (F s / (G s ^ 2 * Lc)) ^ 2 = 1 / Lc := by
  exact NullPenrose.Green.Q_capacity hF hG hLdef hL

/-! ## The Picone factorization (proof of Proposition 7) -/

/-- **Pointwise Picone potential.** Along a strictly subcritical comparison ray, let `r > 0`
satisfy the focusing equation `r'' = (-σ² - j) r`, put `h₀ = r √f` and
`δ = h₀'/h₀ - g'/g = r'/r + f'/(2f) - g'/g`. Then wherever `f > 0`,
`δ² - (f/h₀²)(h₀² δ/f)' - σ² = j + (3/4)((f'/f)² + d² k²/f)`.
Here `(h₀²δ/f)' = (r²δ)'` is written out explicitly using `f' = k g`,
`f'' = 2U - (3/2) d² k²` with `U = f λ - k (1 - k d²/2)`, `g' = 1 - k d²/2` and `g'' = λ g`. -/
theorem picone_pointwise {a d : ℝ} {R r r₁ r₂ σ2 j : ℝ → ℝ} (ha : 0 < a) (hd0 : 0 ≤ d)
    (hd : d < 3 * Real.sqrt 3 / 2 * a) (hge : ∀ s, a ≤ R s)
    (hR : ∀ s, HasDerivAt R (Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2)) s) (s : ℝ) :
    let F : ℝ → ℝ := fun s => 1 - a / R s
    let G : ℝ → ℝ := fun s => R s * Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2)
    let k : ℝ → ℝ := fun s => a / R s ^ 3
    let lam : ℝ → ℝ := fun s => 3 * a * d ^ 2 / (2 * R s ^ 5)
    let F1 : ℝ → ℝ := fun s => k s * G s
    let G1 : ℝ → ℝ := fun s => 1 - k s * d ^ 2 / 2
    let U : ℝ → ℝ := fun s => F s * lam s - k s * (1 - k s * d ^ 2 / 2)
    let F2 : ℝ → ℝ := fun s => 2 * U s - 3 / 2 * d ^ 2 * k s ^ 2
    let h0 : ℝ → ℝ := fun s => r s * Real.sqrt (F s)
    let δ : ℝ → ℝ := fun s => r₁ s / r s + F1 s / (2 * F s) - G1 s / G s
    let δ1 : ℝ → ℝ := fun s =>
      (r₂ s * r s - r₁ s * r₁ s) / r s ^ 2 +
        (F2 s * (2 * F s) - F1 s * (2 * F1 s)) / (2 * F s) ^ 2 -
        (lam s * G s * G s - G1 s * G1 s) / G s ^ 2
    let Ψ1 : ℝ → ℝ := fun s => 2 * r s * r₁ s * δ s + r s ^ 2 * δ1 s
    0 < F s → 0 < r s → r₂ s = (-σ2 s - j s) * r s →
      δ s ^ 2 - F s / h0 s ^ 2 * Ψ1 s - σ2 s =
        j s + 3 / 4 * ((F1 s / F s) ^ 2 + d ^ 2 * k s ^ 2 / F s) := by
  intro F G k lam F1 G1 U F2 h0 δ δ1 Ψ1 hf hrs hfocus
  exact NullPenrose.Picone.picone_pointwise (r := r) (r₁ := r₁) (r₂ := r₂)
    ⟨ha, hd0, hd, hge, hR⟩ hf hrs hfocus

/-- **Integrated Picone identity.** In the setting of `picone_pointwise`, for a differentiable
complex test field `Y₀` with derivative `Y₀'` and an angular frequency `ω`, on any interval
`[s₀, s₁]` where `f > 0` and `r > 0`,
`∫ (1/f){|(∂ - iω - g'/g) Y₀|² - σ²|Y₀|²} = ∫ bulk + [δ |Y₀|²/f]_{s₀}^{s₁}`, where the bulk
`(h₀²/f)|𝔇(Y₀/h₀)|² + (|Y₀|²/f)(j + (3/4)((f'/f)² + d²k²/f))` is non-negative when `j ≥ 0`
(here `𝔇 = ∂ - iω`). Both integrands are assumed interval integrable. -/
theorem picone_integrated {a d : ℝ} {R r r₁ r₂ σ2 j ω : ℝ → ℝ} {Y Y' : ℝ → ℂ} {s₀ s₁ : ℝ}
    (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < 3 * Real.sqrt 3 / 2 * a) (hge : ∀ s, a ≤ R s)
    (hR : ∀ s, HasDerivAt R (Real.sqrt (1 - (1 - a / R s) * d ^ 2 / R s ^ 2)) s)
    (hr0 : ∀ s, HasDerivAt r (r₁ s) s) (hr1 : ∀ s, HasDerivAt r₁ (r₂ s) s) :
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
    s₀ ≤ s₁ → (∀ s ∈ Icc s₀ s₁, 0 < F s) → (∀ s ∈ Icc s₀ s₁, 0 < r s) →
      (∀ s, r₂ s = (-σ2 s - j s) * r s) → (∀ s, HasDerivAt Y (Y' s) s) →
      IntervalIntegrable lhs volume s₀ s₁ → IntervalIntegrable bulk volume s₀ s₁ →
      ∫ s in s₀..s₁, lhs s = (∫ s in s₀..s₁, bulk s) + (flux s₁ - flux s₀) := by
  intro F G k F1 G1 h0 h0' δ lhs bulk flux hle hf hrs hfocus hY hL hB
  exact NullPenrose.Picone.picone_integrated (σ2 := σ2) (j := j) (ω := ω)
    ⟨ha, hd0, hd, hge, hR⟩ hr0 hr1 hle hf hrs hfocus hY hL hB

/-! ## Dominant energy and the matter square (eq. (5), Theorem 8) -/

/-- **Dominant-energy cone.** If `j, e ≥ 0` and the momentum density satisfies
`|J_m|² ≤ 4 j e`, then `e - ⟨J_m, V⟩ + j |V|² ≥ 0` for every vector `V` in a real inner product
space. -/
theorem dominant_energy_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j e : ℝ} {Jm V : E} (hj : 0 ≤ j) (he : 0 ≤ e) (hJ : ‖Jm‖ ^ 2 ≤ 4 * j * e) :
    0 ≤ e - inner ℝ Jm V + j * ‖V‖ ^ 2 := by
  exact NullPenrose.Squares.cone_nonneg hj he hJ

/-- **Matter square.** With `Y₀ = √η v̂` and `r = √η |α|` (`η > 0`, `α ≠ 0`, `f ≠ 0`), the
matter terms combine into one square:
`(j/f)|Y₀ + f r α/|α||² = j|Y₀|²/f + 2 j η Re(v̂̄ α) + f j r²`. -/
theorem matter_square (j f η : ℝ) (vhat α : ℂ) (hη : 0 < η) (hα : α ≠ 0) (hf : f ≠ 0) :
    j / f * Complex.normSq ((Real.sqrt η : ℂ) * vhat +
        ((f * (Real.sqrt η * ‖α‖) / ‖α‖ : ℝ) : ℂ) * α) =
      j * Complex.normSq ((Real.sqrt η : ℂ) * vhat) / f +
        2 * j * η * ((starRingEnd ℂ) vhat * α).re + f * j * (Real.sqrt η * ‖α‖) ^ 2 := by
  exact NullPenrose.Squares.matter_square j f η vhat α hη hα hf

/-! ## Bochner maximum algebra (Lemma 10, eq. (63)) -/

/-- **Bochner bound at a maximum.** Suppose that at a maximum of the impact `d = |b| ≥ 0` the
sphere Bochner identity gives
`d² + F² + C² + d(n_xF - m_xC) + C F_ϑ - F C_ϑ ≤ 0`, and the source derivatives are bounded by
`|n_xF| + |m_xC| + |F_ϑ| + |C_ϑ| ≤ M_E`. Then `d + |F| + |C| ≤ 3 M_E`, a bound independent of
the horizon radius and of the distance to the photon sphere. -/
theorem bochner_maximum {d F C nF mC Fθ Cθ ME : ℝ} (hd : 0 ≤ d)
    (hboch : d ^ 2 + F ^ 2 + C ^ 2 + d * (nF - mC) + C * Fθ - F * Cθ ≤ 0)
    (hM : |nF| + |mC| + |Fθ| + |Cθ| ≤ ME) :
    d + |F| + |C| ≤ 3 * ME := by
  exact NullPenrose.BochnerFit.bochner_max ⟨hd, hboch, hM⟩

/-! ## Terminal cost, Lorentz boost and sharpness (Sections 2 and 6) -/

/-- **Terminal cost of the forced tail (eq. (20)).** For vectors `Z, du` in a real inner product
space and `R̃ = T + u > 0`, the appended tail `s ↦ s + u` costs exactly
`∫_T^∞ |R̃² Z/(s+u)² - du/(s+u)|² ds = |du|²/R̃ - ⟨Z, du⟩ + R̃|Z|²/3`, and this cost is at
least `R̃|Z|²/12`: square completion over the graph only recovers `1/4` of the `1/3`. -/
theorem terminal_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z du : E) {T u : ℝ} (hR : 0 < T + u) :
    let cost : ℝ := ∫ s in Ioi T, ‖((T + u) ^ 2 / (s + u) ^ 2) • Z - (1 / (s + u)) • du‖ ^ 2
    cost = ‖du‖ ^ 2 / (T + u) - inner ℝ Z du + (T + u) * ‖Z‖ ^ 2 / 3 ∧
      (T + u) * ‖Z‖ ^ 2 / 12 ≤ cost := by
  intro cost
  have h := NullPenrose.FiniteInequality.terminal_cost Z du hR
  exact ⟨h, (NullPenrose.FiniteInequality.terminal_cost_ge Z du hR).trans_eq h.symm⟩

/-- **Lorentz boost maximization.** If `m > 0` and the boosted energy bound
`𝓔 - ⟨v, 𝐃⟩ ≥ m √(1 - |v|²)` holds for every velocity `v ∈ ℝ³` with `|v| < 1`, then
`𝓔 ≥ √(|𝐃|² + m²)`: the invariant mass of the energy–momentum vector `(𝓔, 𝐃)` is at least
`m`. -/
theorem lorentz_boost_mass_bound {En m : ℝ} {Dv : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m)
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ < 1 →
      m * Real.sqrt (1 - ‖v‖ ^ 2) ≤ En - inner ℝ v Dv) :
    Real.sqrt (‖Dv‖ ^ 2 + m ^ 2) ≤ En := by
  exact NullPenrose.FiniteInequality.lorentz_invariant_mass_bound hm h

/-- **Sharpness of the coefficient `τ = 1/3` (eq. (64)).** Average over the sphere through the
height coordinate `x ∈ [-1, 1]` (`⟨φ⟩ = ½ ∫_{-1}^1 φ`), take the axisymmetric family
`f = 1 + εx` with area radius `a∘(ε) = √⟨f⁴⟩`, correction `W(ε, T) = ⟨9ε² f⁶ (1-x²)/(T+f²)³⟩`
at separation `T`, and doubled energy `2𝓔_τ = 1 + ε² + (τ - 1/3) W`. Then:

* the quartic excess is `(⟨1 + 2ε² - 3ε²x²⟩)² - ⟨f⁴⟩ = 4ε⁴/5`;
* at `τ = 1/3`, `2𝓔_{1/3} = 1 + ε²` and the bound `2𝓔 ≥ a∘` holds strictly for `ε ≠ 0`;
* for every `τ < 1/3` and every `T > 0`, all sufficiently small `ε ≠ 0` violate it. -/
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
