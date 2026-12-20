module

public import NullPenrose.ShearedComplete.Rigidity
public import NullPenrose.ShearedComplete.Sharpness
public import NullPenrose.ShearedComplete.ZeroImpactWitness
public import NullPenrose.ShearedComplete.ShearedWitness

/-!
# Sheared nonzero impact, full rigidity, non-constant delay and `ν > 0` sharpness

The four results, with their sources under `NullPenrose/ShearedComplete/`:

* **Sheared generators at nonzero impact, derived** (`DiagRay`, `ExplicitSheared`,
  `ShearedWitness`). For the sheared generator `E = diag(s + u - μm², s + u)` in the adapted
  frame of `b`, every per-ray quantity of the pairing of `eq:transport` with `X = k_a b` is
  computed from the coframe: `Y`, `V`, `𝔴_* = m_* b`, `Z_s = (s + u)k_a b`, `lin`, `Ξ`, `M⁺`. The
  identities `leibniz`, `lin_eq`, `exchange` and `rho` (the latter by a two-piece primitive across
  the break) are theorems, so `ExplicitShearedSkyCone.toSheared` builds a `ShearedSkyCone` and a
  `SolvedNonzeroImpactCone`. One cone (`sheared_nonzero_impact`) has `b ≠ 0`, genuinely sheared
  generators, a nonzero tangent current, both fitting equations solved, and `a∘ < 2𝓔_*`.
  A round cone with a tangent current is `round_tangent_current`.
* **Full rigidity** (`Rigidity`): `SquaresHyp.rigidity_full` and, for fitted round cones,
  `RoundSkyCone.rigidity_schwarzschild`: equality forces `b ≡ 0`, `u ≡ a∘`, `p₀ ≡ 0`, `C ≡ 0`,
  `𝔴 ≡ 0` (`schwarzschild_rigidity`).
* **A non-constant-delay zero-impact witness** (`ZeroImpactWitness`): a general sheared
  `ShearCone` with `u = 1 + cos θ/8`, focusing, nonzero shear and connection, solving `eq:fit`
  with `a∘ < 2𝓔_*` (`nonconstant_zero_impact`).
* **Sharpness of `τ = 1/3` for every `ν ≥ 0`** and monotonicity in `τ` (`Sharpness`):
  `tau_sharp`, `energy_mono`, `mass_mono`.
-/

@[expose] public section

namespace NullPenrose.ShearedNonzeroImpactComplete

noncomputable section

open Real MeasureTheory Set
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.FiniteInequality
open NullPenrose.ShearedComplete

/-- **Sheared generators at a nonzero impact field, with every field derived**: a solved
nonzero-impact cone with `b ≠ 0`, a genuinely sheared generator (`β(0) ≠ 0`), `ζ ≠ 0`, and
`a∘ < 2𝓔_*`. -/
theorem sheared_nonzero_impact : ∃ C : NonzeroImpactFull.SolvedNonzeroImpactCone,
    (∃ x : V3, x ⬝ᵥ x = 1 ∧ C.b x ≠ 0) ∧ (∃ ω, (C.ray ω).X.β 0 ≠ 0) ∧ C.ζ ≠ 0 ∧
    C.toFitted.aC < C.toFitted.Estar2 :=
  ShearedWitness.exists_sheared_nonzero_impact_cone

/-- **The explicit form**: the same cone as an `ExplicitShearedSkyCone`, whose current `𝔴` is
tangent to the sphere and nonzero. -/
theorem explicit_sheared_nonzero_impact : ∃ C : ExplicitShearedSkyCone,
    (∃ x : V3, x ⬝ᵥ x = 1 ∧ C.b x ≠ 0) ∧ (∃ ω, (C.ray ω).X.β 0 ≠ 0) ∧
    (∀ s ω, C.w s ω ⬝ᵥ nVec ω.1 ω.2 = 0) ∧ (∃ s ω, C.w s ω ≠ 0) ∧ C.ζ ≠ 0 ∧
    C.toSolved.toFitted.aC < C.toSolved.toFitted.Estar2 :=
  ShearedWitness.exists_explicit_sheared_cone

/-- **A round solved cone at `b ≠ 0` with a global tangent current nonzero somewhere.** -/
theorem round_tangent_current : ∃ C : RoundSkyCone,
    (∃ x : V3, x ⬝ᵥ x = 1 ∧ C.b x ≠ 0) ∧ (∀ ω, C.Cv ω ⬝ᵥ nVec ω.1 ω.2 = 0) ∧
    (∃ ω, C.Cv ω ≠ 0) ∧ (∃ F : V3 → V3, ContDiff ℝ 2 F ∧ ∀ ω, C.Cv ω = F (nVec ω.1 ω.2)) ∧
    C.ζ = 0 ∧ C.toSolved.toFitted.aC ≤ C.toSolved.toFitted.Estar2 :=
  ShearedWitness.exists_round_tangent_current

/-- **Schwarzschild rigidity for fitted round cones**: `2𝓔_* = a∘` forces `b ≡ 0` on the sphere,
`u ≡ a = a∘`, `ζ = 0`, and `p₀`, the current `C`, the flat energy and `𝔴` all vanish. -/
theorem schwarzschild_rigidity (C : RoundSkyCone)
    (heq : C.toSolved.toFitted.Estar2 = C.toSolved.toFitted.aC) :
    C.a = C.toSolved.toFitted.aC ∧ C.ζ = 0 ∧ (∀ x : V3, x ⬝ᵥ x = 1 → C.b x = 0) ∧
    (∀ ω : ℝ × ℝ, C.u (nVec ω.1 ω.2) = C.toSolved.toFitted.aC) ∧
    (∀ ω ∈ skyDomain, C.p0 ω = 0) ∧ (∀ ω ∈ skyDomain, C.Cv ω = 0) ∧
    (∀ ω ∈ skyDomain, C.Cflat ω = 0) ∧
    (∀ ω ∈ skyDomain, ∀ s, RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s = 0) :=
  C.rigidity_schwarzschild heq

/-- **A sheared zero-impact witness with non-constant delay**: `u` non-constant on the sphere,
`𝔴 ≠ 0`, shear `σ² > 0` up to the break, `j > 0` somewhere, both fitting equations, and
`a∘ < 2𝓔_*`. -/
theorem nonconstant_zero_impact : ∃ C : GeneralCoframeReduction.ShearCone,
    (∃ ω ω', (C.ray ω).u ≠ (C.ray ω').u) ∧ (∃ ω s, C.w ω s ≠ 0) ∧
    (∀ ω, ∀ s ∈ Icc 0 (C.ray ω).T, 0 < (C.ray ω).σ2 s) ∧
    (∀ ω s, (C.ray ω).T < s → (C.ray ω).σ2 s = 0) ∧ (∃ ω s, 0 < (C.ray ω).j s) ∧
    C.a = 1 ∧ C.ζ = ((-1 / 16 : ℝ) : ℂ) ∧ (∀ ω, (C.ray ω).Tα C.a - 1 = C.ζ) ∧
    ∫ ω, (C.ray ω).u ∂skyProb = C.a ∧ C.aC < C.Estar2 :=
  exists_shearCone_nonconstant

/-- **`τ = 1/3` is sharp for every `ν ≥ 0`**: below `1/3` the rescaled family violates the
inequality, and at `τ = 1/3` it holds strictly for `0 < |ε| < 1`. -/
theorem tau_sharp (ν : ℝ) (hν : 0 ≤ ν) :
    (∀ τ : ℝ, τ < 1 / 3 → ∃ δ T ε : ℝ, 0 < δ ∧ 0 < T ∧ 0 < |ε| ∧ |ε| < 1 ∧
      avg (fun x => dens7 τ ν δ ε T x) <
        Real.sqrt (avg fun x => r7 δ ε 0 x ^ 2) +
          ν * Real.sqrt (avg fun x => r7 δ ε 0 x ^ 2) ^ 3) ∧
    (∀ δ T ε : ℝ, 0 < δ → 0 < T → 0 < |ε| → |ε| < 1 →
      Real.sqrt (avg fun x => r7 δ ε 0 x ^ 2) + ν * Real.sqrt (avg fun x => r7 δ ε 0 x ^ 2) ^ 3 <
        avg (fun x => dens7 (1 / 3) ν δ ε T x)) :=
  tau_one_third_sharp_pos_nu ν hν

end

end NullPenrose.ShearedNonzeroImpactComplete
