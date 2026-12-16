# NullPenrose

Lean 4 (`v4.36.0`) / Mathlib formalization accompanying the preprint
*A Penrose inequality on a single null hypersurface* by Gilbert Alexandre
([doi:10.5281/zenodo.25190377](https://doi.org/10.5281/zenodo.25190377)),
packaged for the [Palomar Registry](https://palomar-registry.org/).

## Mathematical overview

The preprint bounds the area `4π a∘²` of a sphere with one nonnegative transverse null
expansion by observations on a later sphere of the same expanding null hypersurface. In four
spacetime dimensions with cosmological constant `-3ν ≤ 0`, the energy and momentum of the later
sphere, computed from its metric, expansions and normal connection with the sharp coefficient
`τ = 1/3`, have invariant mass at least `(a∘ + ν a∘³)/2` (Theorem 1). The proof compares each
generator with a subcritical Schwarzschild null ray, transports a pair of axes along it, and
proves a sum-of-squares identity (Theorem 8) after fitting the comparison on the whole sky.

This repository proves the finite-dimensional and one-variable core of that argument
unconditionally, and assembles Theorems 8 and 1 conditionally on explicitly named analytic
inputs. Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`;
there is no `sorry` outside the deliberate statement placeholders of `Challenge.lean`, no
`native_decide` and no custom axiom.

## Repository map

| Path | Content |
|---|---|
| `Challenge.lean` | The trusted statement surface: 17 advertised theorems, stated with Lean core and Mathlib only, each proved by `sorry` |
| `Solution.lean` | The same 17 statements, proved from `NullPenrose` by short bridge proofs |
| `comparator.json` | Configuration for `lake comparator` |
| `NullPenrose/` | The proof development (table below) |
| `NullPenrose/AxiomAudit.lean` | 62 `#guard_msgs in #print axioms` checks; the build fails if any audited axiom set changes |
| `formalization.yaml` | Palomar metadata (v0.4): scope, provenance, automation, fidelity and alignment |
| `docbuild/` | Nested doc-gen4 project |

| Module | Content |
|---|---|
| `Schwarzschild` | Photon-sphere inequality, subcritical positivity, ray identities eqs. (31)–(32), intercept `c ≤ a`, `c(a,0) = a`, `a - c ≤ 2d²/a`, `s(2a) ≥ (a/2) log(1/Δ_c)`, `1/(2a) ≤ L ≤ Δ_c^{-3/2}/a`, `L ≥ 8/(343 a Δ_c)`, trace-kernel moment eq. (62) |
| `Matrix2x2` | `det N = \|N⁺\|² - \|N⁻\|²`, `J S J = S`, `S⁺ = 0`, break jump (`seam_jump`, `seam_jump_general`), `(det E)''`, slot identities eq. (52) |
| `Green` | Green primitive `V_x` (eqs. (47)–(48)), orthogonality `𝒬(H₀, v) = 0`, capacity `𝒬(H₀) = 1/L`, Dirichlet kernel |
| `Picone` | Pointwise Picone potential, total-derivative and integrated identities, boundary-flux limits |
| `Squares` | Dominant-energy cone, matter square, capacity shift, conditional Theorem 8 (`thm_squares`), `2𝓔_* ≥ a∘`, rigidity |
| `BochnerFit` | Bochner maximum bound, conditional a priori confinement of Lemma 10, round moment and round seed |
| `FiniteInequality` | Tail cost eq. (20), power mean and final step of Lemma 3, Lorentz boost, conditional Theorem 1 (`thm_finite_inequality`), sharpness of `τ = 1/3` (eq. (64)) |

## Advertised statements

All names are in the namespace `NullPenrose.Challenge`.

| Theorem | Manuscript | Statement |
|---|---|---|
| `photon_sphere_inequality` | §4.1 | `(1 - a/R)/R² ≤ 4/(27a²)` for `R ≥ a`, with equality at `R = 3a/2` |
| `ray_identities` | eq. (31) | `f' = kg`, `g' = 1 - kd²/2`, `g'' = λg` along a subcritical ray |
| `photon_sphere_delay` | eq. (33), Lemma 9 eq. (60) | `c ≤ a`, `∫_a^{2a} dR/D ≥ (a/2) log(1/Δ_c)`, `log(1/Δ_c)/2 ≤ 1 + (a - c)/a` |
| `kernel_L_bounds` | eq. (33), Lemma 9 eq. (60) | `1/(2a) ≤ L ≤ 1/(Δ_c^{3/2} a)`, and `L ≥ 8/(343 a Δ_c)` when `Δ_c ≤ 3/4` |
| `trace_moment_log_divergence` | Lemma 9 eq. (62) | `∫ K s dR/(D L) ≥ (a/32) log(1/Δ_c)` when `Δ_c ≤ 1/1000` |
| `conformal_splitting` | §§3–4.2 | `N ξ = N⁺ξ + N⁻ξ̄` and `det N = \|N⁺\|² - \|N⁻\|²` |
| `break_jump` | Lemma 5 | `J (S E) J = S cof E` and `S⁺ = 0` for symmetric trace-free `S` |
| `dirichlet_orthogonality` | §4.2 eqs. (43)–(45) | `𝒬(H₀, v) = 0` |
| `dirichlet_capacity` | §4.2 eqs. (43)–(45) | `𝒬(H₀) = 1/L` |
| `picone_pointwise` | proof of Prop. 7 | `δ² - (f/h₀²)(h₀²δ/f)' - σ² = j + (3/4)((f'/f)² + d²k²/f)` |
| `picone_integrated` | proof of Prop. 7 | `∫ lhs = ∫ bulk + [δ\|Y₀\|²/f]` along a ray |
| `dominant_energy_cone` | eq. (5) | `e - ⟨J_m, V⟩ + j\|V\|² ≥ 0` when `\|J_m\|² ≤ 4je` |
| `matter_square` | Theorem 8, eq. (53) | Matter terms combine into one square |
| `bochner_maximum` | Lemma 10 eq. (63) | `d + \|F\| + \|C\| ≤ 3 M_E` |
| `terminal_cost` | eq. (20) | Exact tail cost and its lower bound `R̃\|Z\|²/12` |
| `lorentz_boost_mass_bound` | §6 | Boosted bounds for all `\|v\| < 1` give `𝓔 ≥ √(\|𝐃\|² + m²)` |
| `tau_one_third_sharp` | §6 eq. (64) | Quartic excess `4ε⁴/5`; `τ = 1/3` holds strictly and every `τ < 1/3` fails |

`Challenge.lean` introduces no definitions. Recurring expressions are abbreviated with local
`let` bindings inside the statements. Comparator therefore compares the statements against
Lean core and Mathlib alone.

## Formalization boundary

| | Scope |
|---|---|
| Proved unconditionally | Everything advertised in `Challenge.lean`, plus the remaining results in the module table that are not marked conditional, e.g. the Green primitive, slot identities, boundary-flux limits and the power mean |
| Conditional (explicit hypotheses) | `Squares.thm_squares` (Theorem 8) and `FiniteInequality.thm_finite_inequality` (Theorem 1) are algebraic assemblies over an abstract probability space of sky directions. Propositions 6 and 7, the sphere integrations by parts (eq. (50), Stokes), the fitting equations (51) and the capacity, cross, expansion, Picone and matter identities are fields of `SquaresHyp`. `p₀, 𝒞, 𝒢 ≥ 0`, `L > 0`, the identity (14) and `⟨u²⟩ ≥ a∘²` are hypotheses of `thm_finite_inequality`. `BochnerFit.FitData.bochner_apriori_confinement` (Lemma 10) assumes eq. (63) through `BochnerMax`, the trace-source formula and the upper bounds (61) |
| Prose only | The null constraints, Lemmas 2, 3 (except its final inequality) and 5 (except the jump algebra), the Leray–Schauder degree Lemma 11 and the existence Theorem 12, Sections 7–9 (Bondi, anti-de Sitter and charged results) and Appendix A |

`formalization.yaml` records the full list of divergences from the manuscript.

## Reproduction

The project uses `lean-toolchain` `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0`. Budget
several GiB of disk for `.lake/`.

```sh
python3 scripts/check-lean-sources.py        # module headers and file-size limits
lake exe cache get                           # precompiled Mathlib
lake build                                   # NullPenrose, Challenge, Solution
lake env lean NullPenrose/AxiomAudit.lean    # axiom audit
ruby scripts/validate-formalization.rb       # metadata
./scripts/verify-comparator.sh               # Comparator as Palomar runs it (Linux, bwrap)
(cd docbuild && lake build NullPenrose:docs) # API documentation
```

To replay the solution through every kernel bundled with the toolchain (Lean's kernel,
`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`):

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config comparator.json --paranoid
```

On systems without `bwrap`, add `--inadvisably-no-sandbox` for a local, untrusted run.

## Submission

This repository is submitted to Palomar through
[the submission form](https://submit.palomar-registry.org/) with the full 40-character commit
SHA. A green build or Comparator run establishes that Lean accepts the project and that the
solution proves the recorded statements from the permitted axioms. It does not establish
fidelity to the manuscript beyond what the alignment in `formalization.yaml` documents. Questions
are welcome in the
[Palomar channel on the Lean Zulip](https://leanprover.zulipchat.com/#narrow/channel/621638-Palomar).

## License

Apache-2.0 (see `LICENSE`). The preprint is distributed under CC-BY-4.0.
