module

public import NullPenrose.Uniformization.TailContraction
public import NullPenrose.Uniformization.SpectralConformal
public import NullPenrose.Uniformization.ConformalCurvature
public import NullPenrose.Uniformization.ConformalSphere
public import NullPenrose.Uniformization.FeffermanGraham
public import NullPenrose.Uniformization.BondiAndAdSLimits

/-!
# Sections 7–9: uniformization, the Bondi and anti-de Sitter limits, and their rigidity

* `ConformalCurvature`: the conformal law `K_{e^{2u}g} = e^{-2u}(K_g - Δ_g u)`, `dA` scaling, the
  round sphere `K = 1` in every dilated stereographic chart, Möbius non-uniqueness of the
  uniformization equation and its `ℓ = 1` first variation, and the linearization `-Δ_γ - 2`.
* `SpectralConformal`: on the spectral Sobolev spaces of `SphericalHodge`, the Green operator of
  `-Δ - 2` off `ℓ = 1`, the conformal Killing isomorphism on the complement `W6` of the six
  conformal Killing fields, the linearization of `lem:unif` as a `≃L`, the `H^{-s}`–`H^s` duality,
  and the first-moment bound behind `eq:dual`.
* `ConformalSphere`: `lem:unif` by the inverse function theorem (`lemma13`, `lemma13_tendsto`),
  given that the uniformization map has the spectral linearization; witnesses; the dual-norm
  `o(1)` weight replacement entering `BondiEnd`.
* `TailContraction`: the tail contraction and backward uniqueness behind `E = F` in `thm:equal`.
* `FeffermanGraham`: the null graph, the mean curvature and charge density of the cuts of a
  Fefferman–Graham collar to order `z⁴`, the boundary charge limit `eq:boundary`, the radial
  densities, and the equality-case profile lemmas of `thm:ads`.
* `BondiAndAdSLimits`: Theorems 14–16. `LuminosityEnd` and `FGEnd` derive the convergence fields of
  `BondiEnd` and `AdSEnd`; row rigidity for Schwarzschild and Reissner–Nordström sheets; exact
  Schwarzschild, Reissner–Nordström and Schwarzschild–AdS witnesses.

Not formalized here: the `C¹` property of the geometric map `(λ, X) ↦ e^{2λ}(exp X)^*γ` on
Sobolev or Hölder scales (a hypothesis of `lemma13`), global uniformization (variational or
continuity method), the per-cut estimates on `𝕊²` recorded as hypotheses of `LuminosityEnd` and
`FGEnd`, the full Fefferman–Graham coordinate expansion of the Schwarzschild–AdS metric, and the
degree-one continuation and Killing-field identification of the connection in `thm:equal`.
-/
