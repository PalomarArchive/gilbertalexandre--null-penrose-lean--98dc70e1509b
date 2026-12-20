module

public import NullPenrose.Uniformization.SpectralConformal
public import NullPenrose.Uniformization.ConformalCurvature
public import NullPenrose.BondiAdS

/-!
# Lemma 13 (`lem:unif`): uniformization of nearly round metrics on `𝕊²`

`lem:unif` writes every metric `h` near the round `γ` uniquely as `h = e^{2λ_h}(exp X_h)^*γ` with
`X_h` orthogonal to the conformal Killing fields and `‖λ_h‖ + ‖X_h‖ ≤ C‖h - γ‖`. The manuscript
proves it by the inverse function theorem: the map `Φ(λ, X) = e^{2λ}(exp X)^*γ` is `C¹` on
`𝒴₀ × 𝒲₆` (the scales are Banach algebras), and its differential `(λ̇, Ẋ) ↦ 2λ̇γ + L_Ẋγ` is an
isomorphism (no holomorphic quadratic differentials on the sphere).

* `local_uniformization`: the inverse function step for any Banach spaces. If
  `Φ : E → F` has a strict derivative at `0` which is a continuous linear isomorphism, then on a
  ball `‖h - Φ 0‖ < ε` there is a preimage `g h` in a fixed neighbourhood `U` of `0`, unique in
  `U`, with `‖g h‖ ≤ C‖h - Φ 0‖`.
* `uniformization_of_tendsto`: along any filter (cuts `S_r`, `r → ∞`, or `S_z`, `z ↓ 0`) with
  `h_r → Φ 0`, the normalized preimages `x_r` eventually exist, are unique in `U`, satisfy
  `‖x_r‖ ≤ C‖h_r - Φ 0‖` and tend to `0`.
* `lemma13`, `lemma13_tendsto`: the specialization to the spectral model of
  `SpectralConformal`, where the hypothesis is that `Φ` has the linearization `confLin` (which is
  an isomorphism, `confLinEquiv`). For asymptotically round cuts `h_r → γ` this gives unique
  normalized `(λ_r, X_r)` with `‖λ_r‖, ‖X_r‖ ≤ C‖h_r - γ‖ → 0`. In the geometric realization
  `e^{-2λ_r} h_r = (exp X_r)^*γ` is isometric to the round sphere and has Gauss curvature `1`
  (cf. `ConformalCurvature.gaussK_sphφ`); the spectral model does not carry this realization.
* Witnesses: the affine map `γ + confLin` (`affine_hasStrictFDerivAt`, with explicit solution
  `confLinInv (h - γ)`, `affine_solution`) and a genuinely nonlinear map
  `γ + confLin x + ‖λ‖² v` (`quadratic_hasStrictFDerivAt`) satisfy the hypothesis.
* `weight_replacement_tendsto`: **the dual-norm estimate entering `BondiEnd`**. Replacing the
  uniformized weight `ρ_h(𝐥 ∘ F)` by `𝐥` costs `|⟨d, ρ_h(𝐥 ∘ F) - 𝐥⟩| ≤ ‖d‖_{H^{-s}} C 𝖧`, and with
  `‖d‖ ≤ ‖z‖ + r(𝖧 + 𝖶 + 𝖶²)` and the decay of `thm:bondi` this is `o(1)`.

The `C¹` property of the actual map `(λ, X) ↦ e^{2λ}(exp X)^*γ` (Banach-algebra structure of the
Sobolev scales and the pointwise exponential map) is the hypothesis of `lemma13`; it is not
derived here, since the spectral spaces carry no multiplicative structure.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Filter Topology Metric NullPenrose.SphericalHodge

/-! ## The inverse function step -/

section IFT

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The inverse function step of `lem:unif`.** If `Φ` is strictly differentiable at `0` with an
invertible derivative, then every `h` with `‖h - Φ 0‖ < ε` has a preimage `g h ∈ U`, where `U` is a
fixed neighbourhood of `0` on which `Φ` is injective, and `‖g h‖ ≤ C‖h - Φ 0‖`. -/
theorem local_uniformization {Φ : E → F} {L : E ≃L[ℝ] F}
    (hΦ : HasStrictFDerivAt Φ (L : E →L[ℝ] F) 0) :
    ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 (0 : E), ∃ g : F → E,
      (∀ h, ‖h - Φ 0‖ < ε → g h ∈ U ∧ Φ (g h) = h ∧ ‖g h‖ ≤ C * ‖h - Φ 0‖) ∧
      ∀ x ∈ U, ∀ y ∈ U, Φ x = Φ y → x = y := by
  set g := hΦ.localInverse Φ L 0 with hgdef
  set U : Set E := {x | g (Φ x) = x} with hUdef
  have hU : U ∈ 𝓝 (0 : E) := hΦ.eventually_left_inverse
  have hinj : ∀ x ∈ U, ∀ y ∈ U, Φ x = Φ y → x = y := fun x hx y hy hxy => by
    have hx' : g (Φ x) = x := hx
    have hy' : g (Φ y) = y := hy
    rw [← hx', ← hy', hxy]
  have hg' := hΦ.to_localInverse
  have hg0 : g (Φ 0) = 0 := hΦ.localInverse_apply_image
  obtain ⟨K, s, hs, hlip⟩ := hg'.exists_lipschitzOnWith
  have hU' : U ∈ 𝓝 (g (Φ 0)) := by rw [hg0]; exact hU
  have hgU : ∀ᶠ y in 𝓝 (Φ 0), g y ∈ U := hg'.continuousAt.preimage_mem_nhds hU'
  have hall : ∀ᶠ y in 𝓝 (Φ 0), Φ (g y) = y ∧ y ∈ s ∧ g y ∈ U :=
    (hΦ.eventually_right_inverse.and hs).and hgU |>.mono fun y hy => ⟨hy.1.1, hy.1.2, hy.2⟩
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨ε, hε, K, K.coe_nonneg, U, hU, g, fun h hh => ?_, hinj⟩
  have hd : dist h (Φ 0) < ε := by rwa [dist_eq_norm]
  obtain ⟨h1, h2, h3⟩ := hεP hd
  refine ⟨h3, h1, ?_⟩
  have hl : ‖g h - g (Φ 0)‖ ≤ K * ‖h - Φ 0‖ := hlip.norm_sub_le h2 (mem_of_mem_nhds hs)
  rwa [hg0, sub_zero] at hl

/-- **Uniformization along a family of asymptotically round cuts.** If `h_k → Φ 0` along a filter,
the normalized preimages `x_k = g h_k` eventually exist, are the unique preimages in `U`, satisfy
`‖x_k‖ ≤ C‖h_k - Φ 0‖` and tend to `0`. -/
theorem uniformization_of_tendsto {ι : Type*} {l : Filter ι} {Φ : E → F} {L : E ≃L[ℝ] F}
    (hΦ : HasStrictFDerivAt Φ (L : E →L[ℝ] F) 0) {h : ι → F} (hlim : Tendsto h l (𝓝 (Φ 0))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 (0 : E), ∃ x : ι → E,
      (∀ᶠ k in l, x k ∈ U ∧ Φ (x k) = h k ∧ ‖x k‖ ≤ C * ‖h k - Φ 0‖ ∧
        ∀ y ∈ U, Φ y = h k → y = x k) ∧
      Tendsto x l (𝓝 0) := by
  obtain ⟨ε, hε, C, hC, U, hU, g, hg, hinj⟩ := local_uniformization hΦ
  have hev : ∀ᶠ k in l, ‖h k - Φ 0‖ < ε := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (gt_mem_nhds hε)
    exact this
  refine ⟨C, hC, U, hU, fun k => g (h k), ?_, ?_⟩
  · filter_upwards [hev] with k hk
    obtain ⟨h1, h2, h3⟩ := hg (h k) hk
    exact ⟨h1, h2, h3, fun y hy hyk => hinj y hy _ h1 (by rw [hyk, h2])⟩
  · have hn : Tendsto (fun k => C * ‖h k - Φ 0‖) l (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul C
    refine squeeze_zero_norm' ?_ hn
    filter_upwards [hev] with k hk
    exact (hg (h k) hk).2.2

end IFT

/-! ## Lemma 13 in the spectral model -/

/-- **`lem:unif`.** Let `Φ : H^s × W6^{s+1} → H^s × Htf^s` (the uniformization map
`(λ, X) ↦ e^{2λ}(exp X)^*γ` in (trace, trace-free) form, `γ = Φ 0`) be strictly differentiable at
`0` with differential `(λ̇, Ẋ) ↦ 2λ̇γ + L_Ẋγ` (`confLin`). Then there are `ε, C > 0` and a
neighbourhood `U` of `(0, 0)` such that every `h` with `‖h - γ‖ < ε` is `Φ(λ_h, X_h)` for a unique
`(λ_h, X_h) ∈ U`, and `‖λ_h‖ ≤ C‖h - γ‖`, `‖X_h‖ ≤ C‖h - γ‖`. -/
theorem lemma13 (s : ℝ) {Φ : Hs s × W6 (s + 1) → Hs s × Htf s}
    (hΦ : HasStrictFDerivAt Φ (confLin s) 0) :
    ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 (0 : Hs s × W6 (s + 1)),
      ∀ h, ‖h - Φ 0‖ < ε → ∃ x ∈ U, Φ x = h ∧ ‖x.1‖ ≤ C * ‖h - Φ 0‖ ∧
        ‖x.2‖ ≤ C * ‖h - Φ 0‖ ∧ ∀ y ∈ U, Φ y = h → y = x := by
  have hΦ' : HasStrictFDerivAt Φ ((confLinEquiv s : (Hs s × W6 (s + 1)) →L[ℝ] (Hs s × Htf s)))
      0 := by rw [confLinEquiv_coe]; exact hΦ
  obtain ⟨ε, hε, C, hC, U, hU, g, hg, hinj⟩ := local_uniformization hΦ'
  refine ⟨ε, hε, C, hC, U, hU, fun h hh => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hg h hh
  exact ⟨g h, h1, h2, (norm_fst_le _).trans h3, (norm_snd_le _).trans h3,
    fun y hy hyh => hinj y hy _ h1 (by rw [hyh, h2])⟩

/-- **`lem:unif` along asymptotically round cuts.** If `h_r → γ` (`r → ∞`, or along any filter),
there are normalized `(λ_r, X_r)`, eventually the unique preimages in a fixed neighbourhood of
`(0, 0)`, with `Φ(λ_r, X_r) = h_r`, `‖λ_r‖, ‖X_r‖ ≤ C‖h_r - γ‖`, and `λ_r → 0`, `X_r → 0`. -/
theorem lemma13_tendsto (s : ℝ) {Φ : Hs s × W6 (s + 1) → Hs s × Htf s}
    (hΦ : HasStrictFDerivAt Φ (confLin s) 0) {ι : Type*} {l : Filter ι}
    {h : ι → Hs s × Htf s} (hlim : Tendsto h l (𝓝 (Φ 0))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 (0 : Hs s × W6 (s + 1)), ∃ lam : ι → Hs s, ∃ X : ι → W6 (s + 1),
      (∀ᶠ k in l, (lam k, X k) ∈ U ∧ Φ (lam k, X k) = h k ∧ ‖lam k‖ ≤ C * ‖h k - Φ 0‖ ∧
        ‖X k‖ ≤ C * ‖h k - Φ 0‖ ∧ ∀ y ∈ U, Φ y = h k → y = (lam k, X k)) ∧
      Tendsto lam l (𝓝 0) ∧ Tendsto X l (𝓝 0) := by
  have hΦ' : HasStrictFDerivAt Φ ((confLinEquiv s : (Hs s × W6 (s + 1)) →L[ℝ] (Hs s × Htf s)))
      0 := by rw [confLinEquiv_coe]; exact hΦ
  obtain ⟨C, hC, U, hU, x, hx, hxlim⟩ := uniformization_of_tendsto hΦ' hlim
  refine ⟨C, hC, U, hU, fun k => (x k).1, fun k => (x k).2, ?_, ?_, ?_⟩
  · filter_upwards [hx] with k hk
    obtain ⟨h1, h2, h3, h4⟩ := hk
    exact ⟨h1, h2, (norm_fst_le _).trans h3, (norm_snd_le _).trans h3, h4⟩
  · have h := (continuous_fst.tendsto (0 : Hs s × W6 (s + 1))).comp hxlim
    rw [Prod.fst_zero] at h
    exact h
  · have h := (continuous_snd.tendsto (0 : Hs s × W6 (s + 1))).comp hxlim
    rw [Prod.snd_zero] at h
    exact h

/-! ### Witnesses -/

/-- **The affine model satisfies the hypothesis of `lemma13`.** -/
theorem affine_hasStrictFDerivAt (s : ℝ) (γ₀ : Hs s × Htf s) :
    HasStrictFDerivAt (fun x => γ₀ + confLin s x) (confLin s) 0 :=
  (confLin s).hasStrictFDerivAt.const_add γ₀

/-- For the affine model the uniformizing data are explicit: `(λ_h, X_h) = confLinInv (h - γ)`. -/
theorem affine_solution (s : ℝ) (γ₀ h : Hs s × Htf s) :
    γ₀ + confLin s (confLinInv s (h - γ₀)) = h ∧ ‖confLinInv s (h - γ₀)‖ ≤ ‖h - γ₀‖ := by
  refine ⟨by rw [confLin_confLinInv]; abel, ?_⟩
  exact ((confLinInv s).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (norm_confLinInv_le s) (norm_nonneg _)).trans
      (le_of_eq (one_mul _)))

/-- **A nonlinear map with the linearization of `lem:unif`**:
`(λ, X) ↦ γ + confLin (λ, X) + ‖λ‖² v` is strictly differentiable at `0` with differential
`confLin`, so `lemma13` applies to it. -/
theorem quadratic_hasStrictFDerivAt (s : ℝ) (γ₀ v : Hs s × Htf s) :
    HasStrictFDerivAt (fun x : Hs s × W6 (s + 1) => γ₀ + confLin s x + ‖x.1‖ ^ 2 • v)
      (confLin s) 0 := by
  have hsq : HasStrictFDerivAt (fun x : Hs s × W6 (s + 1) => ‖x.1‖ ^ 2)
      ((2 • innerSL ℝ ((0 : Hs s × W6 (s + 1)).1)).comp
        (ContinuousLinearMap.fst ℝ (Hs s) (W6 (s + 1)))) 0 :=
    (hasStrictFDerivAt_norm_sq _).comp 0 (hasStrictFDerivAt_fst)
  have hq := hsq.smul_const v
  have h := (affine_hasStrictFDerivAt s γ₀).add hq
  convert h using 1
  ext x <;> simp

/-! ## The dual-norm estimate entering `BondiEnd` -/

/-- **The weight replacement is `o(1)` (proof of `thm:bondi`, l. 902).** If the uniformized weight
`ρ_h(𝐥 ∘ F)` differs from `𝐥` by at most `C𝖧` in `H^s`, the density `d` of `eq:mass` has
`‖d‖_{H^{-s}} ≤ ‖z‖ + r(𝖧 + 𝖶 + 𝖶²)`, and `√r 𝖧, ‖z‖/√r, √r 𝖶 → 0`, then the change of the
projected density `⟨d, ρ_h(𝐥 ∘ F)⟩ - ⟨d, 𝐥⟩` tends to zero. -/
theorem weight_replacement_tendsto {s C : ℝ} {ρl l : ℝ → Hs s}
    {d : ℝ → Hs (-s)} {H z W : ℝ → ℝ}
    (hw : ∀ᶠ r in atTop, ‖ρl r - l r‖ ≤ C * H r)
    (hd : ∀ᶠ r in atTop, ‖d r‖ ≤ z r + r * (H r + W r + W r ^ 2))
    (hH : Tendsto (fun r => Real.sqrt r * H r) atTop (𝓝 0))
    (hz : Tendsto (fun r => z r / Real.sqrt r) atTop (𝓝 0))
    (hW : Tendsto (fun r => Real.sqrt r * W r) atTop (𝓝 0)) :
    Tendsto (fun r => dualPair s (d r) (ρl r) - dualPair s (d r) (l r)) atTop (𝓝 0) := by
  have hlim := (NullPenrose.BondiAdS.uniformization_error_tendsto hH hz hW).const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hw, hd] with r hwr hdr
  rw [← dualPair_sub_right, Real.norm_eq_abs]
  refine (abs_dualPair_le s _ _).trans ?_
  have hd0 : 0 ≤ z r + r * (H r + W r + W r ^ 2) := le_trans (norm_nonneg _) hdr
  calc ‖d r‖ * ‖ρl r - l r‖ ≤ (z r + r * (H r + W r + W r ^ 2)) * (C * H r) :=
        mul_le_mul hdr hwr (norm_nonneg _) hd0
    _ = C * (H r * (z r + r * (H r + W r + W r ^ 2))) := by ring

end

end NullPenrose.Uniformization
