module

public import NullPenrose.Matrix2x2

/-!
# Layer 3: the sky-averaged sum-of-squares theorem (`thm:squares`, `eq:squares`)

Over an abstract probability space `(Ω, ℙ)` of sky directions we combine the per-ray Green,
capacity, Picone and matter identities with the two fitting equations `eq:fit`
(`⟨c⟩ = ⟨u⟩`, `M⁺ = ζ`) and the zero-mean divergence terms, and prove
`2𝓔_* - a∘ = (a - a∘)²/(2a) + (a/2)|ζ|² + ⟨r_i² p₀ + 𝒞 + 𝒢 + |M⁻|²/L⟩`.
This module proves only the algebraic assembly. Every per-ray and sky-mean analytic identity
enters as a field of `SquaresHyp` (`first`, `green`, `divergence`, `fit_mean`, `fit_plus`,
`capacity`, `cross`, `expand`, `picone`, `matter` and the integrability fields). `Green.lean`,
`Picone.lean` and `matter_square` below prove scalar single-ray versions of several of these
identities, but nothing here instantiates `SquaresHyp`.
-/

@[expose] public section

namespace NullPenrose.Squares

noncomputable section

open MeasureTheory Complex
open NullPenrose.Matrix2x2

/-! ## Pointwise non-negativity: the dominant-energy cone -/

/-- `e - J_m(V) + j|V|² ≥ 0` whenever `j, e ≥ 0` and `|J_m|² ≤ 4 j e` (`eq:cone`). -/
theorem cone_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j e : ℝ} {Jm V : E} (hj : 0 ≤ j) (he : 0 ≤ e) (hJ : ‖Jm‖ ^ 2 ≤ 4 * j * e) :
    0 ≤ e - inner ℝ Jm V + j * ‖V‖ ^ 2 := by
  have hcs : inner ℝ Jm V ≤ ‖Jm‖ * ‖V‖ := real_inner_le_norm Jm V
  rcases hj.lt_or_eq with hj' | hj'
  · have hsq := sq_nonneg (‖Jm‖ - 2 * j * ‖V‖)
    have : 0 ≤ 4 * j * (e - ‖Jm‖ * ‖V‖ + j * ‖V‖ ^ 2) := by nlinarith
    have : 0 ≤ e - ‖Jm‖ * ‖V‖ + j * ‖V‖ ^ 2 := by
      by_contra hneg; push Not at hneg; nlinarith
    linarith
  · subst hj'
    have : ‖Jm‖ = 0 := by nlinarith [norm_nonneg Jm]
    rw [this] at hcs
    nlinarith [norm_nonneg V]

/-- The integrand of `𝒞` is non-negative: `|ϖ - ϖ_*|² + r²(e - J_m(V) + j|V|²) ≥ 0`. -/
theorem C_integrand_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j e r : ℝ} {Jm V w wstar : E} (hj : 0 ≤ j) (he : 0 ≤ e) (hJ : ‖Jm‖ ^ 2 ≤ 4 * j * e) :
    0 ≤ ‖w - wstar‖ ^ 2 + r ^ 2 * (e - inner ℝ Jm V + j * ‖V‖ ^ 2) :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg r) (cone_nonneg hj he hJ))

/-! ## The matter square of `𝒢` -/

/-- The matter terms combine into the last square of `eq:G`: with `Y₀ = √η v̂` and
`r = √η |α|`,
`(j/f)|Y₀ + f r α/|α||² = j|Y₀|²/f + 2 j η Re(v̂̄ α) + f j r²`. -/
theorem matter_square (j f η : ℝ) (vhat α : ℂ) (hη : 0 < η) (hα : α ≠ 0) (hf : f ≠ 0) :
    j / f * normSq ((Real.sqrt η : ℂ) * vhat + ((f * (Real.sqrt η * ‖α‖) / ‖α‖ : ℝ) : ℂ) * α) =
      j * normSq ((Real.sqrt η : ℂ) * vhat) / f + 2 * j * η * ((starRingEnd ℂ) vhat * α).re +
        f * j * (Real.sqrt η * ‖α‖) ^ 2 := by
  have hn : ‖α‖ ≠ 0 := norm_ne_zero_iff.2 hα
  have hc : (f * (Real.sqrt η * ‖α‖) / ‖α‖ : ℝ) = f * Real.sqrt η := by field_simp
  rw [hc, normSq_add]
  have hs : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
  have hnα : normSq α = ‖α‖ ^ 2 := normSq_eq_norm_sq α
  simp only [normSq_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, map_mul, Complex.conj_ofReal]
  rw [hnα]
  field_simp
  linear_combination (2 * j * f * (vhat.re * α.re + vhat.im * α.im)) * hs

/-! ## The capacity shift `𝒬(v + ζ H₀) = 𝒬(v) + 2 Re(ζ̄ 𝒬(H₀,v)) + |ζ|² 𝒬(H₀)` -/

/-- Expansion of the weighted Dirichlet form under the shift `v̂ = v + ζH₀`, written for the
weighted derivatives `w = (v/g)'` and `φ = (H₀/g)'` (real). Combined with
`Green.Q_orthogonal` (`𝒬(H₀,v) = 0`) and `Green.Q_capacity` (`𝒬(H₀) = 1/L`) this gives
`𝒬(v̂) = 𝒬(v) + |ζ|²/L`. -/
theorem Q_shift {μ : Measure ℝ} (W φ : ℝ → ℝ) (w : ℝ → ℂ) (ζ : ℂ)
    (h1 : Integrable (fun s => W s * normSq (w s)) μ)
    (h2 : Integrable (fun s => ((W s * φ s : ℝ) : ℂ) * w s) μ)
    (h3 : Integrable (fun s => W s * φ s ^ 2) μ) :
    ∫ s, W s * normSq (w s + ζ * (φ s : ℂ)) ∂μ =
      ∫ s, W s * normSq (w s) ∂μ +
        2 * ((starRingEnd ℂ) ζ * ∫ s, ((W s * φ s : ℝ) : ℂ) * w s ∂μ).re +
        normSq ζ * ∫ s, W s * φ s ^ 2 ∂μ := by
  have hpt : ∀ s, W s * normSq (w s + ζ * (φ s : ℂ)) =
      W s * normSq (w s) + 2 * ((starRingEnd ℂ) ζ * (((W s * φ s : ℝ) : ℂ) * w s)).re +
        normSq ζ * (W s * φ s ^ 2) := by
    intro s
    rw [normSq_add, normSq_mul, normSq_ofReal]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, map_mul, Complex.conj_ofReal]
    ring
  simp_rw [hpt]
  have h2' : Integrable (fun s => 2 * ((starRingEnd ℂ) ζ * (((W s * φ s : ℝ) : ℂ) * w s)).re) μ :=
    ((h2.const_mul ((starRingEnd ℂ) ζ)).re).const_mul 2
  have e1 := integral_add (h1.add h2') (h3.const_mul (normSq ζ))
  have e2 := integral_add h1 h2'
  simp only [Pi.add_apply] at e1 e2
  have e3 : ∫ s, ((starRingEnd ℂ) ζ * (((W s * φ s : ℝ) : ℂ) * w s)).re ∂μ =
      ((starRingEnd ℂ) ζ * ∫ s, ((W s * φ s : ℝ) : ℂ) * w s ∂μ).re := by
    rw [← MeasureTheory.integral_const_mul]; exact integral_re (h2.const_mul _)
  rw [e1, e2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, e3]

/-! ## The sky-averaged assembly -/

/-- Per-ray radial quantities, as functions of the sky direction `ω ∈ Ω`. -/
structure RayData (Ω : Type*) where
  /-- inferred initial radius `u = R̃ - T` -/
  u : Ω → ℝ
  /-- comparison intercept `c(a,d(ω))` -/
  c : Ω → ℝ
  /-- initial radius `r_i` -/
  ri : Ω → ℝ
  /-- initial transverse expansion `p₀` -/
  p0 : Ω → ℝ
  /-- the current-square energy `𝒞` (`eq:first`) -/
  Cm : Ω → ℝ
  /-- the kernel `L(a,d)` -/
  L : Ω → ℝ
  /-- `𝒬(z)`, `𝒬(v)`, `𝒬(v̂)`, `𝒬(μv̂)`, `Re 𝒬(μv̂,z)`, `𝒬(z - μv̂)` -/
  Qz : Ω → ℝ
  Qv : Ω → ℝ
  Qvhat : Ω → ℝ
  Qmuvhat : Ω → ℝ
  ReQmuz : Ω → ℝ
  QzMu : Ω → ℝ
  /-- `Re ∫ j v̂̄ η α` -/
  jcross : Ω → ℝ
  /-- the radial polynomial `𝒫(E)` (`eq:polynomial`) -/
  Pp : Ω → ℝ
  /-- `div b`, `L det H` -/
  divb : Ω → ℝ
  LdetH : Ω → ℝ
  /-- `∫ f j r²` -/
  frj : Ω → ℝ
  /-- the non-matter Picone bulk, its matter part `∫ j|Y₀|²/f`, and the matter square -/
  PicBulk : Ω → ℝ
  PicJ : Ω → ℝ
  MatSq : Ω → ℝ
  /-- the real `2×2` moment matrix `M = L H + 𝒯 - Id` (`eq:M`) -/
  M : Ω → M2

namespace RayData

variable {Ω : Type*} (X : RayData Ω)

/-- `𝒢 = 𝒬(z - μv̂) + (Picone bulk) + (matter square)` (`eq:G`). -/
def G (ω : Ω) : ℝ := X.QzMu ω + X.PicBulk ω + X.MatSq ω

/-- The sky integrand of `eq:squares`. -/
def integrand (ω : Ω) : ℝ :=
  X.ri ω ^ 2 * X.p0 ω + X.Cm ω + X.G ω + normSq (minus (X.M ω)) / X.L ω

/-- The divergence combination whose sky mean vanishes (`prop:green`). -/
def div (a : ℝ) (ω : Ω) : ℝ := X.c ω - a - X.divb ω + X.LdetH ω

end RayData

/-- Hypotheses of `thm:squares`: the per-ray identities proved in the radial layers, the
fitting equations `eq:fit`, and the sphere integration by parts (Stokes) inputs. -/
structure SquaresHyp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : RayData Ω)
    (a aC : ℝ) (ζ : ℂ) (Estar2 : ℝ) : Prop where
  ha : 0 < a
  /-- The capacity denominator is positive on every ray. -/
  hL : ∀ ω, 0 < X.L ω
  /-- `eq:first` (Proposition `prop:first`), with `⟨r_i²⟩ = a∘²`. -/
  first : Estar2 - (a ^ 2 + aC ^ 2) / (2 * a) =
    ∫ ω, (X.ri ω ^ 2 * X.p0 ω + X.Cm ω + X.Pp ω + X.frj ω) ∂P
  /-- `eq:greenresult` (Proposition `prop:green`) on each ray. -/
  green : ∀ ω, X.Pp ω = X.Qz ω - X.Qv ω - (X.M ω).det / X.L ω + X.div a ω
  /-- Sphere input (Stokes on `S²`): the divergence terms `c - a - div b + L det H` have zero
  sky mean for every smooth subcritical `b`. -/
  divergence : ∫ ω, X.div a ω ∂P = 0
  /-- `eq:fit`, first equation: `⟨c⟩ = ⟨u⟩`. -/
  fit_mean : ∫ ω, X.c ω ∂P = ∫ ω, X.u ω ∂P
  /-- `eq:fit`, second equation: `M⁺ = ζ`. -/
  fit_plus : ∀ ω, plus (X.M ω) = ζ
  /-- Capacity shift (`Q_shift` with `Green.Q_orthogonal`, `Green.Q_capacity`). -/
  capacity : ∀ ω, X.Qvhat ω = X.Qv ω + normSq ζ / X.L ω
  /-- `eq:crossG`: after averaging the boundary flux `H⁺ + u - c` drops out. -/
  cross : ∫ ω, (X.ReQmuz ω - X.jcross ω - X.Qvhat ω) ∂P = 0
  /-- Hermitian expansion `𝒬(z - μv̂) = 𝒬(z) - 2 Re 𝒬(μv̂, z) + 𝒬(μv̂)`. -/
  expand : ∀ ω, X.QzMu ω = X.Qz ω - 2 * X.ReQmuz ω + X.Qmuvhat ω
  /-- The integrated Picone identity with boundary flux `(c - u + a/2)|ζ|²`
  (`Picone.picone_integrated`, `Picone.flux_tendsto_atTop`, `Picone.flux_tendsto_zero`). -/
  picone : ∀ ω, X.Qvhat ω - X.Qmuvhat ω =
    X.PicBulk ω + X.PicJ ω + (X.c ω - X.u ω + a / 2) * normSq ζ
  /-- The matter terms form the last square of `𝒢` (`matter_square`). -/
  matter : ∀ ω, X.PicJ ω + 2 * X.jcross ω + X.frj ω = X.MatSq ω
  /-- Integrability on the sky. -/
  int_integrand : Integrable X.integrand P
  int_div : Integrable (X.div a) P
  int_cross : Integrable (fun ω => X.ReQmuz ω - X.jcross ω - X.Qvhat ω) P
  int_c : Integrable X.c P
  int_u : Integrable X.u P

/-- **Theorem `thm:squares` (`eq:squares`).** -/
theorem thm_squares {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : RayData Ω} {a aC : ℝ} {ζ : ℂ} {Estar2 : ℝ} (h : SquaresHyp P X a aC ζ Estar2) :
    Estar2 - aC = (a - aC) ^ 2 / (2 * a) + a / 2 * normSq ζ + ∫ ω, X.integrand ω ∂P := by
  have ha := h.ha
  -- pointwise rearrangement of the per-ray identities
  have hpt : ∀ ω, X.ri ω ^ 2 * X.p0 ω + X.Cm ω + X.Pp ω + X.frj ω =
      X.integrand ω + X.div a ω + 2 * (X.ReQmuz ω - X.jcross ω - X.Qvhat ω) +
        (X.c ω - X.u ω) * normSq ζ + a / 2 * normSq ζ := by
    intro ω
    have hdet := det_eq (X.M ω)
    rw [h.fit_plus ω] at hdet
    have hg := h.green ω
    have hc := h.capacity ω
    have he := h.expand ω
    have hp := h.picone ω
    have hm := h.matter ω
    unfold RayData.integrand RayData.G
    rw [hg, hdet]
    have hL : X.Qv ω = X.Qvhat ω - normSq ζ / X.L ω := by linarith
    rw [hL]
    rw [sub_div]
    linarith
  have i1 := h.int_integrand
  have i2 := h.int_div
  have i3 := h.int_cross.const_mul 2
  have i4 : Integrable (fun ω => (X.c ω - X.u ω) * normSq ζ) P :=
    (h.int_c.sub h.int_u).mul_const _
  have i5 : Integrable (fun _ : Ω => a / 2 * normSq ζ) P := integrable_const _
  have hfirst := h.first
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hfirst
  have e1 := integral_add (((i1.add i2).add i3).add i4) i5
  have e2 := integral_add ((i1.add i2).add i3) i4
  have e3 := integral_add (i1.add i2) i3
  have e4 := integral_add i1 i2
  have e5 : ∫ ω, (X.c ω - X.u ω) ∂P = ∫ ω, X.c ω ∂P - ∫ ω, X.u ω ∂P :=
    integral_sub h.int_c h.int_u
  simp only [Pi.add_apply] at e1 e2 e3 e4
  rw [e1, e2, e3, e4, MeasureTheory.integral_const_mul, integral_mul_const, e5, h.fit_mean,
    h.divergence, h.cross, integral_const] at hfirst
  simp only [probReal_univ, smul_eq_mul, one_mul, sub_self, zero_mul, mul_zero,
    add_zero] at hfirst
  have e : (a ^ 2 + aC ^ 2) / (2 * a) = aC + (a - aC) ^ 2 / (2 * a) := by
    field_simp; ring
  rw [e] at hfirst
  linarith

/-- The energy inequality `2𝓔_* ≥ a∘`, from `eq:squares` and pointwise non-negativity. -/
theorem energy_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : RayData Ω} {a aC : ℝ} {ζ : ℂ} {Estar2 : ℝ} (h : SquaresHyp P X a aC ζ Estar2)
    (hp0 : ∀ ω, 0 ≤ X.p0 ω) (hC : ∀ ω, 0 ≤ X.Cm ω) (hG : ∀ ω, 0 ≤ X.G ω)
    (hL : ∀ ω, 0 < X.L ω) : aC ≤ Estar2 := by
  have hsq := thm_squares h
  have hint : 0 ≤ ∫ ω, X.integrand ω ∂P := by
    apply integral_nonneg
    intro ω
    unfold RayData.integrand
    have := hp0 ω; have := hC ω; have := hG ω; have := hL ω
    have := normSq_nonneg (minus (X.M ω))
    positivity
  have := h.ha
  have : 0 ≤ (a - aC) ^ 2 / (2 * a) := by positivity
  have : 0 ≤ a / 2 * normSq ζ := by have := normSq_nonneg ζ; positivity
  linarith

/-- Rigidity: `2𝓔_* = a∘` forces `a = a∘` and `ζ = 0`. -/
theorem rigidity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : RayData Ω} {a aC : ℝ} {ζ : ℂ} {Estar2 : ℝ} (h : SquaresHyp P X a aC ζ Estar2)
    (hp0 : ∀ ω, 0 ≤ X.p0 ω) (hC : ∀ ω, 0 ≤ X.Cm ω) (hG : ∀ ω, 0 ≤ X.G ω)
    (hL : ∀ ω, 0 < X.L ω) (heq : Estar2 = aC) : a = aC ∧ ζ = 0 := by
  have hsq := thm_squares h
  have hint : 0 ≤ ∫ ω, X.integrand ω ∂P := by
    apply integral_nonneg
    intro ω
    unfold RayData.integrand
    have := hp0 ω; have := hC ω; have := hG ω; have := hL ω
    have := normSq_nonneg (minus (X.M ω))
    positivity
  have ha := h.ha
  have h1 : 0 ≤ (a - aC) ^ 2 / (2 * a) := by positivity
  have h2 : 0 ≤ a / 2 * normSq ζ := by have := normSq_nonneg ζ; positivity
  rw [heq, sub_self] at hsq
  have e1 : (a - aC) ^ 2 / (2 * a) = 0 := by linarith
  have e2 : a / 2 * normSq ζ = 0 := by linarith
  refine ⟨?_, ?_⟩
  · have : (a - aC) ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 e1 with h' | h'
      · exact h'
      · linarith
    nlinarith [sq_nonneg (a - aC)]
  · rcases mul_eq_zero.1 e2 with h' | h'
    · linarith
    · exact normSq_eq_zero.1 h'

end

end NullPenrose.Squares
