module

public import NullPenrose.ShearedSkyTransport

/-!
# Full equality rigidity

`Squares.rigidity` stops at `a = a∘` and `ζ = 0`. Here the equality case of `eq:squares` is
completed as in the proof of `thm:abstract` and in `sec:finish`:

* **`SquaresHyp.rigidity_full`**: `2𝓔_* = a∘` forces, besides `a = a∘` and `ζ = 0`, the vanishing
  of every non-negative term of the sky integrand almost everywhere: `r_i² p₀ = 0`, `𝒞 = 0`,
  `𝒢 = 0`, `M⁻ = 0` and hence `M = 0` (`M⁺ = ζ = 0`).
* **`eqOn_skyDomain_of_ae`**: a function continuous on the coordinate rectangle that vanishes
  `skyProb`-almost everywhere vanishes on the whole rectangle (the density `sin θ` is positive
  on its interior, which is dense).
* **`round_d_eq_zero`**: on a round ray `𝒬(z) = 0` forces the impact to vanish. The real part of
  `Φ⁻` is `(C_x - K_y - Λ_y)/2` with `Λ_y' = 2λg(s + u)` and `λ = 3ad²/(2R⁵)`, so it is strictly
  monotone unless `d = 0`.
* **`RoundSkyCone.rigidity_schwarzschild`**: complete Schwarzschild rigidity for fitted cones of
  round generators. Equality forces `b ≡ 0` on the sphere (`𝒢 = 0 ⇒ 𝒬(z) = 0 ⇒ d = 0`), then
  `u ≡ a = a∘` (`M⁺ = L(H⁺ + u - c) = 0` with `c(a, 0) = a`), then `𝒞 = ∫|w|²` and
  `w = C/(s + a)²` vanish (`C ≡ 0`), and `p₀ ≡ 0`.
-/

@[expose] public section

namespace NullPenrose.ShearedComplete

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Squares NullPenrose.Matrix2x2 NullPenrose.SphereCalculus
open NullPenrose.Schwarzschild NullPenrose.NonzeroImpactAndBalance NullPenrose.SkyTransport
open NullPenrose.NonzeroImpactRay (Lam hasDerivAt_Lam)

/-! ## 1. Full rigidity of `eq:squares` -/

lemma eq_zero_of_plus_minus {A : M2} (hp : plus A = 0) (hm : minus A = 0) : A = 0 := by
  have h1 := congrArg Complex.re hp
  have h2 := congrArg Complex.im hp
  have h3 := congrArg Complex.re hm
  have h4 := congrArg Complex.im hm
  simp only [plus, minus, Complex.zero_re, Complex.zero_im] at h1 h2 h3 h4
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

end

end NullPenrose.ShearedComplete

namespace NullPenrose.Squares.SquaresHyp

noncomputable section

open MeasureTheory Complex NullPenrose.Matrix2x2

/-- **Full equality rigidity (`thm:abstract`, equality case).** If `2𝓔_* = a∘`, then `a = a∘`,
`ζ = 0`, and almost every ray has `r_i² p₀ = 0`, `𝒞 = 0`, `𝒢 = 0`, `M⁻ = 0` and `M = 0`. -/
theorem rigidity_full {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : RayData Ω} {a aC : ℝ} {ζ : ℂ} {Estar2 : ℝ} (h : SquaresHyp P X a aC ζ Estar2)
    (hp0 : ∀ ω, 0 ≤ X.p0 ω) (hC : ∀ ω, 0 ≤ X.Cm ω) (hG : ∀ ω, 0 ≤ X.G ω)
    (hL : ∀ ω, 0 < X.L ω) (heq : Estar2 = aC) :
    a = aC ∧ ζ = 0 ∧ ∀ᵐ ω ∂P, X.ri ω ^ 2 * X.p0 ω = 0 ∧ X.Cm ω = 0 ∧ X.G ω = 0 ∧
      minus (X.M ω) = 0 ∧ X.M ω = 0 := by
  obtain ⟨haC, hζ⟩ := Squares.rigidity h hp0 hC hG hL heq
  refine ⟨haC, hζ, ?_⟩
  have hsq := thm_squares h
  rw [heq, haC, hζ, sub_self] at hsq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    map_zero, mul_zero, zero_add] at hsq
  have hnn : ∀ ω, 0 ≤ X.integrand ω := fun ω => by
    unfold RayData.integrand
    have := hp0 ω; have := hC ω; have := hG ω; have := hL ω
    have := normSq_nonneg (minus (X.M ω))
    positivity
  have hae := (integral_eq_zero_iff_of_nonneg hnn h.int_integrand).1 hsq.symm
  filter_upwards [hae] with ω hω
  have e : X.integrand ω = 0 := hω
  unfold RayData.integrand at e
  have h1 : 0 ≤ X.ri ω ^ 2 * X.p0 ω := mul_nonneg (sq_nonneg _) (hp0 ω)
  have h2 := hC ω
  have h3 := hG ω
  have h4 : 0 ≤ normSq (minus (X.M ω)) / X.L ω := div_nonneg (normSq_nonneg _) (hL ω).le
  have e4 : normSq (minus (X.M ω)) / X.L ω = 0 := by linarith
  have hm : minus (X.M ω) = 0 := by
    rcases div_eq_zero_iff.1 e4 with h' | h'
    · exact normSq_eq_zero.1 h'
    · exact absurd h' (hL ω).ne'
  refine ⟨by linarith, by linarith, by linarith, hm, ?_⟩
  exact ShearedComplete.eq_zero_of_plus_minus (by rw [h.fit_plus ω, hζ]) hm

end

end NullPenrose.Squares.SquaresHyp

namespace NullPenrose.ShearedComplete

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Squares NullPenrose.Matrix2x2 NullPenrose.SphereCalculus
open NullPenrose.Schwarzschild NullPenrose.NonzeroImpactAndBalance NullPenrose.SkyTransport
open NullPenrose.NonzeroImpactRay (Lam hasDerivAt_Lam)

/-! ## 2. From almost everywhere to the whole sky -/

/-- The open interior of the coordinate rectangle. -/
def skyInt : Set (ℝ × ℝ) := Ioo 0 π ×ˢ Ioo 0 (2 * π)

lemma isOpen_skyInt : IsOpen skyInt := isOpen_Ioo.prod isOpen_Ioo

lemma skyInt_subset : skyInt ⊆ skyDomain :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma closure_skyInt : closure skyInt = skyDomain := by
  rw [skyInt, closure_prod_eq, closure_Ioo pi_pos.ne, closure_Ioo (by positivity : (0:ℝ) ≠ 2 * π)]
  rfl

/-- **Almost everywhere to everywhere on the sky.** -/
theorem eqOn_skyDomain_of_ae {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F skyDomain)
    (h : ∀ᵐ ω ∂skyProb, F ω = 0) : ∀ ω ∈ skyDomain, F ω = 0 := by
  have h1 : ∀ᵐ ω ∂(volume.restrict skyDomain), (skyDens ω : ENNReal) ≠ 0 → F ω = 0 := by
    rw [skyProb] at h
    exact (ae_withDensity_iff measurable_skyDens.coe_nnreal_ennreal).1 h
  have h2 : ∀ᵐ ω ∂(volume.restrict skyInt), F ω = 0 := by
    have h1' := ae_restrict_of_ae_restrict_of_subset skyInt_subset h1
    filter_upwards [h1', ae_restrict_mem isOpen_skyInt.measurableSet] with ω hω hmem
    refine hω ?_
    have hs : 0 < sin ω.1 := sin_pos_of_pos_of_lt_pi hmem.1.1 hmem.1.2
    have : 0 < sin ω.1 / (4 * π) := by positivity
    simp only [skyDens, ne_eq, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero, not_le]
    exact this
  have hEq : EqOn F (fun _ => (0:ℝ)) skyInt :=
    Measure.eqOn_open_of_ae_eq h2 isOpen_skyInt (hF.mono skyInt_subset) continuousOn_const
  intro ω hω
  rw [← closure_skyInt] at hω
  have hc : ContinuousWithinAt F skyInt ω :=
    (hF ω (closure_skyInt ▸ hω)).mono skyInt_subset
  have hm := hc.mem_closure_image hω
  have himg : F '' skyInt ⊆ {0} := by
    rintro _ ⟨p, hp, rfl⟩; exact hEq hp
  have := closure_mono himg hm
  rwa [closure_singleton, mem_singleton_iff] at this

/-- Every point of the unit sphere is `nVec θ φ` for some point of the coordinate rectangle. -/
theorem exists_skyDomain_nVec {x : V3} (hx : x ⬝ᵥ x = 1) :
    ∃ ω ∈ skyDomain, nVec ω.1 ω.2 = x := by
  rw [dot3] at hx
  have h2 : x 2 ∈ Icc (-1:ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2 + 1),
      sq_nonneg (x 2 - 1)]
  set θ := Real.arccos (x 2) with hθ
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ π := Real.arccos_le_pi _
  have hcos : cos θ = x 2 := Real.cos_arccos h2.1 h2.2
  have hsin : sin θ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
    rw [hθ, Real.sin_arccos]
    congr 1
    linarith
  set ρ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2) with hρ
  -- the polar angle of `(x₀, x₁)`, moved into `[0, 2π]`
  set z : ℂ := ⟨x 0, x 1⟩ with hz
  have hzn : ‖z‖ = ρ := by
    rw [hρ, Complex.norm_eq_sqrt_sq_add_sq]
  set ψ := Complex.arg z with hψ
  set φ := if 0 ≤ ψ then ψ else ψ + 2 * π with hφ
  have hφ0 : φ ∈ Icc 0 (2 * π) := by
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    simp only [hφ]
    split_ifs with h
    · exact ⟨h, by linarith [pi_pos]⟩
    · push Not at h; exact ⟨by linarith, by linarith⟩
  have hcφ : cos φ = cos ψ := by
    simp only [hφ]; split_ifs
    · rfl
    · rw [cos_add_two_pi]
  have hsφ : sin φ = sin ψ := by
    simp only [hφ]; split_ifs
    · rfl
    · rw [sin_add_two_pi]
  have hc : ρ * cos ψ = x 0 := by
    rw [← hzn]; exact Complex.norm_mul_cos_arg z
  have hs : ρ * sin ψ = x 1 := by
    rw [← hzn]; exact Complex.norm_mul_sin_arg z
  refine ⟨(θ, φ), ⟨⟨hθ0, hθπ⟩, hφ0⟩, ?_⟩
  ext i
  fin_cases i
  · simp [nVec, hsin, hcφ, hc]
  · simp [nVec, hsin, hsφ, hs]
  · simp [nVec, hcos]

/-- The derivative of a differentiable map vanishing on the unit sphere vanishes along unit
tangent vectors. -/
lemma fderiv_eq_zero_of_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V3 → E} (h0 : ∀ x : V3, x ⬝ᵥ x = 1 → F x = 0) {x v : V3}
    (hd : DifferentiableAt ℝ F x) (hx : x ⬝ᵥ x = 1) (hv : v ⬝ᵥ v = 1) (hxv : x ⬝ᵥ v = 0) :
    fderiv ℝ F x v = 0 := by
  have hγ := hasDerivAt_gc x v 0
  simp only [sin_zero, neg_zero, zero_smul, cos_zero, one_smul, zero_add] at hγ
  have hd' : DifferentiableAt ℝ F (gc x v 0) := by rwa [gc_zero]
  have hb := hd'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  rw [gc_zero] at hb
  have hconst : (F ∘ gc x v) = fun _ => (0 : E) := by
    funext t; exact h0 _ (gc_unit hx hv hxv t)
  rw [hconst] at hb
  exact hb.unique (hasDerivAt_const (0:ℝ) (0:E))

lemma fderiv_frame_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V3 → E} (h0 : ∀ x : V3, x ⬝ᵥ x = 1 → F x = 0) (hd : Differentiable ℝ F) (θ φ : ℝ) :
    fderiv ℝ F (nVec θ φ) (eθ θ φ) = 0 ∧ fderiv ℝ F (nVec θ φ) (eφ θ φ) = 0 :=
  ⟨fderiv_eq_zero_of_sphere h0 (hd _) (nVec_dot_self θ φ) (eθ_dot_self θ φ) (nVec_dot_eθ θ φ),
    fderiv_eq_zero_of_sphere h0 (hd _) (nVec_dot_self θ φ) (eφ_dot_self θ φ) (nVec_dot_eφ θ φ)⟩

/-! ## 3. A round ray with `𝒬(z) = 0` has zero impact -/

section RoundQz

variable {N : NonzeroImpactRay} (hN : RoundRay.IsRound N)
include hN

/-- On a round ray the real part of `Φ⁻` is `(C_x - Λ_y - K_y)/2`. -/
lemma minus_Φ_re (s : ℝ) : (minus (N.Φ s)).re =
    (N.Cx 0 - Lam N.a N.d N.R N.y s 1 - N.Ky 1) / 2 := by
  rw [N.Φ_eq s]
  simp only [minus, NonzeroImpactRay.Cmat, hN.hα, hN.hα₁, hN.hβ, hN.hβ₁,
    GeneralCoframeReduction.ofPM, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ofReal_re, Complex.one_re,
    Complex.zero_re]
  ring

/-- `μ = μ' = 0` on a round ray, so `𝒬(z - μv̂) = 𝒬(z)`. -/
lemma dir_QzMu_round : N.dir.QzMu = N.Qz := by
  rw [← N.dir_Qz]
  unfold CoframeTransport.RayDirichlet.QzMu CoframeTransport.RayDirichlet.Qz
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have hwm : N.dir.wm s = 0 := by
    show N.X.μ₁ s * N.vhg s + N.X.μ s * N.vhgd s = 0
    simp [GeneralCoframeReduction.ShearRay.μ₁, GeneralCoframeReduction.ShearRay.μ, hN.hβ,
      hN.hβ₁]
  rw [hwm, sub_zero]

/-- **`𝒬(z) = 0` forces `d = 0` on a round ray.** -/
theorem round_d_eq_zero (hQ : N.Qz = 0) : N.d = 0 := by
  have hint := N.integrableOn_wtPm
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun s => N.wt s * Complex.normSq (N.Pm s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have := N.f_pos hs
    have := Green.g_pos N.hr hs.le
    exact mul_nonneg (by unfold NonzeroImpactRay.wt; positivity) (Complex.normSq_nonneg _)
  have hQ' : ∫ s in Ioi (0:ℝ), N.wt s * Complex.normSq (N.Pm s) = 0 := hQ
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hQ'
  set h : ℝ → ℝ := fun s => N.Cx 0 - Lam N.a N.d N.R N.y s 1 - N.Ky 1 with hhdef
  have h0 : ∀ᵐ s ∂(volume.restrict (Ioi 0)), h s = (fun _ => (0:ℝ)) s := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with s hs (hs0 : 0 < s)
    have hw : 0 < N.wt s := by
      have := N.f_pos hs0
      have := Green.g_pos N.hr hs0.le
      unfold NonzeroImpactRay.wt; positivity
    have hn : Complex.normSq (N.Pm s) = 0 := by
      have e : N.wt s * Complex.normSq (N.Pm s) = 0 := hs
      rcases mul_eq_zero.1 e with e | e
      · exact absurd e hw.ne'
      · exact e
    have hm : N.Pm s = 0 := Complex.normSq_eq_zero.1 hn
    have hre := congrArg Complex.re hm
    simp only [NonzeroImpactRay.Pm, minus_Φ_re hN, Complex.zero_re] at hre
    simp only [hhdef]
    linarith
  have hLc : ContinuousOn (fun s => Lam N.a N.d N.R N.y s 1) (Ioi 0) := fun s hs =>
    ((hasDerivAt_pi.1 (hasDerivAt_Lam N.hr N.continuousOn_y hs)) 1).continuousAt.continuousWithinAt
  have hEq : EqOn h (fun _ => (0:ℝ)) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq h0 isOpen_Ioi (continuousOn_const.sub hLc |>.sub continuousOn_const)
      continuousOn_const
  -- `h` is locally constant at `s = 1`, but `h' = -2λg(1 + u)`
  have hd1 : HasDerivAt h (-((2 * lam N.a N.d (N.R 1) * g N.a N.d (N.R 1)) * N.y 1 1)) 1 := by
    have := (hasDerivAt_pi.1 (hasDerivAt_Lam N.hr N.continuousOn_y one_pos)) 1
    simpa [hhdef] using (this.const_sub (N.Cx 0)).sub_const (N.Ky 1)
  have hd2 : HasDerivAt h 0 1 := by
    refine (hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds one_pos] with s hs
    exact hEq hs
  have hz := hd1.unique hd2
  rw [hN.y1] at hz
  have hR := N.hr.R_pos zero_le_one
  have hg := Green.g_pos N.hr zero_le_one
  have hu := hN.hu
  have ha := N.hr.ha
  have hl : lam N.a N.d (N.R 1) = 0 := by
    have hσ : 0 < 1 + N.X.u := by linarith
    have : 2 * lam N.a N.d (N.R 1) * g N.a N.d (N.R 1) * (1 + N.X.u) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · rcases mul_eq_zero.1 e with e | e
      · linarith
      · exact absurd e hg.ne'
    · exact absurd e hσ.ne'
  unfold lam at hl
  have : N.d ^ 2 = 0 := by
    have hR5 : 0 < 2 * N.R 1 ^ 5 := by positivity
    rw [div_eq_zero_iff] at hl
    rcases hl with hl | hl
    · rcases mul_eq_zero.1 hl with e | e
      · have : 3 * N.a ≠ 0 := by positivity
        exact absurd e this
      · exact e
    · exact absurd hl hR5.ne'
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

end RoundQz

end

end NullPenrose.ShearedComplete

namespace NullPenrose.CoframeTransport.RayDirichlet

open MeasureTheory Set

variable (X : RayDirichlet)

lemma QzMu_nonneg : 0 ≤ X.QzMu :=
  setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) => by
    rw [X.hW s hs]
    have := X.hF s hs
    exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

lemma MatSq_nonneg (hj : ∀ s, 0 < s → 0 ≤ X.j s) : 0 ≤ X.MatSq :=
  setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) =>
    mul_nonneg (div_nonneg (hj s hs) (X.hF s hs).le) (Complex.normSq_nonneg _)

end NullPenrose.CoframeTransport.RayDirichlet

namespace NullPenrose.SkyTransport.RoundSkyCone

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Matrix2x2 NullPenrose.SphereCalculus NullPenrose.Schwarzschild
open NullPenrose.ShearedComplete

variable (C : RoundSkyCone)

lemma wv_eq (ω : ℝ × ℝ) (s : ℝ) : RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s =
    ((s + C.u (nVec ω.1 ω.2)) ^ 2)⁻¹ • (C.Cv ω + (C.u (nVec ω.1 ω.2) - s) • gradS C.u ω.1 ω.2) :=
  rfl

/-- **Complete Schwarzschild rigidity for fitted cones of round generators.** If `2𝓔_* = a∘`, then
`a = a∘` and `ζ = 0`; the impact field vanishes on the whole unit sphere, `b ≡ 0`; the terminal
radius is constant, `u ≡ a = a∘`; the current constant vanishes, `C ≡ 0`, so the current
`w = (C + (u - s)∇u)/(s + u)²` and the flat energy `∫|w|²` vanish identically; and `p₀ ≡ 0`. -/
theorem rigidity_schwarzschild (heq : C.toSolved.toFitted.Estar2 = C.toSolved.toFitted.aC) :
    C.a = C.toSolved.toFitted.aC ∧ C.ζ = 0 ∧
    (∀ x : V3, x ⬝ᵥ x = 1 → C.b x = 0) ∧
    (∀ ω : ℝ × ℝ, C.u (nVec ω.1 ω.2) = C.toSolved.toFitted.aC) ∧
    (∀ ω ∈ skyDomain, C.p0 ω = 0) ∧
    (∀ ω ∈ skyDomain, C.Cv ω = 0) ∧
    (∀ ω ∈ skyDomain, C.Cflat ω = 0) ∧
    (∀ ω ∈ skyDomain, ∀ s, RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s = 0) := by
  set K := C.toSolved with hK
  have hG := K.toFitted.G_nonneg (fun ω => (K.ray ω).PicBulk_nonneg)
    (fun ω s _ => (K.ray ω).X.hj0 s)
  obtain ⟨haC, hζ, hae⟩ := K.toFitted.squaresHyp.rigidity_full K.hp0 K.hCm hG
    (fun ω => (K.toFitted.ray ω).hLpos) heq
  have haC' : C.a = C.toSolved.toFitted.aC := haC
  have hζ' : C.ζ = 0 := hζ
  have hdir : ∀ ω, K.toFitted.ray ω = (C.ray ω).dir := fun _ => rfl
  -- `𝒢 = 0 ⇒ 𝒬(z) = 0 ⇒ d = 0`, almost everywhere
  have hd_ae : ∀ᵐ ω ∂skyProb, sqS C.b ω.1 ω.2 = 0 := by
    filter_upwards [hae] with ω hω
    have hG0 : K.toFitted.toRayData.G ω = 0 := hω.2.2.1
    have hQ1 := (C.ray ω).dir.QzMu_nonneg
    have hQ2 := (C.ray ω).PicBulk_nonneg
    have hQ3 := (C.ray ω).dir.MatSq_nonneg fun s _ => (C.ray ω).X.hj0 s
    have e : (C.ray ω).dir.QzMu + (C.ray ω).PicBulk + (C.ray ω).dir.MatSq = 0 := hG0
    have hQz : (C.ray ω).Qz = 0 := by
      rw [← dir_QzMu_round (skyRay_isRound C.ha C.hsub C.hupos ω)]; linarith
    have hd := round_d_eq_zero (skyRay_isRound C.ha C.hsub C.hupos ω) hQz
    rw [skyRay_d] at hd
    exact (Real.sqrt_eq_zero (dot_self_nonneg' _)).1 hd
  have hsq0 : ∀ ω ∈ skyDomain, sqS C.b ω.1 ω.2 = 0 :=
    eqOn_skyDomain_of_ae (continuous_sqS1 C.hb1).continuousOn hd_ae
  -- `b ≡ 0` on the unit sphere
  have hb0 : ∀ x : V3, x ⬝ᵥ x = 1 → C.b x = 0 := fun x hx => by
    obtain ⟨ω, hω, rfl⟩ := exists_skyDomain_nVec hx
    exact dotProduct_self_eq_zero.1 (hsq0 ω hω)
  have hbn : ∀ ω : ℝ × ℝ, C.b (nVec ω.1 ω.2) = 0 := fun ω => hb0 _ (nVec_dot_self _ _)
  have hsqS : ∀ ω : ℝ × ℝ, sqS C.b ω.1 ω.2 = 0 := fun ω => by simp [sqS, hbn ω]
  have hDb := fderiv_frame_zero hb0 (C.hb1.differentiable one_ne_zero)
  have hdiv : ∀ ω : ℝ × ℝ, divS C.b ω.1 ω.2 = 0 := fun ω => by
    simp [divS, (hDb ω.1 ω.2).1, (hDb ω.1 ω.2).2]
  have hcurl : ∀ ω : ℝ × ℝ, curlS C.b ω.1 ω.2 = 0 := fun ω => by
    simp [curlS, (hDb ω.1 ω.2).1, (hDb ω.1 ω.2).2]
  -- `M⁺ = L(div b/2 + u - c) = ζ = 0` with `c(a, 0) = a` gives `u ≡ a`
  have hua : ∀ ω : ℝ × ℝ, C.u (nVec ω.1 ω.2) = C.a := fun ω => by
    have h := NonzeroImpactWitness.skyRay_ζr C.ha C.hsub C.hupos ω
    rw [C.fit_plus ω, hζ', hdiv ω, hcurl ω, hsqS ω, Real.sqrt_zero, intercept_zero] at h
    have hL : 0 < Lker C.a 0 := by
      have := (C.ray ω).L_pos
      simp only [NonzeroImpactRay.L, skyRay_a, skyRay_d, hsqS ω, Real.sqrt_zero] at this
      exact this
    have hre := congrArg Complex.re h
    simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im] at hre
    have : Lker C.a 0 * (0 / 2 + (C.u (nVec ω.1 ω.2) - C.a)) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · exact absurd e hL.ne'
    · linarith
  have hu0 : ∀ x : V3, x ⬝ᵥ x = 1 → (fun y => C.u y - C.a) x = 0 := fun x hx => by
    obtain ⟨ω, -, rfl⟩ := exists_skyDomain_nVec hx
    simp [hua ω]
  have hDu := fderiv_frame_zero hu0 ((C.hu.differentiable one_ne_zero).sub_const C.a)
  have hgrad : ∀ ω : ℝ × ℝ, gradS C.u ω.1 ω.2 = 0 := fun ω => by
    have h1 := (hDu ω.1 ω.2).1
    have h2 := (hDu ω.1 ω.2).2
    rw [fderiv_sub_const] at h1 h2
    simp [gradS, h1, h2]
  -- the current square is the flat energy `|C|²/(3a³)`
  have hint := (FiniteInequality.integral_Ioi_shift_inv_pow 2 (T := 0) (u := C.a)
    (by linarith [C.ha]))
  have hCflat : ∀ ω : ℝ × ℝ, C.Cflat ω = (C.Cv ω ⬝ᵥ C.Cv ω) / (3 * C.a ^ 3) := fun ω => by
    have e : ∀ s, RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s ⬝ᵥ
        RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s =
        (C.Cv ω ⬝ᵥ C.Cv ω) * (1 / (s + C.a) ^ (2 + 2)) := fun s => by
      have e2 : ((s + C.a) ^ 2)⁻¹ * ((s + C.a) ^ 2)⁻¹ = 1 / (s + C.a) ^ (2 + 2) := by
        rw [one_div, ← mul_inv, ← pow_add]
      rw [wv_eq, hgrad ω, hua ω, smul_zero, add_zero, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, ← e2]
      ring
    show ∫ s in Ioi (0:ℝ), _ = _
    simp_rw [e]
    rw [MeasureTheory.integral_const_mul, hint.2]
    push_cast
    ring
  have hCm : ∀ ω : ℝ × ℝ, C.Cm ω = C.Cflat ω := fun ω => by
    show ∫ s in Ioi (0:ℝ), _ = ∫ s in Ioi (0:ℝ), _
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp [RoundRay.dv, hbn ω]
  have hCv_ae : ∀ᵐ ω ∂skyProb, C.Cv ω ⬝ᵥ C.Cv ω = 0 := by
    filter_upwards [hae] with ω hω
    have h := hω.2.1
    have e : C.Cm ω = 0 := h
    rw [hCm, hCflat] at e
    have : (0:ℝ) < 3 * C.a ^ 3 := by have := C.ha; positivity
    rcases div_eq_zero_iff.1 e with e | e
    · exact e
    · exact absurd e this.ne'
  have hCv0 := eqOn_skyDomain_of_ae (C.hCv.dotProduct C.hCv).continuousOn hCv_ae
  have hCvz : ∀ ω ∈ skyDomain, C.Cv ω = 0 := fun ω hω => dotProduct_self_eq_zero.1 (hCv0 ω hω)
  -- `r_i² p₀ = a² p₀ = 0`
  have hp_ae : ∀ᵐ ω ∂skyProb, C.p0 ω = 0 := by
    filter_upwards [hae] with ω hω
    have h : (C.ray ω).X.r 0 ^ 2 * C.p0 ω = 0 := hω.1
    rw [skyRay_r0, hua ω] at h
    have : C.a ^ 2 ≠ 0 := by have := C.ha; positivity
    rcases mul_eq_zero.1 h with e | e
    · exact absurd e this
    · exact e
  have hp0 := eqOn_skyDomain_of_ae C.hp0c hp_ae
  refine ⟨haC', hζ', hb0, fun ω => (hua ω).trans haC', hp0, hCvz, fun ω hω => ?_,
    fun ω hω s => ?_⟩
  · rw [hCflat, hCvz ω hω]; simp
  · rw [wv_eq, hgrad ω, hCvz ω hω]; simp

end

end NullPenrose.SkyTransport.RoundSkyCone
