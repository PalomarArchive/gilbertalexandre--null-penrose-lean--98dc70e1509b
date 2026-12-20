module

public import NullPenrose.Fit.Homotopy
public import NullPenrose.Fit.MomentIdentity
public import NullPenrose.SkyTransport
public import NullPenrose.FiniteInequality

/-!
# Theorem 12 (`thm:fit`) and the finite-distance inequality for round-generator data

This module applies the Leray–Schauder step `Fit.exists_fixedPoint_of_apriori` to the concrete
fitting homotopy `Fit.FitData.Hom` of `eq:map` (`Fit.Homotopy`) on the convex set
`𝒪_* = {ū/2 < a < 2A_*, max |b| < κ a}` of `ℝ × C⁰(𝕊², ℝ³)`, and chains the resulting fitted
triple through the solved round cone of `SkyTransport` to `2𝓔_* ≥ a∘` and to `eq:main`, for data
whose generators are round (`E = (s + u) Id` on every ray, `u` sky-dependent).

**Derived here, from the concrete Nemytskii integral operators:** openness, boundedness and
convexity of `𝒪_*`; joint continuity of `(t, a, b) ↦ 𝓕_t(a, b)` (from the joint continuity of
`c`, `L`, `𝒯⁺` in `Fit.Kernels`); compactness of `𝓕_t` on `closure 𝒪_*` (uniform bounds of the
sources and compactness of `G`); the fixed seed `𝓕_0(ū, 0) = (ū, 0)` and
`D(Id - 𝓕_0)(ū, 0) = Id` (`lem:degree`, from the quadratic bounds of `DelayAndDegree`); the bound
`ū ≤ a` at every fixed point (`lem:apriori`, `c ≤ a`); the frontier condition from the a priori
confinement; the equations `eq:fit` at the fixed point; and, for the end-to-end statement, the
identification of the homotopy moment with the moment of the solved round ray
(`Fit.plus_Tm_roundRay`), `fit_mean` and `fit_plus` of `SkyTransport.RoundSkyCone`.

**Explicit residual hypotheses** (elliptic PDE theory on `𝕊²`, not available in Mathlib):

* `G`: a compact linear operator `C⁰(𝕊²) → C⁰(𝕊², ℝ³)`, the gradient part of `∂₊⁻¹`
  (`L^p → W^{1,p} ↪ C⁰`, `p > 2`). The spectral `SphericalHodge.hodgeInv` gains one derivative in
  `L²`-Sobolev spaces only, and `H¹ ↪ C⁰` fails on `𝕊²`, so it does not provide `G`.
* `FitApriori`: the parts of `lem:apriori` and `lem:degree` that need the Bochner maximum
  principle for the fixed-point field, hence `C²` regularity of fixed points: the bounds
  `a ≤ A_*`, `max |b| ≤ κ_* a` with `κ_* < κ` for every fixed point of every `𝓕_t`, and
  uniqueness of the seed as fixed point of `𝓕_0`. (`SharpnessAndBochner.fixed_point_apriori`
  and `DelayAndDegree.round_seed_unique` prove these for `C²` fields with differentiable
  sources.)
* `EllipticRegularity` (only for the end-to-end statements): the fixed point of `𝓕_1` is the
  trace of an ambient `C²` tangent field `B` with `div B = 2𝒮`, `curl B = 0`.

Main results: `thm_fit`, `thm_fit_eqs`, `thm_abstract_complete` (`2𝓔_* ≥ a∘` with no fitted
triple assumed), `thm_finite_complete` (`𝓔 ≥ √(|𝐃|² + m_ν(a∘)²)`, by boost maximization), and the
witnesses: `roundWitness_thm_fit`, `roundWitness_energy` (`u ≡ 1`, `G = 0`), and the perturbed
datum `u = 1 + x₃/2` with the nonzero rank-one compact `G f = ⟨x₃ f⟩ ε e₃`
(`perturbedApriori` discharges `FitApriori` for every datum with `2ū ≤ A_*`): there
`𝓕_1(ū, 0) = (ū, -(6L(1,0))⁻¹ ε e₃) ≠ (ū, 0) = 𝓕_0(ū, 0)` (`perturbed_Hom_one_seed`), and every
fitted point has `b ≠ 0` (`perturbedWitness_thm_fit`).
-/

@[expose] public section

namespace NullPenrose.Theorem12Fit

noncomputable section

open Real MeasureTheory Set Filter Topology Function
open NullPenrose.Schwarzschild NullPenrose.DelayAndDegree NullPenrose.SphereCalculus
open NullPenrose.Fit NullPenrose.Matrix2x2

/-! ## 1. Theorem 12 -/

/-- **The residual a priori input of `thm:fit`**: the bounds `a ≤ A_*`, `‖b‖ ≤ κ_* a` with
`κ_* < κ` at every fixed point of every `𝓕_t` in `closure 𝒪_*` (`lem:apriori`; the bound `ū ≤ a`
is derived, `FitData.ub_le_of_fixed`), and uniqueness of the seed (`lem:degree`; the
linearization is derived, `FitData.hasFDerivAt_seed`). -/
structure FitApriori (X : FitData) (G : SF →L[ℝ] Fld) where
  κs : ℝ
  hκs0 : 0 ≤ κs
  hκs : κs < X.κ
  upper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closure X.O, X.Hom G t p = p →
    p.1 ≤ X.A ∧ ‖p.2‖ ≤ κs * p.1
  uniq : ∀ p ∈ X.O, X.Hom G 0 p = p → p = (X.ub, 0)

/-- **Theorem 12 (`thm:fit`), fixed-point form**: `𝓕_1` has a fixed point in `𝒪_*`. -/
theorem thm_fit (X : FitData) {G : SF →L[ℝ] Fld} (hG : IsCompactOperator G)
    (P : FitApriori X G) : ∃ a : ℝ, ∃ b : Fld, (a, b) ∈ X.O ∧ X.Hom G 1 (a, b) = (a, b) := by
  obtain ⟨p, hp, hfix⟩ := exists_fixedPoint_of_apriori X.hub X.hA P.hκs0 P.hκs
    (X.continuous_uncurry_Hom G).continuousOn (X.exists_compact_Hom hG)
    (fun t ht p hp hfix => ⟨X.ub_le_of_fixed hp hfix, (P.upper t ht p hp hfix).1,
      (P.upper t ht p hp hfix).2⟩)
    (X.Hom_zero_seed G) P.uniq (X.hasFDerivAt_seed G)
  exact ⟨p.1, p.2, hp, hfix⟩

lemma ut_one (X : FitData) (x : Sph) : X.ut 1 x = X.u x := by unfold FitData.ut; ring

/-- **Theorem 12 (`thm:fit`), `eq:fit` form.** There are `a > 0`, a continuous field `b` with
`max |b| < d_c(a)`, and `ζ ∈ ℝ` such that, with `c = c(a, |b|)`, `L = L(a, |b|)` and
`𝒯⁺ = 𝒯⁺(u, a, |b|)` on every ray: `⟨c⟩ = ⟨u⟩` (first equation of `eq:fit`),
`ζ ⟨1/L⟩ = ⟨(𝒯⁺ - 1)/L⟩` (`eq:homotopy`), the source `𝒮 = (1 + ζ - 𝒯⁺)/L` has mean zero, and
`b = G(2𝒮)`, i.e. `H⁺ = 𝒮` for the solution operator `G` of `∂₊` (second equation). -/
theorem thm_fit_eqs (X : FitData) {G : SF →L[ℝ] Fld} (hG : IsCompactOperator G)
    (P : FitApriori X G) :
    ∃ a : ℝ, ∃ b : Fld, ∃ ζ : ℝ, (a, b) ∈ X.O ∧ X.Hom G 1 (a, b) = (a, b) ∧ 0 < a ∧
      X.ub ≤ a ∧ (∀ x, ‖b x‖ < dc a) ∧
      ∫ ω, intercept a ‖b (skyPt ω)‖ ∂skyProb = avg X.u ∧
      ζ * ∫ ω, 1 / Lker a ‖b (skyPt ω)‖ ∂skyProb =
        ∫ ω, (T0plus (X.u (skyPt ω)) a ‖b (skyPt ω)‖ - 1) / Lker a ‖b (skyPt ω)‖ ∂skyProb ∧
      ∫ ω, (1 + ζ - T0plus (X.u (skyPt ω)) a ‖b (skyPt ω)‖) / Lker a ‖b (skyPt ω)‖
        ∂skyProb = 0 ∧
      b = G ((2 : ℝ) • X.Sc (1, a, b)) ∧
      ∀ x, X.Sc (1, a, b) x = (1 + ζ - T0plus (X.u x) a ‖b x‖) / Lker a ‖b x‖ := by
  obtain ⟨a, b, hp, hfix⟩ := thm_fit X hG P
  have hcl : (a, b) ∈ closure X.O := subset_closure hp
  obtain ⟨hc, hb, hζ, hS, ec, eIL, eQT, eS⟩ := X.fixed_point_eqs hcl hfix
  have hp' := hp
  obtain ⟨h1, -, h3⟩ := hp'
  have ha : 0 < a := by linarith [X.hub]
  refine ⟨a, b, X.zeta (1, a, b), hp, hfix, ha, X.ub_le_of_fixed hcl hfix, fun x => ?_, ?_, ?_,
    ?_, hb, fun x => by rw [eS, ut_one]⟩
  · rw [dc_eq_mul]
    calc ‖b x‖ ≤ ‖b‖ := b.norm_coe_le_norm x
      _ < X.κ * a := h3
      _ < dc 1 * a := mul_lt_mul_of_pos_right X.hκ ha
  · rw [X.havg, ← hc]; unfold avg; simp only [ec]
  · have e1 : avg (X.ILc (1, a, b)) = ∫ ω, 1 / Lker a ‖b (skyPt ω)‖ ∂skyProb := by
      unfold avg; simp only [eIL]
    have e2 : avg (X.QTc (1, a, b)) =
        ∫ ω, (T0plus (X.u (skyPt ω)) a ‖b (skyPt ω)‖ - 1) / Lker a ‖b (skyPt ω)‖ ∂skyProb := by
      unfold avg; simp only [eQT, ut_one]
    rw [← e1, ← e2, hζ]
  · rw [← hS]; unfold avg; simp only [eS, ut_one]

/-! ## 2. Round-generator data in ambient form -/

lemma dot_ofLp (x : Fit.E3) : WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, dot3]
  ring

lemma norm_sq_toLp (v : V3) : ‖(WithLp.toLp 2 v : Fit.E3)‖ ^ 2 = v ⬝ᵥ v := by
  rw [← dot_ofLp]

lemma avg_pos {g : SF} (h : ∀ x, 0 < g x) : 0 < avg g := by
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_univ (X := Sph)).exists_isMinOn univ_nonempty
    g.continuous.continuousOn
  exact lt_of_lt_of_le (h x₀) (le_avg_of_le fun x => hx₀ (mem_univ x))

/-- **Round-generator data of class `𝒟`**: the terminal radius `u` of the round generators
`E = (s + u) Id` as an ambient `C¹` function positive on the sphere, the continuous currents and
the transverse expansions `p₀ ≥ 0` of `SkyTransport.RoundSkyCone`, and the size parameters
`A_*`, `κ < d_c(1)` of `𝒪_*`. -/
structure RoundDatum where
  uA : V3 → ℝ
  huA : ContDiff ℝ 1 uA
  huApos : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < uA x
  Cv : ℝ × ℝ → V3
  hCv : Continuous Cv
  p0 : ℝ × ℝ → ℝ
  hp0 : ∀ ω, 0 ≤ p0 ω
  hp0c : ContinuousOn p0 skyDomain
  A : ℝ
  κ : ℝ
  hκ0 : 0 < κ
  hκ : κ < dc 1
  hA : ∫ ω, uA (nVec ω.1 ω.2) ∂skyProb ≤ A

namespace RoundDatum

variable (Dt : RoundDatum)

/-- The terminal radius on the sky. -/
def uS : SF := ⟨fun x => Dt.uA (WithLp.ofLp (x : Fit.E3)),
  Dt.huA.continuous.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)⟩

lemma uS_skyPt (ω : ℝ × ℝ) : Dt.uS (skyPt ω) = Dt.uA (nVec ω.1 ω.2) := rfl

lemma uS_pos (x : Sph) : 0 < Dt.uS x := by
  apply Dt.huApos
  rw [dot_ofLp, mem_sphere_zero_iff_norm.1 x.2, one_pow]

lemma hupos (θ φ : ℝ) : 0 < Dt.uA (nVec θ φ) := Dt.huApos _ (nVec_dot_self (θ := θ) (φ := φ))

lemma avg_uS : avg Dt.uS = ∫ ω, Dt.uA (nVec ω.1 ω.2) ∂skyProb := rfl

/-- The fit data of `Dt`. -/
def toFitData : FitData where
  ub := avg Dt.uS
  A := Dt.A
  κ := Dt.κ
  u := Dt.uS
  hub := avg_pos Dt.uS_pos
  hA := Dt.hA
  hκ0 := Dt.hκ0
  hκ := Dt.hκ
  havg := rfl

/-- The flat current density `w = (C + (u - s)∇u)/(s + u)²` of the round generators. -/
def flatW (ω : ℝ × ℝ) (s : ℝ) : V3 :=
  ((s + Dt.uA (nVec ω.1 ω.2)) ^ 2)⁻¹ • (Dt.Cv ω + (Dt.uA (nVec ω.1 ω.2) - s) • SkyTransport.gradS Dt.uA ω.1 ω.2)

/-- The doubled flat energy `2𝓔_* = ⟨u + r_i² p₀ + ∫|w|²⟩` of `eq:flat` (`r_i = u`). -/
def flatE2 : ℝ :=
  ∫ ω, (Dt.uA (nVec ω.1 ω.2) + Dt.uA (nVec ω.1 ω.2) ^ 2 * Dt.p0 ω +
    ∫ s in Ioi (0:ℝ), Dt.flatW ω s ⬝ᵥ Dt.flatW ω s) ∂skyProb

/-- The area radius `a∘ = ⟨u²⟩^{1/2}`. -/
def aCirc : ℝ := Real.sqrt (∫ ω, Dt.uA (nVec ω.1 ω.2) ^ 2 ∂skyProb)

end RoundDatum

/-- **Elliptic regularity of the fitted field** (residual hypothesis): every fixed point of `𝓕_1`
in `𝒪_*` is the trace on the sky of an ambient `C²` tangent field `B` with `div B = 2𝒮`,
`curl B = 0`, i.e. `H⁺ = 𝒮`. -/
def EllipticRegularity (X : FitData) (G : SF →L[ℝ] Fld) : Prop :=
  ∀ a : ℝ, ∀ b : Fld, (a, b) ∈ X.O → X.Hom G 1 (a, b) = (a, b) →
    ∃ B : V3 → V3, ContDiff ℝ 2 B ∧ (∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0) ∧
      (∀ ω : ℝ × ℝ, (WithLp.toLp 2 (B (nVec ω.1 ω.2)) : Fit.E3) = b (skyPt ω)) ∧
      (∀ ω : ℝ × ℝ, divS B ω.1 ω.2 = 2 * X.Sc (1, a, b) (skyPt ω)) ∧
      ∀ ω : ℝ × ℝ, curlS B ω.1 ω.2 = 0

/-! ## 3. The fitted round cone -/

section Cone

variable (Dt : RoundDatum) {G : SF →L[ℝ] Fld} (hG : IsCompactOperator G)
  (P : FitApriori Dt.toFitData G) (hreg : EllipticRegularity Dt.toFitData G)
include hG P hreg

/-- **The fitted cone**: the solved round cone of `SkyTransport` at the fixed point of `𝓕_1`
given by `thm_fit`, with `fit_mean` and `fit_plus` derived from the fixed-point equations. -/
theorem exists_fittedCone :
    ∃ C : SkyTransport.RoundSkyCone, C.u = Dt.uA ∧ C.Cv = Dt.Cv ∧ C.p0 = Dt.p0 := by
  set X := Dt.toFitData
  obtain ⟨a, b, hp, hfix⟩ := thm_fit X hG P
  have hcl : (a, b) ∈ closure X.O := subset_closure hp
  obtain ⟨hc, -, -, -, ec, -, -, eS⟩ := X.fixed_point_eqs hcl hfix
  obtain ⟨B, hB, htan, hBb, hdiv, hcurl⟩ := hreg a b hp hfix
  obtain ⟨h1, -, h3⟩ := hp
  have ha : 0 < a := by have := X.hub; simp only [X] at h1 ⊢; linarith
  have hsq : ∀ θ φ, Real.sqrt (sqS B θ φ) = ‖b (skyPt (θ, φ))‖ := fun θ φ => by
    unfold sqS
    rw [← norm_sq_toLp, hBb (θ, φ), Real.sqrt_sq (norm_nonneg _)]
  have hsub : ∀ θ φ, sqS B θ φ < dc a ^ 2 := fun θ φ => by
    have hs := hsq θ φ
    have h0 : 0 ≤ sqS B θ φ := dot_self_nonneg' _
    have hlt : ‖b (skyPt (θ, φ))‖ < dc a := by
      rw [dc_eq_mul]
      calc ‖b (skyPt (θ, φ))‖ ≤ ‖b‖ := b.norm_coe_le_norm _
        _ < X.κ * a := h3
        _ < dc 1 * a := mul_lt_mul_of_pos_right X.hκ ha
    rw [← hs] at hlt
    have := Real.sqrt_lt' (dc_pos ha) |>.1 hlt
    linarith
  refine ⟨{
      a := a, ha := ha, b := B, hb := hB, htan := htan, hsub := hsub, u := Dt.uA,
      hu := Dt.huA, hupos := Dt.hupos, Cv := Dt.Cv, hCv := Dt.hCv, p0 := Dt.p0, hp0 := Dt.hp0,
      hp0c := Dt.hp0c, ζ := ((X.zeta (1, a, b) : ℝ) : ℂ),
      fit_mean := ?_, fit_plus := ?_ }, rfl, rfl, rfl⟩
  · simp only [hsq]
    have e1 : ∫ ω : ℝ × ℝ, intercept a ‖b (skyPt (ω.1, ω.2))‖ ∂skyProb = avg (X.Cc (1, a, b)) := by
      unfold avg; simp only [ec]
    rw [e1, hc]
    rfl
  · intro ω
    set N := SkyTransport.skyRay a ha B hsub Dt.uA Dt.hupos ω
    have hζr : N.ζr = (N.L : ℂ) * plus N.H + plus N.Tm - 1 := by
      rw [NonzeroImpactRay.ζr, NonzeroImpactRay.M, NonzeroImpactAndBalance.plus_sub, plus_add,
        plus_smul, NonzeroImpactAndBalance.plus_one]
    have hH : plus N.H = ((divS B ω.1 ω.2 / 2 : ℝ) : ℂ) + ((curlS B ω.1 ω.2 / 2 : ℝ) : ℂ) *
        Complex.I := by
      rw [SkyTransport.skyRay_H, AdaptedFrame.plus_Hadapt, NonzeroImpactAndBalance.plus_Hframe]
    have hT : plus N.Tm = ((T0plus (Dt.uA (nVec ω.1 ω.2)) a (Real.sqrt (sqS B ω.1 ω.2)) : ℝ) : ℂ) :=
      plus_Tm_roundRay ha (dot_self_nonneg' _) (hsub ω.1 ω.2) (Dt.hupos ω.1 ω.2) _
    have hL : N.L = Lker a (Real.sqrt (sqS B ω.1 ω.2)) := rfl
    have hS := eS (skyPt ω)
    rw [ut_one] at hS
    have hd := hdiv ω
    rw [hS] at hd
    have hcu := hcurl ω
    have hω : skyPt (ω.1, ω.2) = skyPt ω := rfl
    have hux : X.u (skyPt ω) = Dt.uA (nVec ω.1 ω.2) := rfl
    rw [hζr, hH, hT, hL, hd, hcu, hsq, hω, hux]
    set L := Lker a ‖b (skyPt ω)‖
    have hLpos : 0 < L := (X.subcrit_of_closure hcl (skyPt ω)).Lker_pos
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hLpos.ne'
    push_cast
    field_simp
    ring

/-- **`2𝓔_* ≥ a∘` for round-generator data, with no fitted triple assumed**
(`thm:abstract` for this class): the fitted triple comes from `thm_fit`. -/
theorem thm_abstract_complete : Dt.aCirc ≤ Dt.flatE2 := by
  obtain ⟨C, hu, hCv, hp0⟩ := exists_fittedCone Dt hG P hreg
  have h := C.energy_ge
  have eA : C.toSolved.toFitted.aC = Dt.aCirc := by
    show Real.sqrt (∫ ω, (C.ray ω).X.r 0 ^ 2 ∂skyProb) = _
    simp only [SkyTransport.skyRay_r0, hu]
    rfl
  have eE : C.toSolved.toFitted.Estar2 = Dt.flatE2 := by
    show ∫ ω, ((C.ray ω).X.u + (C.ray ω).X.r 0 ^ 2 * C.p0 ω + C.Cflat ω) ∂skyProb = _
    simp only [SkyTransport.skyRay_r0, SkyTransport.skyRay_u]
    unfold RoundDatum.flatE2
    congr 1
    funext ω
    simp only [SkyTransport.RoundSkyCone.Cflat, RoundRay.Cflat, RoundRay.wv,
      SkyTransport.skyRay_u, hu, hCv, hp0, RoundDatum.flatW]
  rw [eA, eE] at h
  exact h

end Cone

/-! ## 4. The finite-distance inequality by boost maximization -/

/-- **`thm:finite` (`eq:main`) for round-generator data, with the fit derived.** In every boost
frame `v` (`|v| < 1`) the data are round-generator data `Dt v` with the residual analytic input;
`eq:balance` (`hbal`, with `extra ≥ 0`) and `⟨u²⟩ ≥ a∘²` hold. Then
`𝓔 ≥ √(|𝐃|² + m_ν(a∘)²)`; in particular the measured four-vector is timelike. -/
theorem thm_finite_complete {En aC ν : ℝ} {Dv : FiniteInequality.E3} (haC : 0 < aC)
    (hν : 0 ≤ ν) (Dt : FiniteInequality.E3 → RoundDatum)
    (G : FiniteInequality.E3 → (SF →L[ℝ] Fld)) (hG : ∀ v, IsCompactOperator (G v))
    (P : ∀ v, FitApriori (Dt v).toFitData (G v))
    (hreg : ∀ v, EllipticRegularity (Dt v).toFitData (G v))
    (hmean : ∀ v, aC ^ 2 ≤ ∫ ω, (Dt v).uA (nVec ω.1 ω.2) ^ 2 ∂skyProb)
    (extra : FiniteInequality.E3 → ℝ) (hextra : ∀ v, 0 ≤ extra v)
    (hbal : ∀ v, ‖v‖ < 1 → 2 * FiniteInequality.boostedEnergy En Dv v =
      (Dt v).flatE2 + ν * ((∫ ω, (Dt v).uA (nVec ω.1 ω.2) ^ 3 ∂skyProb) + extra v)) :
    Real.sqrt (‖Dv‖ ^ 2 + FiniteInequality.mν ν aC ^ 2) ≤ En := by
  have hm : 0 < FiniteInequality.mν ν aC := by unfold FiniteInequality.mν; positivity
  apply FiniteInequality.lorentz_invariant_mass_bound hm
  intro v hv
  have hstar0 := thm_abstract_complete (Dt v) (hG v) (P v) (hreg v)
  have hcont : Continuous fun ω : ℝ × ℝ => (Dt v).uA (nVec ω.1 ω.2) :=
    (Dt v).huA.continuous.comp continuous_nVec
  have hstar : aC ≤ (Dt v).flatE2 := by
    refine le_trans ?_ hstar0
    unfold RoundDatum.aCirc
    rw [← Real.sqrt_sq haC.le]
    exact Real.sqrt_le_sqrt (hmean v)
  have hb := (FiniteInequality.balance (P := skyProb) (u := fun ω => (Dt v).uA (nVec ω.1 ω.2))
    haC.le hν (fun ω => ((Dt v).hupos ω.1 ω.2).le)
    (integrable_skyProb (hcont.pow 2).continuousOn) (integrable_skyProb (hcont.pow 3).continuousOn)
    (hmean v) (hextra v) (hbal v hv) hstar).2
  have hs : 0 < Real.sqrt (1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
  unfold FiniteInequality.boostedEnergy at hb
  have : FiniteInequality.mν ν aC ≤ (En - inner ℝ v Dv) / Real.sqrt (1 - ‖v‖ ^ 2) := by linarith
  rw [le_div_iff₀ hs] at this
  linarith

/-! ## 5. Witnesses -/

/-- The constant terminal radius `u ≡ 1`, with zero currents and expansions. -/
def roundDatum : RoundDatum where
  uA := fun _ => 1
  huA := contDiff_const
  huApos := fun _ _ => one_pos
  Cv := fun _ => 0
  hCv := continuous_const
  p0 := fun _ => 0
  hp0 := fun _ => le_rfl
  hp0c := continuousOn_const
  A := 1
  κ := 1
  hκ0 := one_pos
  hκ := by unfold dc; nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  hA := by simp

lemma roundDatum_ub : roundDatum.toFitData.ub = 1 := by
  show avg roundDatum.uS = 1
  have : roundDatum.uS = ContinuousMap.const Sph 1 := rfl
  rw [this, avg_const]

/-- With `G = 0` every fixed point of every `𝓕_t` in `closure 𝒪_*` is `(ū, 0)`: the field
vanishes and `⟨c(a, 0)⟩ = a` forces `a = ū`. -/
lemma fixed_zero_G (X : FitData) {t : ℝ} {p : ℝ × Fld} (hp : p ∈ closure X.O)
    (hfix : X.Hom 0 t p = p) : p = (X.ub, 0) := by
  have h2 := congrArg Prod.snd hfix
  simp only [FitData.Hom] at h2
  have hb : p.2 = 0 := h2.symm
  have h1 := congrArg Prod.fst hfix
  simp only [FitData.Hom] at h1
  have hc : avg (X.Cc (t, p.1, p.2)) = X.ub := by linarith
  have hp' : (p.1, p.2) ∈ closure X.O := hp
  have hcc : X.Cc (t, p.1, p.2) = ContinuousMap.const Sph p.1 := by
    ext x
    rw [FitData.Cc_apply]
    unfold FitData.cpt FitData.cK
    rw [(X.clamp_eq hp' x).1, (X.clamp_eq hp' x).2, hb]
    simp [intercept_zero]
  rw [hcc, avg_const] at hc
  exact Prod.ext hc hb

/-- The a priori input for `G = 0` (any data). -/
def zeroApriori (X : FitData) : FitApriori X 0 where
  κs := 0
  hκs0 := le_rfl
  hκs := X.hκ0
  upper := fun t _ p hp hfix => by
    rw [fixed_zero_G X hp hfix]
    exact ⟨X.hA, by simp⟩
  uniq := fun p hp hfix => fixed_zero_G X (subset_closure hp) hfix

/-- **Round witness of `thm_fit`** (`u ≡ 1`, `G = 0`): the fixed point is the seed `(1, 0)`. -/
theorem roundWitness_thm_fit :
    ∃ a : ℝ, ∃ b : Fld, (a, b) ∈ roundDatum.toFitData.O ∧
      roundDatum.toFitData.Hom 0 1 (a, b) = (a, b) ∧ a = 1 ∧ b = 0 := by
  obtain ⟨a, b, hp, hfix⟩ := thm_fit roundDatum.toFitData isCompactOperator_zero
    (zeroApriori _)
  have := fixed_zero_G _ (subset_closure hp) hfix
  rw [roundDatum_ub] at this
  exact ⟨a, b, hp, hfix, congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **Round witness of `thm_abstract_complete`**: for `u ≡ 1` with `G = 0` the regularity holds
with `B = 0` (the source vanishes), and the theorem gives `a∘ = 1 ≤ 2𝓔_* = 1`. -/
theorem roundWitness_energy : roundDatum.aCirc ≤ roundDatum.flatE2 := by
  refine thm_abstract_complete roundDatum isCompactOperator_zero (zeroApriori _) ?_
  intro a b hp hfix
  have hseed := fixed_zero_G _ (subset_closure hp) hfix
  rw [roundDatum_ub] at hseed
  have ha : a = 1 := congrArg Prod.fst hseed
  have hb : b = 0 := congrArg Prod.snd hseed
  subst ha hb
  refine ⟨fun _ => 0, contDiff_const, fun _ _ => by simp, fun ω => ?_, fun ω => ?_, fun ω => ?_⟩
  · ext i; simp
  · set X := roundDatum.toFitData
    have hT : ∀ x, X.Tpt ((1, 1, 0), x) = 1 := fun x => by
      unfold FitData.Tpt FitData.TK FitData.ut FitData.dC
      have hu : X.u x = 1 := rfl
      have hub : X.ub = 1 := roundDatum_ub
      have haC : X.aC 1 = 1 := X.aC_eq (by rw [hub]; norm_num)
      simp only [hu, hub, haC, ContinuousMap.zero_apply, norm_zero]
      rw [min_eq_left (by have := X.hκ0; positivity), T0plus_zero, roundT_eq one_pos]
      norm_num
    have hQT : X.QTc (1, 1, 0) = 0 := by
      ext x; rw [FitData.QTc_apply]; unfold FitData.QTpt; rw [hT]; simp
    have hζ : X.zeta (1, 1, 0) = 0 := by unfold FitData.zeta; rw [hQT]; simp [avg]
    rw [FitData.Sc_apply]
    unfold FitData.Spt
    rw [hT, hζ]
    simp [divS]
  · simp [curlS]

/-! ## 6. A perturbed witness with a nonzero compact `G` -/

section Perturbed

/-- The rank-one operator `G f = ⟨w f⟩ V`. -/
def rankOne (w : SF) (V : Fld) : SF →L[ℝ] Fld :=
  (avgL.comp (ContinuousLinearMap.mul ℝ SF w)).smulRight V

lemma rankOne_apply (w : SF) (V : Fld) (f : SF) : rankOne w V f = avg (w * f) • V := rfl

theorem isCompactOperator_rankOne (w : SF) (V : Fld) : IsCompactOperator (rankOne w V) := by
  set L : SF →L[ℝ] ℝ := avgL.comp (ContinuousLinearMap.mul ℝ SF w)
  refine ⟨(fun r : ℝ => r • V) '' Icc (-‖L‖) ‖L‖,
    isCompact_Icc.image (continuous_id.smul continuous_const), ?_⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun f hf => ?_
  refine ⟨L f, abs_le.1 ?_, rfl⟩
  rw [← Real.norm_eq_abs]
  calc ‖L f‖ ≤ ‖L‖ * ‖f‖ := L.le_opNorm f
    _ ≤ ‖L‖ * 1 := by gcongr; exact (mem_ball_zero_iff.1 hf).le
    _ = ‖L‖ := mul_one _

/-- A uniform bound of the sources on `closure 𝒪_*` (`FitData.exists_bounds`). -/
def msOf (X : FitData) : ℝ := Classical.choose (Classical.choose_spec X.exists_bounds)

lemma msOf_spec (X : FitData) : 0 ≤ msOf X ∧ ∀ z ∈ X.ParBox, ‖X.Sc z‖ ≤ msOf X := by
  have h := Classical.choose_spec (Classical.choose_spec X.exists_bounds)
  exact ⟨h.1, fun z hz => (h.2 z hz).2⟩

/-- `κ_* = min(1/2, κ/2)`. -/
def κsOf (X : FitData) : ℝ := min (1 / 2) (X.κ / 2)

lemma κsOf_pos (X : FitData) : 0 < κsOf X := lt_min (by norm_num) (by linarith [X.hκ0])

lemma κsOf_lt (X : FitData) : κsOf X < X.κ := (min_le_right _ _).trans_lt (by linarith [X.hκ0])

lemma κsOf_le (X : FitData) : κsOf X ≤ 1 / 2 := min_le_left _ _

/-- The size `ε` of the perturbing field. -/
def epsOf (X : FitData) (w : SF) : ℝ := κsOf X * X.ub / (2 * (msOf X + 1) * (‖w‖ + 1))

lemma epsOf_pos (X : FitData) (w : SF) : 0 < epsOf X w := by
  unfold epsOf
  have := κsOf_pos X; have := X.hub; have := (msOf_spec X).1
  positivity

/-- `e₃ = n(0, 0)`. -/
def e3 : Fit.E3 := WithLp.toLp 2 (nVec 0 0)

/-- The perturbing field `ε e₃`. -/
def Vof (X : FitData) (w : SF) : Fld := epsOf X w • ContinuousMap.const Sph e3

/-- **The perturbing operator** `G f = ⟨w f⟩ ε e₃`. -/
def Gpert (X : FitData) (w : SF) : SF →L[ℝ] Fld := rankOne w (Vof X w)

lemma norm_Vof_le (X : FitData) (w : SF) : ‖Vof X w‖ ≤ epsOf X w := by
  unfold Vof
  rw [norm_smul, Real.norm_of_nonneg (epsOf_pos X w).le]
  have : ‖ContinuousMap.const Sph e3‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).2 fun x => by simp [e3, norm_toLp_nVec]
  exact mul_le_of_le_one_right (epsOf_pos X w).le this

lemma Vof_ne_zero (X : FitData) (w : SF) : Vof X w ≠ 0 := by
  intro h
  have h1 := congrArg (fun V : Fld => ‖V (skyPt (0, 0))‖) h
  simp only [Vof, ContinuousMap.smul_apply, ContinuousMap.const_apply, ContinuousMap.zero_apply,
    norm_zero, norm_smul, e3, norm_toLp_nVec, mul_one, Real.norm_of_nonneg (epsOf_pos X w).le] at h1
  exact (epsOf_pos X w).ne' h1

lemma norm_Gpert_le (X : FitData) (w f : SF) : ‖Gpert X w f‖ ≤ ‖w‖ * ‖f‖ * epsOf X w := by
  rw [Gpert, rankOne_apply, norm_smul, Real.norm_eq_abs]
  gcongr
  · exact (abs_avg_le _).trans (norm_mul_le _ _)
  · exact norm_Vof_le X w

/-- For a constant field the `t = 0` source vanishes: all kernels are constant on the sky. -/
lemma Sc_zero_const (X : FitData) (a : ℝ) (v : Fit.E3) :
    X.Sc (0, a, ContinuousMap.const Sph v) = 0 := by
  have hT : ∀ x, X.Tpt ((0, a, ContinuousMap.const Sph v), x) = X.TK X.ub a v := fun x => by
    unfold FitData.Tpt FitData.ut; simp
  have hL : ∀ x, X.Lpt ((0, a, ContinuousMap.const Sph v), x) = X.LK a v := fun x => rfl
  have hLpos := X.LK_pos a v
  have hQT : X.QTc (0, a, ContinuousMap.const Sph v) =
      ContinuousMap.const Sph ((X.TK X.ub a v - 1) / X.LK a v) := by
    ext x; rw [FitData.QTc_apply]; unfold FitData.QTpt; rw [hT, hL]; rfl
  have hIL : X.ILc (0, a, ContinuousMap.const Sph v) = ContinuousMap.const Sph (1 / X.LK a v) := by
    ext x; rw [FitData.ILc_apply]; unfold FitData.ILpt; rw [hL]; rfl
  have hζ : X.zeta (0, a, ContinuousMap.const Sph v) = X.TK X.ub a v - 1 := by
    unfold FitData.zeta; rw [hQT, hIL, avg_const, avg_const]; field_simp
  ext x
  rw [FitData.Sc_apply]; unfold FitData.Spt; rw [hT, hL, hζ]
  simp only [ContinuousMap.zero_apply]
  ring

/-- With `b = 0` a fixed point of `𝓕_t` in `closure 𝒪_*` has `a = ū`. -/
lemma fst_eq_of_fixed_zero (X : FitData) {G : SF →L[ℝ] Fld} {t a : ℝ}
    (hp : (a, (0 : Fld)) ∈ closure X.O) (hfix : X.Hom G t (a, 0) = (a, 0)) : a = X.ub := by
  have h1 := congrArg Prod.fst hfix
  simp only [FitData.Hom] at h1
  have hc : avg (X.Cc (t, a, 0)) = X.ub := by linarith
  have hcc : X.Cc (t, a, 0) = ContinuousMap.const Sph a := by
    ext x
    rw [FitData.Cc_apply]
    unfold FitData.cpt FitData.cK
    rw [(X.clamp_eq hp x).1, (X.clamp_eq hp x).2]
    simp [intercept_zero]
  rwa [hcc, avg_const] at hc

/-- **`FitApriori` for the rank-one perturbation**, for every datum with `2ū ≤ A_*`: a fixed point
has `b = ⟨w 2𝒮⟩ ε e₃`, so `|b| ≤ 2‖w‖ M_S ε ≤ κ_* ū ≤ κ_* a`; then `c ≥ a - 2|b|²/a ≥ a/2`
(`Subcrit.delay_quadratic`) gives `a ≤ 2ū ≤ A_*`. At `t = 0` the field `b` is constant on the
sky, so `𝒮_0 = 0`, `b = 0` and `a = ū`. -/
def perturbedApriori (X : FitData) (w : SF) (hA2 : 2 * X.ub ≤ X.A) : FitApriori X (Gpert X w) where
  κs := κsOf X
  hκs0 := (κsOf_pos X).le
  hκs := κsOf_lt X
  upper := fun t ht p hp hfix => by
    have hub := X.hub
    have ha := X.ub_le_of_fixed hp hfix
    have ha0 : 0 < p.1 := by linarith
    have hS := (msOf_spec X).2 _ (X.mem_ParBox ht hp)
    have hMS := (msOf_spec X).1
    have hκ := κsOf_pos X
    have hb : p.2 = Gpert X w ((2 : ℝ) • X.Sc (t, p.1, p.2)) := (congrArg Prod.snd hfix).symm
    have key : ‖w‖ * (2 * msOf X) * epsOf X w ≤ κsOf X * X.ub := by
      unfold epsOf
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hκ.le hub.le)
        (add_nonneg (add_nonneg hMS (norm_nonneg w)) zero_le_one)]
    have hnorm : ‖p.2‖ ≤ κsOf X * p.1 := by
      rw [hb]
      refine (norm_Gpert_le X w _).trans ?_
      rw [norm_smul, Real.norm_two]
      calc ‖w‖ * (2 * ‖X.Sc (t, p.1, p.2)‖) * epsOf X w
          ≤ ‖w‖ * (2 * msOf X) * epsOf X w := by
            have := epsOf_pos X w
            gcongr
        _ ≤ κsOf X * X.ub := key
        _ ≤ κsOf X * p.1 := by gcongr
    have h1 := congrArg Prod.fst hfix
    simp only [FitData.Hom] at h1
    have hc : avg (X.Cc (t, p.1, p.2)) = X.ub := by linarith
    have hp' : (p.1, p.2) ∈ closure X.O := hp
    have hlow : ∀ x, p.1 / 2 ≤ X.Cc (t, p.1, p.2) x := fun x => by
      rw [FitData.Cc_apply]
      unfold FitData.cpt FitData.cK
      rw [(X.clamp_eq hp' x).1, (X.clamp_eq hp' x).2]
      have hd0 := norm_nonneg (p.2 x)
      have hd2 : ‖p.2 x‖ ≤ p.1 / 2 := ((p.2.norm_coe_le_norm x).trans hnorm).trans
        (by nlinarith [κsOf_le X])
      have hq := (X.subcrit_of_closure hp' x).delay_quadratic (by linarith)
      have : 2 * ‖p.2 x‖ ^ 2 / p.1 ≤ p.1 / 2 := by
        rw [div_le_iff₀ ha0]
        nlinarith [mul_le_mul hd2 hd2 hd0 (by linarith)]
      linarith
    have := le_avg_of_le hlow
    exact ⟨by linarith, hnorm⟩
  uniq := fun p hp hfix => by
    have hb : p.2 = Gpert X w ((2 : ℝ) • X.Sc (0, p.1, p.2)) := (congrArg Prod.snd hfix).symm
    have hconst : p.2 = ContinuousMap.const Sph
        ((avg (w * ((2 : ℝ) • X.Sc (0, p.1, p.2))) * epsOf X w) • e3) := by
      conv_lhs => rw [hb]
      ext1 x
      simp only [Gpert, rankOne_apply, Vof, ContinuousMap.smul_apply, ContinuousMap.const_apply,
        smul_smul]
    have hb0 : p.2 = 0 := by
      rw [hb, hconst, Sc_zero_const, smul_zero, map_zero]
    have hp0 : (p.1, (0 : Fld)) ∈ closure X.O := by rw [← hb0]; exact subset_closure hp
    have hfix0 : X.Hom (Gpert X w) 0 (p.1, 0) = (p.1, 0) := by rw [← hb0]; exact hfix
    exact Prod.ext (fst_eq_of_fixed_zero X hp0 hfix0) hb0

/-! ### The datum `u = 1 + x₃/2` -/

lemma integral_sin_mul_cos : ∫ θ in (0:ℝ)..π, sin θ * cos θ = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (f := fun θ => sin θ * sin θ / 2) (f' := fun θ => sin θ * cos θ)
    (fun θ _ => by
      convert ((hasDerivAt_sin θ).fun_mul (hasDerivAt_sin θ)).div_const 2 using 1; ring)
    ((continuous_sin.mul continuous_cos).intervalIntegrable _ _)
  rw [h]; simp

lemma integral_sin_mul_cos_sq : ∫ θ in (0:ℝ)..π, sin θ * cos θ ^ 2 = 2 / 3 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (f := fun θ => -(cos θ * cos θ * cos θ) / 3) (f' := fun θ => sin θ * cos θ ^ 2)
    (fun θ _ => by
      convert (((hasDerivAt_cos θ).fun_mul (hasDerivAt_cos θ)).fun_mul
        (hasDerivAt_cos θ)).neg.div_const 3 using 1; ring)
    ((continuous_sin.mul (continuous_cos.pow 2)).intervalIntegrable _ _)
  rw [h]; norm_num [cos_pi]

/-- Sky means of functions of the polar angle: `⟨g(θ)⟩ = ½∫_0^π sin θ g(θ) dθ`. -/
lemma integral_skyProb_θ {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ω, g ω.1 ∂skyProb = 1 / 2 * ∫ θ in (0:ℝ)..π, sin θ * g θ := by
  rw [integral_skyProb (F := fun p : ℝ × ℝ => g p.1) (hg.comp continuous_fst).continuousOn]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  rw [mul_comm, ← div_eq_mul_inv, div_eq_iff (by positivity)]
  ring

lemma integral_u_pert : ∫ ω, (1 + nVec ω.1 ω.2 2 / 2) ∂skyProb = 1 := by
  have e2 : ∫ θ in (0:ℝ)..π, sin θ * (1 + cos θ / 2) = 2 := by
    have e : (fun θ => sin θ * (1 + cos θ / 2)) = fun θ => sin θ + 1 / 2 * (sin θ * cos θ) :=
      funext fun θ => by ring
    rw [e, intervalIntegral.integral_add (f := fun θ => sin θ)
      (g := fun θ => 1 / 2 * (sin θ * cos θ)) (continuous_sin.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_sin.mul continuous_cos)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_sin, integral_sin_mul_cos]
    norm_num
  calc ∫ ω, (1 + nVec ω.1 ω.2 2 / 2) ∂skyProb = ∫ ω, (fun θ => 1 + cos θ / 2) ω.1 ∂skyProb := by
        congr 1
    _ = 1 / 2 * ∫ θ in (0:ℝ)..π, sin θ * (1 + cos θ / 2) :=
        integral_skyProb_θ (g := fun θ => 1 + cos θ / 2) (by fun_prop)
    _ = 1 := by rw [e2]; norm_num

/-- **A sky-dependent terminal radius** `u = 1 + x₃/2` (`⟨u⟩ = 1`), with `A_* = 2`. -/
def perturbedDatum : RoundDatum where
  uA := fun x => 1 + x 2 / 2
  huA := by fun_prop
  huApos := fun x hx => by
    rw [dot3] at hx
    nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
  Cv := fun _ => 0
  hCv := continuous_const
  p0 := fun _ => 0
  hp0 := fun _ => le_rfl
  hp0c := continuousOn_const
  A := 2
  κ := 1
  hκ0 := one_pos
  hκ := by unfold dc; nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  hA := integral_u_pert.le.trans (by norm_num)

lemma perturbed_ub : perturbedDatum.toFitData.ub = 1 := integral_u_pert

lemma perturbed_u (ω : ℝ × ℝ) : perturbedDatum.toFitData.u (skyPt ω) = 1 + cos ω.1 / 2 := by
  show 1 + nVec ω.1 ω.2 2 / 2 = _
  simp [nVec]

/-- The terminal radius is not constant on the sky. -/
theorem perturbed_u_ne :
    perturbedDatum.toFitData.u (skyPt (0, 0)) ≠ perturbedDatum.toFitData.u (skyPt (π, 0)) := by
  rw [perturbed_u, perturbed_u]; norm_num [cos_pi]

/-- The weight `w = x₃`. -/
def x3 : SF := ⟨fun x => WithLp.ofLp (x : Fit.E3) 2,
  ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val⟩

lemma x3_skyPt (ω : ℝ × ℝ) : x3 (skyPt ω) = cos ω.1 := by
  show nVec ω.1 ω.2 2 = _
  simp [nVec]

/-- **`𝓕_1` moves the seed**: for `u = 1 + x₃/2` and `G f = ⟨x₃ f⟩ ε e₃`,
`𝓕_1(1, 0) = (1, -(6L(1,0))⁻¹ ε e₃)`, from `𝒯⁺(u, 1, 0) = 1 + (u - 1)/2`, `ζ = 0`,
`𝒮_1(1, 0) = -x₃/(4L)` and `⟨x₃²⟩ = 1/3`; whereas `𝓕_0(1, 0) = (1, 0)`. -/
theorem perturbed_Hom_one_seed :
    perturbedDatum.toFitData.Hom (Gpert perturbedDatum.toFitData x3) 1 (1, 0) =
      (1, (-(1 / (6 * Lker 1 0))) • Vof perturbedDatum.toFitData x3) := by
  set X := perturbedDatum.toFitData
  have hub : X.ub = 1 := perturbed_ub
  have haC : X.aC 1 = 1 := X.aC_eq (by rw [hub]; norm_num)
  have hdC : X.dC 1 0 = 0 := by
    unfold FitData.dC; rw [norm_zero, haC, min_eq_left (by have := X.hκ0; positivity)]
  have hT : ∀ x, X.Tpt ((1, 1, 0), x) = 1 + (X.u x - 1) / 2 := fun x => by
    unfold FitData.Tpt FitData.TK
    rw [ut_one, ContinuousMap.zero_apply, haC, hdC, T0plus_zero, roundT_eq one_pos]
    ring
  have hL : ∀ x, X.Lpt ((1, 1, 0), x) = Lker 1 0 := fun x => by
    unfold FitData.Lpt FitData.LK
    rw [ContinuousMap.zero_apply, haC, hdC]
  have hL0 : 0 < Lker 1 0 := by
    have := X.Lpt_pos ((1, 1, 0), skyPt (0, 0)); rwa [hL] at this
  have hQT : X.QTc (1, 1, 0) = (1 / (2 * Lker 1 0)) • (X.u - ContinuousMap.const Sph 1) := by
    ext x
    rw [FitData.QTc_apply]; unfold FitData.QTpt; rw [hT, hL]
    simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply,
      smul_eq_mul]
    field_simp
    ring
  have hIL : X.ILc (1, 1, 0) = ContinuousMap.const Sph (1 / Lker 1 0) := by
    ext x; rw [FitData.ILc_apply]; unfold FitData.ILpt; rw [hL]; rfl
  have hζ : X.zeta (1, 1, 0) = 0 := by
    unfold FitData.zeta
    rw [hQT, hIL, avg_smul, avg_sub, avg_const, avg_const, X.havg, hub]
    simp
  have hS : ∀ x, X.Sc (1, 1, 0) x = -(X.u x - 1) / (2 * Lker 1 0) := fun x => by
    rw [FitData.Sc_apply]; unfold FitData.Spt; rw [hT, hL, hζ]
    field_simp; ring
  have hc : X.Cc (1, 1, 0) = ContinuousMap.const Sph 1 := by
    ext x
    rw [FitData.Cc_apply]
    unfold FitData.cpt FitData.cK
    rw [ContinuousMap.zero_apply, haC, hdC, intercept_zero]
    rfl
  have hu : ∀ ω, X.u (skyPt ω) = 1 + cos ω.1 / 2 := perturbed_u
  have hw : avg (x3 * ((2 : ℝ) • X.Sc (1, 1, 0))) = -(1 / (6 * Lker 1 0)) := by
    have e2 : ∫ θ in (0:ℝ)..π, sin θ * (-(1 / (2 * Lker 1 0)) * cos θ ^ 2) =
        -(1 / (2 * Lker 1 0)) * (2 / 3) := by
      have e : (fun θ => sin θ * (-(1 / (2 * Lker 1 0)) * cos θ ^ 2)) =
          fun θ => -(1 / (2 * Lker 1 0)) * (sin θ * cos θ ^ 2) := funext fun θ => by ring
      rw [e, intervalIntegral.integral_const_mul, integral_sin_mul_cos_sq]
    calc avg (x3 * ((2 : ℝ) • X.Sc (1, 1, 0)))
        = ∫ ω, (fun θ => -(1 / (2 * Lker 1 0)) * cos θ ^ 2) ω.1 ∂skyProb := by
          unfold avg; congr 1; funext ω
          simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul, hS, hu,
            x3_skyPt]
          field_simp; ring
      _ = 1 / 2 * ∫ θ in (0:ℝ)..π, sin θ * (-(1 / (2 * Lker 1 0)) * cos θ ^ 2) :=
          integral_skyProb_θ (g := fun θ => -(1 / (2 * Lker 1 0)) * cos θ ^ 2) (by fun_prop)
      _ = -(1 / (6 * Lker 1 0)) := by rw [e2]; field_simp; ring
  simp only [FitData.Hom, hc, avg_const, hub, Gpert, rankOne_apply, hw]
  ext <;> simp

/-- **Non-vacuity of `thm_fit` with a nonzero compact `G`**: for the datum `u = 1 + x₃/2` the fitted
point exists, and its field is nonzero (a fixed point with `b = 0` would be `(ū, 0)`, which
`𝓕_1` moves). -/
theorem perturbedWitness_thm_fit :
    ∃ a : ℝ, ∃ b : Fld, (a, b) ∈ perturbedDatum.toFitData.O ∧
      perturbedDatum.toFitData.Hom (Gpert perturbedDatum.toFitData x3) 1 (a, b) = (a, b) ∧
      b ≠ 0 := by
  have hub : perturbedDatum.toFitData.ub = 1 := perturbed_ub
  have hA2 : 2 * perturbedDatum.toFitData.ub ≤ perturbedDatum.toFitData.A := by
    rw [hub]; show (2 : ℝ) * 1 ≤ 2; norm_num
  obtain ⟨a, b, hp, hfix⟩ := thm_fit perturbedDatum.toFitData (G := Gpert perturbedDatum.toFitData x3)
    (isCompactOperator_rankOne _ _) (perturbedApriori _ x3 hA2)
  refine ⟨a, b, hp, hfix, fun hb => ?_⟩
  subst hb
  have ha : a = 1 := by
    rw [← hub]; exact fst_eq_of_fixed_zero _ (subset_closure hp) hfix
  subst ha
  have hfix' : perturbedDatum.toFitData.Hom (Gpert perturbedDatum.toFitData x3) 1 (1, 0) =
      (1, 0) := hfix
  rw [perturbed_Hom_one_seed] at hfix'
  have h2 := congrArg Prod.snd hfix'
  simp only at h2
  have hL0 : 0 < Lker 1 0 := (⟨one_pos, le_rfl, dc_pos one_pos⟩ : Subcrit 1 0).Lker_pos
  exact smul_ne_zero (neg_ne_zero.2 (one_div_ne_zero (by positivity))) (Vof_ne_zero _ _) h2

end Perturbed

end

end NullPenrose.Theorem12Fit
