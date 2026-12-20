module

public import NullPenrose.Potential.SphericalPotential
public import NullPenrose.ShearedComplete.Rigidity

/-!
# Theorem 12 and round-generator Penrose with the concrete Green operator

`Theorem12Fit.thm_abstract_complete` derives `2𝓔_* ≥ a∘` for round-generator data from three
inputs: a compact solution operator `G`, the a priori bounds `FitApriori`, and
`EllipticRegularity`, which asks that every fixed point of `𝓕_1` be the trace of an ambient `C²`
tangent field `B` **solving** `div_S B = 2𝒮`, `curl_S B = 0`. With the concrete Green operator
`G = greenOp` (compact, `SphereGreenOperator.greenOp_isCompact`) this module removes the
partial-differential-equation part of that hypothesis, using the full inversion of
`SphericalPotential`.

* `fixedPoint_div_curl`: at every fixed point `b = G(2𝒮_t(a, b))` of every `𝓕_t`, **any** ambient
  `C¹` tangent field with trace `b` solves `div_S = 2𝒮_t` and `curl_S = 0` everywhere (the source
  has mean zero, `avg_Sc`). No regularity of the source is assumed.
* `fixedPoint_regular`: if the source `2𝒮_t(a, b)` at a fixed point is the trace of an ambient
  `Cᵏ` function (`1 ≤ k ≤ ∞`), the fixed point is the trace of the ambient `Cᵏ` tangent field
  `greenExt`, with the two equations.
* `ellipticRegularity_greenOp_of_regular`, `ellipticRegularity_greenOp_of_sources`:
  `EllipticRegularity X greenOp` follows from `C²` regularity of the fixed points of `𝓕_1`
  (`RegularFixedPoints`), or of their sources (`RegularSources`).
* `thm_fit_greenOp`, `round_penrose_greenOp`, `round_penrose_greenOp_rigidity`: Theorem 12 with
  `G = greenOp`, and `2𝓔_* ≥ a∘` for round-generator data with complete Schwarzschild rigidity in
  the equality case, from `FitApriori` and `RegularFixedPoints`.

**Remaining hypotheses (honest scope).** `FitApriori` for the unscaled `greenOp` and
`RegularFixedPoints` are still hypotheses. Both need the Schauder gain of one derivative
(`C⁰ → C^{0,α} → C^{1,α} → C^{2,α}`) for *continuous* fixed points: the rotation trick of
`SphericalPotential` shows that `G` preserves `Cᵏ` but does not gain regularity, and it does not
bootstrap a merely continuous fixed point. Once a fixed point is `C²`,
`Lemma10Uniformity.fixed_point_apriori_from_raw_crit2` applies to it.
-/

@[expose] public section

namespace NullPenrose.Potential

noncomputable section

open Real MeasureTheory Set Filter Topology Function Matrix
open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator
open NullPenrose.Theorem12Fit

/-! ## 1. The equations at a fixed point -/

section FixedPoint

variable (X : FitData) {t a : ℝ} {b : Fld}

lemma fixedPoint_eq_greenOp (hfix : X.Hom greenOp t (a, b) = (a, b)) :
    b = greenOp ((2 : ℝ) • X.Sc (t, a, b)) :=
  (congrArg Prod.snd hfix).symm

lemma avg_two_Sc : avg ((2 : ℝ) • X.Sc (t, a, b)) = 0 := by
  rw [avg_smul, X.avg_Sc, mul_zero]

/-- **The divergence and curl equations are automatic at a fixed point.** If the fixed point
`b = G(2𝒮_t(a, b))` of `𝓕_t` is the trace of an ambient `C¹` tangent field `B`, then
`div_S B = 2𝒮_t(a, b)` and `curl_S B = 0` at every point of the sky. -/
theorem fixedPoint_div_curl (hfix : X.Hom greenOp t (a, b) = (a, b)) {B : V3 → V3}
    (hB : ContDiff ℝ 1 B) (htan : ∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0)
    (htr : ∀ x : Sph, WithLp.toLp 2 (B (pt x)) = b x) :
    (∀ θ φ : ℝ, divS B θ φ = 2 * X.Sc (t, a, b) (skyPt (θ, φ))) ∧
      ∀ θ φ : ℝ, curlS B θ φ = 0 := by
  have hb := fixedPoint_eq_greenOp X hfix
  have htr' : ∀ x : Sph, WithLp.toLp 2 (B (pt x)) = greenOp ((2 : ℝ) • X.Sc (t, a, b)) x :=
    fun x => (htr x).trans (congrArg (fun g : Fld => g x) hb)
  refine ⟨fun θ φ => ?_, fun θ φ => curlS_eq_of_trace_greenOp hB htan htr' θ φ⟩
  rw [divS_eq_of_trace_greenOp hB htan htr' θ φ, avg_two_Sc, sub_zero,
    ContinuousMap.smul_apply, smul_eq_mul]

/-- **Regularity transfer at a fixed point.** If the source `2𝒮_t(a, b)` is the trace of an
ambient `Cᵏ` function `F` (`1 ≤ k ≤ ∞`), then the fixed point `b` is the trace of the ambient `Cᵏ`
tangent field `greenExt F`, which solves `div_S = 2𝒮_t(a, b)` and `curl_S = 0`. -/
theorem fixedPoint_regular (hfix : X.Hom greenOp t (a, b) = (a, b)) {F : V3 → ℝ} {k : ℕ∞}
    (hF : ContDiff ℝ k F) (hk : 1 ≤ k) (hS : ∀ x : Sph, 2 * X.Sc (t, a, b) x = F (pt x)) :
    ContDiff ℝ k (greenExt (trace F hF.continuous)) ∧
      (∀ x : V3, x ⬝ᵥ x = 1 → greenExt (trace F hF.continuous) x ⬝ᵥ x = 0) ∧
      (∀ x : Sph, WithLp.toLp 2 (greenExt (trace F hF.continuous) (pt x)) = b x) ∧
      (∀ θ φ : ℝ, divS (greenExt (trace F hF.continuous)) θ φ =
        2 * X.Sc (t, a, b) (skyPt (θ, φ))) ∧
      ∀ θ φ : ℝ, curlS (greenExt (trace F hF.continuous)) θ φ = 0 := by
  have htF : trace F hF.continuous = (2 : ℝ) • X.Sc (t, a, b) := by
    ext x
    rw [trace_apply, ContinuousMap.smul_apply, smul_eq_mul, hS]
  obtain ⟨hB, htan, htr, -, -⟩ := greenOp_inverts F hF hk
  have hb := fixedPoint_eq_greenOp X hfix
  have htr' : ∀ x : Sph, WithLp.toLp 2 (greenExt (trace F hF.continuous) (pt x)) = b x :=
    fun x => by rw [htr x, htF, ← hb]
  obtain ⟨hd, hc⟩ := fixedPoint_div_curl X hfix (hB.of_le (by exact_mod_cast hk)) htan htr'
  exact ⟨hB, htan, htr', hd, hc⟩

end FixedPoint

/-! ## 2. `EllipticRegularity` reduces to the regularity of the fixed point -/

/-- **Regularity of the fixed points of `𝓕_1`** for `G = greenOp`: every fixed point in `𝒪_*` is
the trace of an ambient `C²` tangent field. (No equation is required.) -/
def RegularFixedPoints (X : FitData) : Prop :=
  ∀ a : ℝ, ∀ b : Fld, (a, b) ∈ X.O → X.Hom greenOp 1 (a, b) = (a, b) →
    ∃ B : V3 → V3, ContDiff ℝ 2 B ∧ (∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0) ∧
      ∀ x : Sph, WithLp.toLp 2 (B (pt x)) = b x

/-- **Regularity of the sources at the fixed points of `𝓕_1`**: every fixed-point source
`2𝒮_1(a, b)` is the trace of an ambient `C²` function. -/
def RegularSources (X : FitData) : Prop :=
  ∀ a : ℝ, ∀ b : Fld, (a, b) ∈ X.O → X.Hom greenOp 1 (a, b) = (a, b) →
    ∃ F : V3 → ℝ, ContDiff ℝ 2 F ∧ ∀ x : Sph, 2 * X.Sc (1, a, b) x = F (pt x)

/-- Regular sources give regular fixed points (the rotation trick). -/
theorem regularFixedPoints_of_sources {X : FitData} (h : RegularSources X) :
    RegularFixedPoints X := fun a b hp hfix => by
  obtain ⟨F, hF, hS⟩ := h a b hp hfix
  obtain ⟨hB, htan, htr, -, -⟩ := fixedPoint_regular X hfix (k := 2) hF (by norm_num) hS
  exact ⟨greenExt (trace F hF.continuous), hB, htan, htr⟩

/-- **`EllipticRegularity` for the concrete Green operator from the regularity of the fixed
points**: the divergence and curl equations are proved, not assumed. -/
theorem ellipticRegularity_greenOp_of_regular {X : FitData} (h : RegularFixedPoints X) :
    EllipticRegularity X greenOp := fun a b hp hfix => by
  obtain ⟨B, hB, htan, htr⟩ := h a b hp hfix
  obtain ⟨hd, hc⟩ := fixedPoint_div_curl X hfix (hB.of_le (by norm_num)) htan htr
  exact ⟨B, hB, htan, fun ω => htr (skyPt ω), fun ω => hd ω.1 ω.2, fun ω => hc ω.1 ω.2⟩

/-- **`EllipticRegularity` for the concrete Green operator from the regularity of the sources.** -/
theorem ellipticRegularity_greenOp_of_sources {X : FitData} (h : RegularSources X) :
    EllipticRegularity X greenOp :=
  ellipticRegularity_greenOp_of_regular (regularFixedPoints_of_sources h)

/-! ## 3. Theorem 12 and `2𝓔_* ≥ a∘` with the concrete Green operator -/

/-- **Theorem 12 (`thm:fit`) with the concrete compact Green operator**: under the a priori
bounds, `𝓕_1` has a fixed point in `𝒪_*`. -/
theorem thm_fit_greenOp (X : FitData) (P : FitApriori X greenOp) :
    ∃ a : ℝ, ∃ b : Fld, (a, b) ∈ X.O ∧ X.Hom greenOp 1 (a, b) = (a, b) :=
  thm_fit X greenOp_isCompact P

/-- **Theorem 12, solved form.** Under the a priori bounds and the regularity of the fixed points,
there is a fitted triple `(a, B, ζ)`: `B` is an ambient `C²` tangent field with
`div_S B = 2𝒮_1`, `curl_S B = 0`, and its trace is a fixed point of `𝓕_1`. -/
theorem thm_fit_greenOp_solved (X : FitData) (P : FitApriori X greenOp)
    (hreg : RegularFixedPoints X) :
    ∃ a : ℝ, ∃ b : Fld, ∃ B : V3 → V3, (a, b) ∈ X.O ∧ X.Hom greenOp 1 (a, b) = (a, b) ∧
      ContDiff ℝ 2 B ∧ (∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0) ∧
      (∀ x : Sph, WithLp.toLp 2 (B (pt x)) = b x) ∧
      (∀ θ φ : ℝ, divS B θ φ = 2 * X.Sc (1, a, b) (skyPt (θ, φ))) ∧
      ∀ θ φ : ℝ, curlS B θ φ = 0 := by
  obtain ⟨a, b, hp, hfix⟩ := thm_fit_greenOp X P
  obtain ⟨B, hB, htan, htr⟩ := hreg a b hp hfix
  obtain ⟨hd, hc⟩ := fixedPoint_div_curl X hfix (hB.of_le (by norm_num)) htan htr
  exact ⟨a, b, B, hp, hfix, hB, htan, htr, hd, hc⟩

/-- **`2𝓔_* ≥ a∘` for round-generator data with the concrete Green operator**, with no fitted
triple and no elliptic equation assumed. -/
theorem round_penrose_greenOp (Dt : RoundDatum) (P : FitApriori Dt.toFitData greenOp)
    (hreg : RegularFixedPoints Dt.toFitData) : Dt.aCirc ≤ Dt.flatE2 :=
  thm_abstract_complete Dt greenOp_isCompact P (ellipticRegularity_greenOp_of_regular hreg)

/-- **Schwarzschild rigidity of the equality case.** Under the hypotheses of
`round_penrose_greenOp`, `2𝓔_* = a∘` forces the Schwarzschild data: the terminal radius is
constant, `u ≡ a∘`, and `p₀ = 0`, `C = 0` on the coordinate rectangle. -/
theorem round_penrose_greenOp_rigidity (Dt : RoundDatum) (P : FitApriori Dt.toFitData greenOp)
    (hreg : RegularFixedPoints Dt.toFitData) (heq : Dt.flatE2 = Dt.aCirc) :
    (∀ ω : ℝ × ℝ, Dt.uA (nVec ω.1 ω.2) = Dt.aCirc) ∧ (∀ ω ∈ skyDomain, Dt.p0 ω = 0) ∧
      ∀ ω ∈ skyDomain, Dt.Cv ω = 0 := by
  obtain ⟨C, hu, hCv, hp0⟩ := exists_fittedCone Dt greenOp_isCompact P
    (ellipticRegularity_greenOp_of_regular hreg)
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
  obtain ⟨-, -, -, hu', hp0', hCv', -, -⟩ := C.rigidity_schwarzschild (by rw [eA, eE, heq])
  refine ⟨fun ω => ?_, fun ω hω => ?_, fun ω hω => ?_⟩
  · rw [← eA, ← hu']; rw [hu]
  · rw [← hp0]; exact hp0' ω hω
  · rw [← hCv]; exact hCv' ω hω

end

end NullPenrose.Potential
