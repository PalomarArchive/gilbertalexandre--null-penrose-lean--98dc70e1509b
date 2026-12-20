module

public import NullPenrose.Lemma10Uniformity

/-!
# Confinement from a pointwise upper bound at maxima

The trace correction may vary over the maximum set. The proof needs only an
upper bound at the point chosen in the Bochner argument.
-/

@[expose] public section

namespace NullPenrose.Lemma10Uniformity

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.DelayAndDegree NullPenrose.BochnerFit
  NullPenrose.SphereCalculus

variable {b : V3 → V3} (hb : ContDiff ℝ 2 b) (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
include hb htan

theorem confinement_of_maximal_trace {Sd Sc : V3 × V3 → ℝ} {CE : ℝ}
    (hSd : ∀ p, DifferentiableAt ℝ Sd p) (hSc : ∀ p, DifferentiableAt ℝ Sc p)
    (hfixd : ∀ x ∈ S2, divA b x = Sd (x, b x)) (hfixc : ∀ x ∈ S2, curlA b x = Sc (x, b x))
    (hCE : ∀ x ∈ S2, ∀ e₁ e₂ : V3, Frame e₁ e₂ x → ∀ d : ℝ, 0 ≤ d →
      |fderiv ℝ Sd (x, d • e₁) (e₁, -d • x)| + |fderiv ℝ Sc (x, d • e₁) (e₂, 0)| +
        |fderiv ℝ Sd (x, d • e₁) (0, d • e₂)| + |fderiv ℝ Sc (x, d • e₁) (0, d • e₂)| ≤ CE)
    (hCE0 : 0 ≤ CE) {a ubar : ℝ} {ζ : ℂ} {Tplus : ℝ × ℝ → ℂ}
    (ha : 0 < a) (hsub : ∀ x ∈ S2, Real.sqrt (b x ⬝ᵥ b x) < dc a) (hu : 0 < ubar)
    (meas_c : Measurable fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2)))
    (int_c : Integrable (fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_invL : Integrable (fun ω : ℝ × ℝ => 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_T : Integrable
      (fun ω : ℝ × ℝ => (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)) skyProb)
    (fit : ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb = ubar)
    (homotopy : ((∫ ω : ℝ × ℝ, 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb : ℝ) : ℂ) * ζ =
      ∫ ω : ℝ × ℝ, (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ) ∂skyProb)
    (crit2 : ∀ ω : ℝ × ℝ,
      ‖(Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)‖ ≤
        1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) +
          (6000 * a * Nc a (Real.sqrt (sqS b ω.1 ω.2)) + 700 * CE))
    (htrace : ∀ n₀ ∈ S2, (∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) →
      divA b n₀ ≤ 2 * (1 + ζ.re) / Lker a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) -
        momentK a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) + CE) :
    ubar ≤ a ∧ a ≤ Astar ubar CE ∧ ‖ζ‖ ≤ Zstar ubar CE ∧
      (∀ ω : ℝ × ℝ, Real.sqrt (sqS b ω.1 ω.2) ≤ 3 * CE) ∧
      ∀ ω : ℝ × ℝ, deltaStar ubar CE ≤ Δc a (Real.sqrt (sqS b ω.1 ω.2)) := by
  obtain ⟨n₀, hn₀, hmax, e₁, e₂, -, -, hB⟩ :=
    SharpnessAndBochner.exists_bochnerMax_of_fixed_point hb htan hSd hSc hfixd hfixc hCE
  have hdle : ∀ ω : ℝ × ℝ, Real.sqrt (sqS b ω.1 ω.2) ≤ Real.sqrt (b n₀ ⬝ᵥ b n₀) := fun ω =>
    Real.sqrt_le_sqrt (hmax _ (nVec_dot_self _ _))
  let mkm := 2 * (1 + ζ.re) / Lker a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) -
    momentK a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) + CE - divA b n₀
  let X : RawFitData (ℝ × ℝ) skyProb := {
      a := a, ubar := ubar, ME := CE, C₁ := 700, C₂ := 6000, CE := CE,
      d := fun ω => Real.sqrt (sqS b ω.1 ω.2), ζ := ζ, Tplus := Tplus,
      dmax := Real.sqrt (b n₀ ⬝ᵥ b n₀), F := divA b n₀, C := curlA b n₀, nF := _, mC := _,
      Fθ := _, Cθ := _, mkm := mkm, err := CE,
      sub := fun ω => ⟨ha, Real.sqrt_nonneg _, lt_of_le_of_lt (hdle ω) (hsub n₀ hn₀)⟩,
      hu := hu, hC₁ := by norm_num, hC₂ := by norm_num, hCE := hCE0, meas_c := meas_c, int_c := int_c,
      int_invL := int_invL, int_T := int_T, fit := fit, homotopy := homotopy, crit2 := crit2,
      hmax := hdle, sub_max := ⟨ha, Real.sqrt_nonneg _, hsub n₀ hn₀⟩, bochner := hB,
      trace := by dsimp only [mkm]; ring
      hmk := sub_nonneg.mpr (htrace n₀ hn₀ hmax), herr := (abs_of_nonneg hCE0).le }
  exact X.confinement

end

end NullPenrose.Lemma10Uniformity
