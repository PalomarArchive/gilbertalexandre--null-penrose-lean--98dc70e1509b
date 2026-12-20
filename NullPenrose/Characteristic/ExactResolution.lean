module

public import NullPenrose.Characteristic.CapProfiles
public import NullPenrose.Characteristic.SkyDesignConvolution

/-!
# Exact finite angular resolution at fixed mean readings

An equal-weight design is chosen before the cap radius. At every sufficiently
small scale a single calibration of the background cut enforces all charge
and energy readings through the prescribed degree simultaneously.
-/

@[expose] public section
set_option autoImplicit false

namespace NullPenrose.Characteristic.ChargedResolution
noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.Characteristic.ZonalCaps NullPenrose.Characteristic.CapFamily

variable {P : ℝ → ℝ} {c x : V3} {t : Finset V3} {ν Q R₀ δ s : ℝ}

lemma separated_eventually (hu : ∀ c ∈ t, c ⬝ᵥ c = 1) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), CapFamily.Sep t (2 * δ) := by
  obtain ⟨D, hD, hsep⟩ := exists_sep t
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min (D / 16) (1 / 2) by positivity)] with δ h
  obtain ⟨h₀, h₁⟩ := h
  obtain ⟨hd, hh⟩ := lt_min_iff.mp h₁
  refine ⟨hu, by positivity, by linarith, fun c hc d hd' hne => ?_⟩
  linarith [hsep c hc d hd' hne]

/-- Proposition 18. The two equalities hold for all the tests at once, with a
single positive threshold for the scale, and the areas approach the radial bound. -/
theorem prop_chresolution_exact {ν Q a₀ R₀ : ℝ} (hν : 0 ≤ ν) (hQ : 0 < Q)
    (hQa : Q < a₀) (haR : a₀ < R₀) (N : ℕ) :
    ∃ aplus ∈ Ioo a₀ R₀,
      aplus + ν * aplus ^ 3 = a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R₀) ∧
      ∃ u G : ℝ → V3 → ℝ,
        (∀ᶠ δ in 𝓝[>] (0:ℝ),
          ContDiff ℝ (⊤ : ℕ∞) (u δ) ∧ ContDiff ℝ (⊤ : ℕ∞) (G δ) ∧
          Continuous (fun ω : ℝ × ℝ => chDensity ν R₀ (u δ) (G δ) ω.1 ω.2) ∧
          (∀ x : V3, x ⬝ᵥ x = 1 → 0 < u δ x ∧ u δ x < R₀ ∧ 0 ≤ G δ x ∧
            (G δ x ≠ 0 → u δ x = R₀ * (1 - δ ^ 8))) ∧
          smean (G δ) = Q ∧
          (∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 ∂skyProb) = aplus + ν * aplus ^ 3 ∧
          ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N →
            smean (fun x => G δ x * MvPolynomial.eval x p) =
              Q * smean (fun x => MvPolynomial.eval x p) ∧
            (∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 *
              MvPolynomial.eval (nVec ω.1 ω.2) p ∂skyProb) =
              (aplus + ν * aplus ^ 3) * smean (fun x => MvPolynomial.eval x p)) ∧
        Tendsto (fun δ => Real.sqrt (smean fun x => u δ x ^ 2)) (𝓝[>] 0) (𝓝 aplus) := by
  obtain ⟨t, ht, hu, hdesign⟩ := SkyDesign.exists_design N
  have ht' : (t.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ht).ne'
  have hw : ∑ c ∈ t, uniformWeight t c = 1 := by
    simp [uniformWeight, ht']
  obtain ⟨ap, hap, he, u, G, hrep, hev, -, -, haC⟩ :=
    calibrate_quadrature hν hQ hQa haR (fun _ : Fin 0 => fun _ => 0)
      (fun k => Fin.elim0 k) hu (fun c _ => by unfold uniformWeight; positivity) hw
      (fun k => Fin.elim0 k)
  refine ⟨ap, hap, he, u, G, ?_, haC⟩
  filter_upwards [hrep, hev, separated_eventually hu] with δ hrep' hev' hsep
  obtain ⟨s, hgood, hs, hsS, hur, hgr⟩ := hrep'
  obtain ⟨hcu, hcg, hce, hpt, hg, hm⟩ := hev'
  refine ⟨hcu, hcg, hce, hpt, hg, hm, fun p hp => ?_⟩
  constructor
  · rw [← hg, hgr]
    have h := SkyDesign.profile_moment hu hdesign p hp
      (continuous_capCharge (t := t) (Q := Q) (δ := δ)) 0
    simp only [zero_add] at h
    exact h
  · rw [← hm, hur, hgr]
    simp_rw [energy_sum hgood hsep ht hs hsS]
    exact SkyDesign.profile_moment hu hdesign p hp
      (continuous_capEnergy (t := t) (ν := ν) (Q := Q) (R₀ := R₀) (s := s)
        hgood.sep.pos hgood.sep.lt_one) (s ^ 2 + ν * s ^ 6)

end
end NullPenrose.Characteristic.ChargedResolution
