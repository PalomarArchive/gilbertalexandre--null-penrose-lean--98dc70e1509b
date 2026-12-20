module

public import NullPenrose.Uniformization.GlobalPatch

/-!
# Uniformizing an arbitrary smooth metric on the two-sphere

The cap construction applies twice. The first application supplies
one local isothermal chart for the original metric, and the second
makes it global. Neither the size of the distortion nor its support
appears in the hypotheses.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



/-- Nonperturbative angular relabeling with three spare derivatives.
The order parameter starts at one, giving a C³ relabeling for C⁶ input. -/
theorem uniformization {k : ℕ} {q : V3 → End3} (hk : 1 ≤ k)
    (hq : ContDiff ℝ (k+5 : ℕ) q) (h : Riemannian q) :
    ∃ φ : V3 → V3, ContDiff ℝ (k+2 : ℕ) φ ∧ BijOn φ S2 S2 ∧
      ∀ x, x ⬝ᵥ x = 1 → IsothermalAt q φ x := by
  obtain ⟨ψ,hψ,hb,hg,hc⟩ := prepare (k := k+2) (by omega) h hq
  have hd : ContDiff ℝ (k+3 : ℕ) (back ψ q) := back_smooth hψ
    (hq.of_le (by exact_mod_cast (show k+3 ≤ k+5 by omega)))
  obtain ⟨F,hF,hb',he⟩ := uniformize_cap hk hg hd hc
  have h₁ : 1 ≤ ((k+2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (show 1 ≤ k+2 by omega)
  have hs : ContDiff ℝ (k+2 : ℕ) ψ :=
    hψ.of_le (by exact_mod_cast (show k+2 ≤ k+2+2 by omega))
  exact ⟨ψ ∘ F,hs.comp hF,hb.comp hb',
    fun x hx => back_comp (hs.of_le h₁) (hF.of_le h₁) x (he x hx)⟩


/-- Classical angular relabeling supplying the regularity needed for
the spacetime curvature and null-frame transport calculations. -/
theorem uniformization_six (q : V3 → End3) (hq : ContDiff ℝ 9 q)
    (hs : ∀ x, x ⬝ᵥ x = 1 → ∀ u v, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 → q x u ⬝ᵥ v = q x v ⬝ᵥ u)
    (hp : ∀ x, x ⬝ᵥ x = 1 → ∀ u, u ⬝ᵥ x = 0 → u ≠ 0 → 0 < q x u ⬝ᵥ u) :
    ∃ φ : V3 → V3, ContDiff ℝ 6 φ ∧ Set.BijOn φ S2 S2 ∧ ∀ x ∈ S2, ∃ r : ℝ, 0 < r ∧
      ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
      q (φ x) (fderiv ℝ φ x u) ⬝ᵥ fderiv ℝ φ x v = r^2 * (u ⬝ᵥ v) := by
  obtain ⟨φ,hφ,hb,he⟩ := uniformization (k := 4) (by decide) hq ⟨hs,hp⟩
  refine ⟨φ,hφ,hb,fun x hx => ?_⟩
  obtain ⟨c,hc,hh⟩ := he x hx
  exact ⟨Real.sqrt c,Real.sqrt_pos.mpr hc,by rw [Real.sq_sqrt hc.le]; exact hh⟩

end

end NullPenrose.Uniformization.Global
