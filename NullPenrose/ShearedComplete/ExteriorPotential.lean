module

public import NullPenrose.ShearedComplete.ExteriorImpact

/-!
# Global regular potentials for tilted Reissner–Nordström and Schwarzschild sheets
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace Exterior

variable {θ : Voltage} {Z : Test θ} {S : Complete} {k : ℕ}
  {x : V3} {ψ : V3 → ℝ}

def potentialJet (Z : Test θ) (x : V3) : V3 →L[ℝ] ℝ :=
  (dotCLM (Z.b (nrm x))).comp (fderiv ℝ nrm x)

lemma potential_diff (hψ : Generates Z ψ) (hx : x ⬝ᵥ x ≠ 0) :
    HasFDerivAt (ψ ∘ nrm) (potentialJet Z x) x := by
  refine ((hψ.1.differentiable (by norm_num) _).hasFDerivAt.comp x
    (regular_nrm hx).hasFDerivAt).congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.comp_apply,hψ.2 _ (nrm_dot_self hx) _
    ((dotProduct_comm _ _).trans (nrm_tangent hx v))]
  exact dotProduct_comm _ _

lemma potentialJet_smooth (hx : x ⬝ᵥ x ≠ 0) (hb : ContDiffAt ℝ k (Z.b ∘ nrm) x) :
    ContDiffAt ℝ k (potentialJet Z) x := by
  have hd : ContDiff ℝ k dotCLM := contDiff_clm_apply_iff.mpr fun v =>
    contDiff_dot contDiff_const contDiff_id
  exact (hd.contDiffAt.comp x hb).clm_comp (smooth_d_nrm hx)


lemma Realized.potential_ext (h : Realized S Z) (ha : AmbientIntercept S k)
    (hψ : Generates Z ψ) : ContDiff ℝ (k+2:ℕ) (radialExt ψ) := by
  obtain ⟨F,hF,hf⟩ := ha
  have hs (x : V3) (hx : x ⬝ᵥ x ≠ 0) :
      ContDiffAt ℝ ((k+2 : ℕ) : ℕ∞) (ψ ∘ nrm) x := by
    have hd : ContDiffAt ℝ k F (nrm x) := by simpa using hF _ (nrm_dot_self hx)
    have hi : ContDiffAt ℝ (k+2:ℕ) (ψ ∘ nrm) x := by
      rw [Nat.cast_succ]
      exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨potentialJet Z,
        ⟨{y : V3 | y ⬝ᵥ y ≠ 0},nrm_near hx,fun _ hy => potential_diff hψ hy⟩,
        potentialJet_smooth hx (h.impact_local hx hf hd)⟩
    simpa using hi
  simpa using radialExt_smooth hs

lemma radial_potential (hψ : Generates Z ψ) (x : V3) (hx : x ⬝ᵥ x = 1)
    (v : V3) (hv : x ⬝ᵥ v = 0) :
    fderiv ℝ (radialExt ψ) x v = Z.b x ⬝ᵥ v :=
  (radialExt_derivative hx hv (hψ.1.differentiable (by norm_num) x)).trans (hψ.2 x hx v hv)


theorem Realized.potential_of_intercept (h : Realized S Z) (ha : AmbientIntercept S k) :
    ∃ ψ, ContDiff ℝ (k+2:ℕ) ψ ∧
      ∀ x : V3, x ⬝ᵥ x = 1 → ∀ v : V3, x ⬝ᵥ v = 0 →
        fderiv ℝ ψ x v = Z.b x ⬝ᵥ v := by
  obtain ⟨ψ,hψ⟩ := h.potential
  exact ⟨radialExt ψ,h.potential_ext ha hψ,radial_potential hψ⟩

/-- The potential is smooth across the critical directions as well. -/
theorem Realized.potential_smooth (h : Realized S Z) (ha : AmbientIntercept S ⊤) :
    ∃ ψ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Generates Z ψ := by
  obtain ⟨F,hF,hf⟩ := ha
  obtain ⟨ψ,hψ⟩ := h.potential
  have hAll : ContDiff ℝ (⊤ : ℕ∞) (radialExt ψ) := by
    refine contDiff_infty.mpr fun k => ?_
    have hs : AmbientIntercept S k := ⟨F,fun x hx => (hF x hx).of_le (by simp),hf⟩
    exact (h.potential_ext hs hψ).of_le (by simp)
  exact ⟨radialExt ψ,hAll,hAll.of_le (by norm_num),radial_potential hψ⟩

end Exterior

end RN


end

end NullPenrose.ShearedFit
