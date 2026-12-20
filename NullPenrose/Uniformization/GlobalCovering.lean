module

public import NullPenrose.Uniformization.GlobalInfinity
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Global invertibility on the complex plane

A proper local diffeomorphism is a covering with finite fibers.
Lifting the identity of the simply connected plane produces an inverse
on both sides. This also proves global regularity of the inverse.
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



namespace Coordinate

variable {m k : ℕ} {D : Plane m} (P : Coordinate D k) (hk : 1 ≤ k)

include hk

lemma localHomeomorph : IsLocalHomeomorph P.f := by
  intro z
  obtain ⟨e,he⟩ := P.invertible z
  have hn : (k:WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hf := P.smooth.contDiffAt (x := z)
  have hd : HasFDerivAt P.f (e : ℂ →L[ℝ] ℂ) z := by
    rw [he]
    exact (P.smooth.differentiable hn z).hasFDerivAt
  exact ⟨hf.toOpenPartialHomeomorph _ hd hn,
    hf.mem_toOpenPartialHomeomorph_source hd hn,rfl⟩

theorem covering : IsCoveringMap P.f := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  apply P.proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro x _
    have hc := P.proper.isCompact_preimage (isCompact_singleton (x := x))
    have hd : IsDiscrete (P.f ⁻¹' {x}) := by
      refine .of_openPartialHomeomorph P.f subset_rfl ?_
      intro z _
      obtain ⟨φ,hz,he⟩ := P.localHomeomorph hk z
      exact ⟨φ,hz,he.symm⟩
    exact hc.finite hd
  exact fun z _ => P.localHomeomorph hk z

theorem bijective : Bijective P.f := by
  let f : C(ℂ,ℂ) := ⟨P.f,P.smooth.continuous⟩
  have hc := P.covering hk
  obtain ⟨g,⟨h₀,h₁⟩,_⟩ := hc.existsUnique_continuousMap_lifts
    (ContinuousMap.id ℂ) (P.f 0) 0 rfl
  have hr : RightInverse g P.f := fun z => congrFun h₁ z
  have h₂ := hc.existsUnique_continuousMap_lifts f 0 0 rfl
  have he : g.comp f = ContinuousMap.id ℂ := h₂.unique
    ⟨h₀,funext fun z => hr (P.f z)⟩ ⟨rfl,rfl⟩
  have hl : LeftInverse g P.f := fun z => DFunLike.congr_fun he z
  exact ⟨hl.injective,hr.surjective⟩


def homeomorph (hk : 1 ≤ k) : ℂ ≃ₜ ℂ :=
  (Equiv.ofBijective P.f (P.bijective hk)).toHomeomorphOfContinuousOpen
    P.smooth.continuous (P.localHomeomorph hk).isOpenMap

theorem inverse_smooth : ContDiff ℝ k (P.homeomorph hk).symm := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let g := P.homeomorph hk
  obtain ⟨e,he⟩ := P.invertible (g.symm z)
  have hd : HasFDerivAt P.f (e : ℂ →L[ℝ] ℂ) (g.symm z) := by
    rw [he]
    exact (P.derivative _).differentiableAt.hasFDerivAt
  exact g.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ _) hd P.smooth.contDiffAt

theorem inverse_deriv (z u : ℂ) :
    fderiv ℝ P.f ((P.homeomorph hk).symm z)
      (fderiv ℝ (P.homeomorph hk).symm z u) = u := by
  let g := P.homeomorph hk
  have hn : (k:WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have he : P.f ∘ g.symm = id := funext g.apply_symm_apply
  have hd := congrArg (fun F : ℂ → ℂ => fderiv ℝ F z u) he
  have hi : DifferentiableAt ℝ g.symm z := (P.inverse_smooth hk).differentiable hn z
  rw [fderiv_comp _ (P.derivative _).differentiableAt hi,
    ContinuousLinearMap.comp_apply,fderiv_id,ContinuousLinearMap.id_apply] at hd
  exact hd


open Bornology

lemma inverse_far : Tendsto (P.homeomorph hk).symm (cobounded ℂ) (cobounded ℂ) := by
  rw [Metric.cobounded_eq_cocompact]
  exact (isProperMap_iff_tendsto_cocompact.mp (P.homeomorph hk).symm.isProperMap).2

lemma inverse_asymptotic : Tendsto (fun z => (P.homeomorph hk).symm z / z)
    (cobounded ℂ) (𝓝 P.a⁻¹) := by
  refine ((P.asymptotic.comp (P.inverse_far hk)).inv₀ P.regular).congr' ?_
  exact .of_forall fun z => by
    have he : P.f ((P.homeomorph hk).symm z) = z := (P.homeomorph hk).apply_symm_apply z
    simp only [comp_apply,he,inv_div]

lemma inverse_holomorphic :
    ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ (P.homeomorph hk).symm z := by
  filter_upwards [(P.inverse_far hk).eventually P.exterior] with z hz
  have hn : (k:WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hd := (P.inverse_smooth hk).differentiable hn z
  apply (hd.hasFDerivAt.complexOfReal_hasFDerivAt ?_).differentiableAt
  have he (u : ℂ) := P.inverse_deriv hk z u
  simp only [hz] at he
  apply mul_left_cancel₀ (P.nonzero ((P.homeomorph hk).symm z))
  rw [he]
  linear_combination -Complex.I * he 1

end Coordinate


end

end NullPenrose.Uniformization.Global
