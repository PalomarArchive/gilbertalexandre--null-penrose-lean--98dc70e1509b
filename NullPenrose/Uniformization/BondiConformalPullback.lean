module

public import NullPenrose.Uniformization.BondiConformalInverse

/-!
# Smoothing a prescribed uniformizing parametrization

A prescribed continuously differentiable sky is compared with a
classical uniformization of the metric. Their transition map is
conformal between round spheres. Inverting that transition gives a
smooth inverse in the prescribed coordinates.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace NullPenrose.Uniformization.Global

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace ComplexConjugate
open Complex
open CK.Chart (point point_unit)

namespace ConformalSky

structure Pullback (q : V3 → End3) (F : V3 → V3) (ρ : Sph → ℝ) : Prop where
  diffeo : Sky.PositiveDiffeo F
  positive : ∀ x, 0 < ρ x
  metric : ∀ x : Sph, ∀ u v : V3, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
    q (pt x) u ⬝ᵥ v = ρ x ^ 2 * (fderiv ℝ F (pt x) u ⬝ᵥ fderiv ℝ F (pt x) v)

namespace Pullback

variable {q : V3 → End3} {F φ : V3 → V3} {ρ : Sph → ℝ}
  (P : Pullback q F ρ)

include P

lemma bijective : BijOn F S2 S2 := by
  obtain ⟨e,_,_,he,_⟩ := P.diffeo.inverse
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,rfl⟩ := Sky.point_of_unit hp
    rw [← he]
    exact pt_dot_self _
  · intro p hp y hy h
    obtain ⟨x,rfl⟩ := Sky.point_of_unit hp
    obtain ⟨z,rfl⟩ := Sky.point_of_unit hy
    rw [← he,← he] at h
    exact congrArg pt (e.injective (sph_ext h))
  intro y hy
  obtain ⟨z,rfl⟩ := Sky.point_of_unit hy
  exact ⟨pt (e.symm z),pt_dot_self _,by rw [← he,Homeomorph.apply_symm_apply]⟩

lemma immersion (x : Sph) {u : V3} (hu : pt x ⬝ᵥ u = 0) (hn : u ≠ 0) :
    fderiv ℝ F (pt x) u ≠ 0 := by
  have hd : ∀ y : Sph, ContDiffAt ℝ (1:ℕ∞) F (pt y) := P.diffeo.smooth
  obtain ⟨L,hL⟩ := Sky.Spherical.cone_invertible hd (by simp) P.diffeo.positive x
  have he := Sky.Spherical.cone_deriv hd (by simp) x u
  rw [hL.fderiv,project_eq hu,hu,zero_smul,add_zero] at he
  rw [← he]
  exact fun h => hn (L.injective (h.trans (map_zero L).symm))

lemma riemannian : Riemannian q := by
  constructor
  · intro p hp u v hu hv
    obtain ⟨x,rfl⟩ := Sky.point_of_unit hp
    have ht := (dotProduct_comm _ _).trans hu
    have hs := (dotProduct_comm _ _).trans hv
    rw [P.metric x u v ht hs,P.metric x v u hs ht,dotProduct_comm]
  intro p hp u hu hn
  obtain ⟨x,rfl⟩ := Sky.point_of_unit hp
  have ht := (dotProduct_comm _ _).trans hu
  rw [P.metric x u u ht ht]
  exact mul_pos (sq_pos_of_pos (P.positive x)) (lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr (P.immersion x ht hn))))

lemma transition (hφ : ContDiff ℝ 1 φ) (h : MapsTo φ S2 S2)
    (hi : ∀ x, x ⬝ᵥ x = 1 → IsothermalAt q φ x) : Similarity (F ∘ φ) := by
  refine ⟨fun x hx => P.bijective.mapsTo (h hx),fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨y,hy⟩ := Sky.point_of_unit (h hx)
    have hf := P.diffeo.smooth y
    rw [hy] at hf
    exact hf.comp x hφ.contDiffAt
  obtain ⟨c,hc,hg⟩ := hi x hx
  obtain ⟨y,hy⟩ := Sky.point_of_unit (h hx)
  have hp := P.positive y
  have hf := P.diffeo.smooth y
  rw [hy] at hf
  refine ⟨c / ρ y ^ 2, by positivity, fun u v hu hv => ?_⟩
  have hm := P.metric y (fderiv ℝ φ x u) (fderiv ℝ φ x v)
    (by rw [hy,dotProduct_comm]; exact tangent_change hφ h hx hu)
    (by rw [hy,dotProduct_comm]; exact tangent_change hφ h hx hv)
  rw [hy,hg u v hu hv] at hm
  rw [ContinuousLinearMap.id_apply,fderiv_comp _ (hf.differentiableAt one_ne_zero)
    (hφ.differentiable one_ne_zero _),ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
  exact hm.symm

theorem inverse {k : ℕ} (hk : 1 ≤ k) (hq : ContDiff ℝ (k+5 : ℕ) q) :
    ∃ G : V3 → V3, ContDiff ℝ (k+2 : ℕ) G ∧ BijOn G S2 S2 ∧
      LeftInvOn G F S2 ∧ RightInvOn G F S2 := by
  obtain ⟨T,ht,hb,hi⟩ := uniformization hk hq P.riemannian
  have hs := P.transition (ht.of_le (by exact_mod_cast (show 1 ≤ k+2 by omega))) hb.mapsTo hi
  have h := P.bijective.comp hb
  let I := Sky.Spherical.inverseExtension (F ∘ T)
  have hl : LeftInvOn I (F ∘ T) S2 := hs.inverse_left h
  have hr : ∀ x ∈ S2, (F ∘ T) (I x) = x := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := h.surjOn hx
    rw [hl hu]
  refine ⟨T ∘ I,ht.comp (hs.inverse_smooth h (by omega)),
    hb.comp (hs.inverse_bijective h),?_,fun x hx => hr x hx⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := hb.surjOn hx
  exact congrArg T (hl hu)

end Pullback
end ConformalSky

end NullPenrose.Uniformization.Global
end
