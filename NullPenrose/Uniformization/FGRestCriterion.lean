module

public import NullPenrose.Uniformization.FGObserverWeight

/-!
# Intrinsic radial fields in a non-rest sky

In the original labels the radial angular metric acquires the reciprocal
square of the relative conformal factor. The normal frame uses the
rest-sky speed, so the torsion is its logarithmic derivative.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace BoundaryMaxwell

open EM NullPenrose.ChargedPenrose AffineChart

/-- Radial data in the original affine parameter and angular labels.
The factor b converts the original labels to the rest sky. The function c
is the area-radius speed in the rest sky, evaluated on the old labels. -/
structure WeightedRN (P : Sheet) (a Q : ℝ) (b c : V3 → ℝ) : Prop where
  expanding : ∀ x : Sph, 0 < c (pt x)
  metric : ∀ x : Sph, ∀ t ≥ 0, ∀ u v : V3, u ⬝ᵥ pt x = 0 → v ⬝ᵥ pt x = 0 →
    P.q x t u ⬝ᵥ v = ((a+c (pt x)*t)/b (pt x))^2 * (u ⬝ᵥ v)
  pressure : ∀ x, P.p x = 0
  torsion : ∀ x, ∀ u, u ⬝ᵥ pt x = 0 → P.w x ⬝ᵥ u = fderiv ℝ c (pt x) u / c (pt x)
  energy : ∀ x t, 0 ≤ t → P.e x t = Q^2/(a+c (pt x)*t)^4

variable {P : Sheet} {O V : Observer} {c : V3 → ℝ}
    (hc : ContDiff ℝ 1 c)
    (he : ∀ x : Sph, c (pt x) = weight O V (pt x) * P.speed x)

include he in
lemma attached_speed (x : Sph) :
    (reframe P O V).speed x = c (pt ((skyChange O V).φ x)) :=
  (reframe_speed O V P x).trans (he _).symm


include hc he in
lemma attached_gradient (x : Sph) {u : V3} (hu : u ⬝ᵥ pt x = 0) :
    let R := reframe P O V
    let H := skyChange O V
    ((R.speed x)⁻¹ • tgrad (R.speed ∘ pole) (pt x)) ⬝ᵥ u =
      fderiv ℝ c (pt (H.φ x)) (H.frame (pt x) u) / c (pt (H.φ x)) := by
  let H := skyChange O V
  have hf : (reframe P O V).speed ∘ pole = (c ∘ H.F) ∘ CK.radial := by
    ext y
    rw [Function.comp_apply,attached_speed he,← H.f_eq]
    rfl
  have hs : DifferentiableAt ℝ CK.radial (pt x) :=
    (CK.radial_smooth (v := pt x) (Schauder.sph_ne_zero x)).differentiableAt one_ne_zero
  have hcf : DifferentiableAt ℝ (c ∘ H.F) (CK.radial (pt x)) := by
    rw [radial_pt]
    exact (hc.differentiable one_ne_zero _).comp _ (H.diff x)
  dsimp only
  rw [smul_dotProduct,smul_eq_mul,tgrad_dot_tan hu,hf,fderiv_comp _ hcf hs,
    ContinuousLinearMap.comp_apply,radial_pt,fderiv_radial_pt,project_apply,dotProduct_comm _ u,
    hu,zero_smul,sub_zero,fderiv_comp _ (hc.differentiable one_ne_zero _) (H.diff x),
    ContinuousLinearMap.comp_apply,H.f_eq,attached_speed he,
    Diffeo.frame_tangent _ ((dotProduct_comm _ _).trans hu),div_eq_mul_inv,mul_comm]


include hc he in
theorem weighted_iff {a Q : ℝ} :
    RNGeometry (reframe P O V) a Q ↔ WeightedRN P a Q (weight O V) c := by
  let H := skyChange O V
  let R := reframe P O V
  have ht (x : Sph) (u : V3) :
      R.w x ⬝ᵥ u = P.w (H.φ x) ⬝ᵥ H.frame (pt x) u :=
    Global.transpose_dot _ _ _
  have hq (x : Sph) (s : ℝ) (u v : V3) :
      R.q x s u ⬝ᵥ v = P.q (H.φ x) s (H.frame (pt x) u) ⬝ᵥ H.frame (pt x) v :=
    Global.transpose_dot _ _ _
  constructor
  · intro h
    refine ⟨fun y => ?_,?_,fun y => ?_,?_,?_⟩
    · obtain ⟨x,rfl⟩ := H.φ.surjective y
      exact (attached_speed he x) ▸ h.expanding x
    · intro y t hy u v hu hv
      obtain ⟨x,rfl⟩ := H.φ.surjective y
      obtain ⟨w,hw,rfl⟩ := frame_onto H hu
      obtain ⟨z,hz,rfl⟩ := frame_onto H hv
      rw [← hq,sky_conformal O V hw hz,h.metric _ _ hy _ _ hw hz,attached_speed he]
      have hp := (weight_pos O V (pt_dot_self (H.φ x))).ne'
      field_simp
      dsimp only [H]
      ring
    · obtain ⟨x,rfl⟩ := H.φ.surjective y
      exact h.pressure x
    · intro y u hu
      obtain ⟨x,rfl⟩ := H.φ.surjective y
      obtain ⟨v,hv,rfl⟩ := frame_onto H hu
      rw [← ht,h.torsion]
      exact attached_gradient hc he x hv
    · intro y t ht
      obtain ⟨x,rfl⟩ := H.φ.surjective y
      have hh := h.energy x t ht
      rw [attached_speed he] at hh
      exact hh
  · intro h
    refine ⟨fun x => ?_,?_,fun x => h.pressure (H.φ x),?_,?_⟩
    · rw [attached_speed he]
      exact h.expanding _
    · intro x t hx u v hu hv
      rw [hq,h.metric _ _ hx _ _ (frame_dot_tangent H hu) (frame_dot_tangent H hv),
        sky_conformal O V hu hv,attached_speed he]
      have hp := (weight_pos O V (pt_dot_self (H.φ x))).ne'
      field_simp
      dsimp only [H]
      ring
    · intro x
      let L := (R.speed x)⁻¹ • tgrad (R.speed ∘ pole) (pt x)
      have hb : (R.w x-L) ⬝ᵥ pt x = 0 := by
        dsimp only [L]
        rw [sub_dotProduct,R.tangent,smul_dotProduct,tgrad_tan _ _ (pt_dot_self x),
          smul_zero,sub_zero]
      apply sub_eq_zero.mp
      apply dotProduct_self_eq_zero.mp
      rw [sub_dotProduct,ht,h.torsion _ _ (frame_dot_tangent H hb),
        attached_gradient hc he x hb,sub_self]
    · intro x t hx
      rw [attached_speed he]
      exact h.energy _ t hx

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
