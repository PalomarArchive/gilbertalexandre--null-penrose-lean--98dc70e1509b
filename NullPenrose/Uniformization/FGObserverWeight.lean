module

public import NullPenrose.Uniformization.FGRestSeries

/-!
# Relative conformal factor of the boundary observer

The Lorentz time component on the original labels gives the square
root of the inverse sky Jacobian. It converts the initial area-radius
derivative into the rest-sky slope. The same factor relates the two
round metrics at every generator.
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

namespace Rest
open NullPenrose.GeneralCoframeReduction (ofPM)
open Polar

variable (O V : Observer)

/-- The time component of the relative Lorentz transformation on the
original labels, written without a division off the sphere. -/
def weight (x : V3) : ℝ :=
  Real.cosh V.t * Boost.raw O.v (-O.t) x +
    Real.sinh V.t * (V.v ⬝ᵥ Boost.num O.v (-O.t) x)

lemma weight_smooth : ContDiff ℝ ∞ (weight O V) := by
  unfold weight Boost.raw Boost.num
  exact (contDiff_const.mul (contDiff_const.add (contDiff_const.mul
    (contDiff_dot contDiff_const contDiff_id)))).add (contDiff_const.mul
      (contDiff_dot contDiff_const (contDiff_id.add
        (((contDiff_const.mul (contDiff_dot contDiff_const contDiff_id)).add
          contDiff_const).smul contDiff_const))))

lemma weight_eq {x : V3} (hx : x ∈ S2) :
    weight O V x = Boost.fac O.v (-O.t) x * V.f (O.x x) := by
  have h := (Boost.fac_pos O.v (-O.t) x).ne'
  rw [Observer.f,Boost.fac_eq V.unit _ (O.xp hx),weight,← Boost.fac_eq O.unit _ hx,
    Boost.raw,Observer.x,Boost.act,dotProduct_smul,smul_eq_mul]
  field_simp

lemma weight_pos {x : V3} (hx : x ∈ S2) : 0 < weight O V x := by
  rw [weight_eq O V hx]
  exact mul_pos (Boost.fac_pos _ _ _) (V.fpos _)

lemma weight_on_sky (x : Sph) :
    weight O V (pt ((skyChange O V).φ x)) =
      (O.f (V.x (pt x)))⁻¹ * V.f (V.x (pt x)) := by
  rw [weight_eq O V (pt_dot_self _)]
  change Boost.fac O.v (-O.t) (O.y (V.x (pt x))) * V.f (O.x (O.y (V.x (pt x)))) = _
  rw [O.xy (V.xp (pt_dot_self x)),Observer.y,
    Boost.fac_inverse O.unit _ (V.xp (pt_dot_self x))]
  rfl


lemma celestial_jacobian (x : Sph) :
    (celestial O).jacobian (pt x) = (O.f (pt x))⁻¹ ^ 2 := by
  obtain ⟨u,v,h⟩ := CK.frame_at (pt_dot_self x)
  have h' := Lift.frame O.unit O.t h
  have ht : triple (O.U (pt x) u) (O.U (pt x) v) (O.y (pt x)) = 1 := by
    rw [oriented_triple]
    exact h'.hx ▸ h'.hxx
  change triple (Lift.U O.v O.t _ _) (Lift.U O.v O.t _ _) _ = _ at ht
  rw [Lift.tangential O.unit _ (pt_dot_self x) h.hux,
    Lift.tangential O.unit _ (pt_dot_self x) h.hvx,triple_smul_left,triple_smul_mid] at ht
  rw [Diffeo.jacobian_apply _ x h]
  change O.f (pt x) * (O.f (pt x) * triple (fderiv ℝ (celestial O).F (pt x) u)
    (fderiv ℝ (celestial O).F (pt x) v) ((celestial O).F (pt x))) = 1 at ht
  have hf := (O.fpos (pt x)).ne'
  field_simp
  linear_combination ht

lemma sky_measure (x : Sph) :
    (skyChange_oriented O V).measure (pt x) = weight O V (pt ((skyChange O V).φ x)) := by
  have hc := (celestial V).jacobian_cancel x
  rw [celestial_jacobian] at hc
  change (V.f (V.x (pt x)))⁻¹ ^ 2 * _ = 1 at hc
  have hv := (V.fpos (V.x (pt x))).ne'
  field_simp at hc
  rw [Diffeo.Oriented.measure_eq]
  apply Real.sqrt_eq_iff_mul_self_eq_of_pos (weight_pos O V (pt_dot_self _)) |>.mpr
  rw [weight_on_sky,skyChange,Diffeo.jacobian_comp,celestial_jacobian,hc]
  change _ * _ * (_ * _) = (O.f (V.x (pt x)))⁻¹ ^ 2 * _
  ring

lemma reframe_speed (P : Sheet) (x : Sph) :
    (reframe P O V).speed x =
      let y := (skyChange O V).φ x
      weight O V (pt y) * P.speed y := by
  rw [reframe,Sheet.pull_speed,sky_measure]


lemma frame_dot_tangent (H : Diffeo) {x : Sph} {u : V3} (hu : u ⬝ᵥ pt x = 0) :
    H.frame (pt x) u ⬝ᵥ pt (H.φ x) = 0 := by
  rw [H.frame_tangent ((dotProduct_comm _ _).trans hu),dotProduct_comm]
  exact H.tangent x u ((dotProduct_comm _ _).trans hu)

lemma frame_onto (H : Diffeo) {x : Sph} {u : V3} (hu : u ⬝ᵥ pt (H.φ x) = 0) :
    ∃ v : V3, v ⬝ᵥ pt x = 0 ∧ H.frame (pt x) v = u := by
  refine ⟨H.symm.frame (pt (H.φ x)) u,?_,?_⟩
  · simpa [Diffeo.symm] using frame_dot_tangent H.symm hu
  · have hc := H.symm.frame_cancel (H.φ x)
    change (H.frame (pt (H.φ.symm (H.φ x)))).comp (H.symm.frame (pt (H.φ x))) = _ at hc
    rw [Homeomorph.symm_apply_apply] at hc
    exact congrArg (fun T : Endo => T u) hc

lemma celestial_conformal {x : Sph} {u v : V3} (hu : u ⬝ᵥ pt x = 0) (hv : v ⬝ᵥ pt x = 0) :
    O.f (pt x)^2 * ((celestial O).frame (pt x) u ⬝ᵥ (celestial O).frame (pt x) v) = u ⬝ᵥ v := by
  rw [Diffeo.frame_tangent _ ((dotProduct_comm _ _).trans hu),
    Diffeo.frame_tangent _ ((dotProduct_comm _ _).trans hv)]
  exact Boost.conformal O.unit O.t (pt_dot_self x) hu hv

lemma sky_conformal {x : Sph} {u v : V3} (hu : u ⬝ᵥ pt x = 0) (hv : v ⬝ᵥ pt x = 0) :
    let H := skyChange O V
    H.frame (pt x) u ⬝ᵥ H.frame (pt x) v = weight O V (pt (H.φ x))^2 * (u ⬝ᵥ v) := by
  let H := (celestial V).symm
  have ha := celestial_conformal O (frame_dot_tangent H hu) (frame_dot_tangent H hv)
  have hb := celestial_conformal V (frame_dot_tangent H hu) (frame_dot_tangent H hv)
  have hc : ((celestial V).frame (pt (H.φ x))).comp (H.frame (pt x)) =
      ContinuousLinearMap.id ℝ V3 := H.frame_cancel x
  rw [← ContinuousLinearMap.comp_apply,hc,← ContinuousLinearMap.comp_apply,hc] at hb
  dsimp only
  rw [weight_on_sky,skyChange,Diffeo.frame_comp,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hf := (O.fpos (V.x (pt x))).ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 hf)
  erw [ha,← hb]
  rw [show pt (H.φ x) = V.x (pt x) from rfl]
  simp only [ContinuousLinearMap.id_apply]
  field_simp

end Rest

end NullPenrose.Uniformization.FG
end
