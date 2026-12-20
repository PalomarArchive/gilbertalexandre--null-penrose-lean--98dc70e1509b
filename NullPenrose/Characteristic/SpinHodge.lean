module

public import NullPenrose.Characteristic.SpinGauss

/-!
# Divergence of the torsion one-form

The angular trace in the parallel tetrad contains a spin term. It
combines with the derivative of the raised one-form into the divergence
of the Hodge flux used in the one-break balance.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

lemma dual_restricted (x : V3) (C : Endo) (v : V3) :
    dual (tangentPart x C) v = tproj x (dual C (tproj x v)) := by
  have h (w : V3) : dual (tangentPart x C) v ⬝ᵥ w =
      tproj x (dual C (tproj x v)) ⬝ᵥ w := by
    rw [dual_dot, tangentPart_apply, Angular.dot_projection x (C _),
      Angular.dot_projection, dual_dot]
  ext i
  simpa using h (Pi.single i 1)

lemma dual_scalar (r : ℝ) (C : Endo) (v : V3) : dual (r • C) v = r • dual C v := by
  ext i
  simp [dual_apply, Screen.trans, smul_dotProduct]

lemma trace_rotate {x : V3} (hx : x ∈ S2) {M : Endo} (hm : PlaneMap x M) (A : Endo) :
    Screen.tr x (M.comp A) = Screen.tr x (A.comp M) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have F := axes_frame (θ,φ)
  rw [tr_block F, tr_block F, Angular.block_left F hm.normal,
    block_comp F _ _ (fun _ => hm.tangent _), Matrix.trace_mul_comm]

lemma project_rate {M : Base → V3} (hM : ContDiff ℝ 1 M) {z : Base} (ht : M z ⬝ᵥ z.2 = 0)
    (u : Base) {v : V3} (hv : v ⬝ᵥ z.2 = 0) :
    fderiv ℝ (fun y => tproj y.2 (M y)) z u ⬝ᵥ v = fderiv ℝ M z u ⬝ᵥ v := by
  have he := along hM z u
  have hx := (axis_deriv z u).snd
  have hh := he.sub ((hasDerivAt_dot he hx).smul hx)
  rw [along_unique (contDiff_tproj contDiff_snd hM) hh]
  simp [axis_zero, ht, sub_dotProduct, smul_dotProduct, dotProduct_comm z.2 v, hv]

namespace Data

variable (D : Data)

lemma w_weight (z : Base) :
    D.w z = (1 / D.volume z) • tproj z.2 (dual (D.polar.C z) (tproj z.2 (D.W z))) := by
  rw [w, invE, Polar.inv, dual_scalar, dual_restricted]
  rfl

lemma flux_eq :
    D.flux = fun z => tproj z.2 (D.polar.C z (D.w z)) := by
  funext z
  rw [D.w_weight, map_smul, ← tangentMap_apply, map_smul, tangentMap_apply]
  rfl

lemma H_eq (z : Base) : D.H z = D.invE z (Screen.columns D.polar.C z) := by
  rw [invE, Polar.inv, smul_apply, tangentPart_apply]
  rfl

lemma flux_square {z : Base} (hx : z.2 ∈ S2) :
    D.flux z ⬝ᵥ D.W z / D.volume z = D.w z ⬝ᵥ D.w z := by
  rw [D.flux_eq, Angular.dot_projection, ← dual_dot, dotProduct_comm (dual _ _)]
  have he : D.w z ⬝ᵥ D.w z = D.w z ⬝ᵥ
      ((1 / D.volume z) • tproj z.2 (dual (D.polar.C z) (tproj z.2 (D.W z)))) :=
    congrArg (D.w z ⬝ᵥ ·) (D.w_weight z)
  rw [he, dotProduct_smul, ← Angular.dot_projection, Screen.proj_eq (D.w_tan hx), smul_eq_mul]
  ring

lemma C_test {z : Base} (hx : z.2 ∈ S2) (v : V3) {u : V3} (hu : u ⬝ᵥ z.2 = 0) :
    D.polar.C z v ⬝ᵥ u = D.volume z * (D.invE z v ⬝ᵥ u) := by
  have h := (D.C_split _ hx z.1).normal _ hu
  change D.polar.C z z.2 ⬝ᵥ u = 0 at h
  have he : D.polar.C z (tproj z.2 v) ⬝ᵥ u = D.polar.C z v ⬝ᵥ u := by
    simp [tproj, sub_dotProduct, smul_dotProduct, h]
  have hi : D.invE z = (1 / D.volume z) • tangentPart z.2 (D.polar.C z) := rfl
  rw [hi, smul_apply, smul_dotProduct, tangentPart_apply, tproj_dot_tan hu, he, smul_eq_mul]
  field_simp [(D.volume_pos z).ne']

lemma flux_diff {z : Base} (hx : z.2 ∈ S2) {u : V3} (hu : u ⬝ᵥ z.2 = 0) :
    fderiv ℝ D.flux z (0,u) ⬝ᵥ u =
      fderiv ℝ D.polar.C z (0,u) (D.w z) ⬝ᵥ u +
      D.volume z * (D.invE z (fderiv ℝ D.w z (0,u)) ⬝ᵥ u) := by
  have hc : ContDiff ℝ 1 D.polar.C := D.polar.C_C2.of_le (by norm_num)
  have hw : ContDiff ℝ 1 D.w := D.w_C2.of_le (by norm_num)
  have ht := (D.C_split _ hx z.1).tangent _ (D.w_tan hx)
  have hf := (along hc z (0,u)).clm_apply (along hw z (0,u))
  rw [axis_zero] at hf
  rw [D.flux_eq, project_rate (hc.clm_apply hw) ht _ hu, along_unique (hc.clm_apply hw) hf,
    add_dotProduct, D.C_test hx _ hu]

lemma flux_div {z : Base} {u v : V3} (F : Frame u v z.2) :
    skyDiv D.flux z =
      Screen.columns D.polar.C z ⬝ᵥ D.w z +
      D.volume z * Screen.tr z.2 ((angular D.w z).comp (D.invE z)) := by
  have hx : z.2 ∈ S2 := F.hxx
  rw [skyDiv_eq D.flux z F, D.flux_diff hx F.hux, D.flux_diff hx F.hvx,
    ← trace_rotate hx (D.invE_plane hx), Screen.tr_eq F]
  have he := Screen.columns_eq D.polar.C z.1 F (D.w z)
  change Screen.columns D.polar.C z ⬝ᵥ D.w z =
    fderiv ℝ D.polar.C z (0,u) (D.w z) ⬝ᵥ u +
      fderiv ℝ D.polar.C z (0,v) (D.w z) ⬝ᵥ v at he
  rw [he]
  simp only [angular, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  ring

lemma frame_H {z : Base} (hz : D.Tube z) :
    D.frameE z (D.H z) = tproj z.2 (Screen.columns D.polar.C z) := by
  rw [D.H_eq, ← plane_self (D.invE_plane hz.1), D.frame_inv hz (tproj_tangent hz.1 _)]

lemma turn_trace {z : Base} (hz : D.Tube z) {u v : V3} (F : Frame u v z.2)
    (a b : V3) :
    (crossProduct z.2 a ⬝ᵥ D.invE z u) * (crossProduct z.2 b ⬝ᵥ u) +
    (crossProduct z.2 a ⬝ᵥ D.invE z v) * (crossProduct z.2 b ⬝ᵥ v) =
    D.frameE z a ⬝ᵥ b / D.volume z := by
  rw [D.inverse_turn hz _ F.hux, D.inverse_turn hz _ F.hvx, turn_left F, turn_left F,
    turn_right F, turn_right F, F.dot_eq (D.frameE z a) b, (D.frameE_plane hz.1).tangent]
  ring

lemma connection_trace {z : Base} (hz : D.Tube z) {u v : V3} (F : Frame u v z.2) :
    fderiv ℝ D.w z (0,D.invE z u) ⬝ᵥ u + fderiv ℝ D.w z (0,D.invE z v) ⬝ᵥ v +
    (D.eta z (D.invE z u) * (crossProduct z.2 (D.w z) ⬝ᵥ u) +
     D.eta z (D.invE z v) * (crossProduct z.2 (D.w z) ⬝ᵥ v)) =
    skyDiv D.flux z / D.volume z := by
  rw [eta, eta, D.turn_trace hz F, D.frame_H hz, tproj_dot_tan (D.w_tan hz.1),
    D.flux_div F, Screen.tr_eq F]
  simp only [angular, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  field_simp [(D.volume_pos z).ne']
  ring

end Data

end Horizon

end

end NullPenrose.ShearedFit
