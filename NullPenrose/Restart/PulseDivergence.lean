module

public import NullPenrose.Restart.PulseDerivatives

/-!
# Angular divergence and exactness of meridional one-forms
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

open Amplitude (axis)

lemma axis_dot (u : V3) : axis ⬝ᵥ u = u 2 := by simp [axis,dotProduct,Fin.sum_univ_three]

lemma height_derivative (u v : V3) :
    fderiv ℝ (fun x => tproj x axis) u v = -(u 2 • v + v 2 • u) := by
  have h : HasFDerivAt (fun x : V3 => x 2)
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) (φ := fun _ => ℝ)) u :=
    (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) (φ := fun _ => ℝ)).hasFDerivAt
  have hd := (hasFDerivAt_const axis u (𝕜 := ℝ)).sub (h.smul (hasFDerivAt_id u))
  simp only [tproj,axis_dot]
  erw [hd.fderiv]
  simp

lemma height_component {u w : V3} (hw : u ⬝ᵥ w = 0) : tproj u axis ⬝ᵥ w = w 2 := by
  rw [tproj,sub_dotProduct,smul_dotProduct,hw,smul_zero,sub_zero,axis_dot]

lemma height_norm {u : V3} (hu : u ∈ S2) : tproj u axis ⬝ᵥ tproj u axis = 1-(u 2)^2 := by
  rw [height_component ((dotProduct_comm _ _).trans (tproj_tangent hu _))]
  rw [tproj,axis_dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,show axis 2 = 1 by rfl,pow_two]

lemma meridian_tangent (f : Scalar) (δ s : ℝ) {u : V3} (hu : u ∈ S2) :
    meridianField f δ (s,u) ⬝ᵥ u = 0 := by
  rw [meridianField,smul_dotProduct,tproj_tangent hu,smul_zero]

section

variable {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry) (δ s : ℝ)
include hf

theorem meridian_angular (u v w : V3) (hw : u ⬝ᵥ w = 0) :
    fderiv ℝ (fun x => meridianField f δ (s,x)) u v ⬝ᵥ w =
      dx f (δ,u 2) (s/δ) * v 2 * w 2 -
        atSheet f δ (s,u) * u 2 * (v ⬝ᵥ w) := by
  have h := (contDiff_slice ((sheet_smooth hf δ).of_le (by norm_num : (1:WithTop ℕ∞) ≤ ∞))
    s).differentiable one_ne_zero u
  have ht := (contDiff_tproj (n := 1) contDiff_id (contDiff_const (c := axis))).differentiable
    one_ne_zero u
  change DifferentiableAt ℝ (fun y => tproj y axis) u at ht
  change fderiv ℝ (fun y => atSheet f δ (s,y) • tproj y axis) u v ⬝ᵥ w = _
  rw [fderiv_fun_smul h ht]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,sheet_sky hf δ,height_derivative,
    add_dotProduct,smul_dotProduct,neg_dotProduct,hw,height_component hw,
    smul_eq_mul]
  ring


theorem meridian_div (θ φ : ℝ) :
    jdiv (meridianField f δ) s θ φ = divergence f (δ,cos θ) (s/δ) := by
  rw [jdiv_slice ((meridian_smooth hf δ).of_le (by norm_num)),divS,
    meridian_angular hf δ s _ _ _ (nVec_dot_eθ _ _),
    meridian_angular hf δ s _ _ _ (nVec_dot_eφ _ _),eθ_dot_self,eφ_dot_self]
  simp only [divergence,atSheet,show nVec θ φ 2 = cos θ from rfl,
    show eθ θ φ 2 = -sin θ from rfl,show eφ θ φ 2 = 0 from rfl]
  linear_combination dx f (δ,cos θ) (s/δ) * Real.sin_sq_add_cos_sq θ

theorem meridian_curl (θ φ : ℝ) :
    curlS (fun x => meridianField f δ (s,x)) θ φ = 0 := by
  rw [curlS,meridian_angular hf δ s _ _ _ (nVec_dot_eφ _ _),
    meridian_angular hf δ s _ _ _ (nVec_dot_eθ _ _),dotProduct_comm (eφ θ φ)]
  ring

theorem meridian_closed (θ φ : ℝ) :
    jdiv (fun z => crossProduct (meridianField f δ z) z.2) s θ φ = 0 := by
  have hh : ContDiff ℝ 1 (meridianField f δ) := (meridian_smooth hf δ).of_le (by norm_num)
  have he (x : V3) : crossProduct (meridianField f δ (s,x)) x =
      crossProduct x (-meridianField f δ (s,x)) := by
    rw [map_neg,← cross_anticomm]
  have hu : ContDiff ℝ 1 (fun z => crossProduct (meridianField f δ z) z.2) :=
    ((contDiff_const (c := crossBL)).clm_apply hh).clm_apply contDiff_snd
  rw [jdiv_slice hu]
  simp_rw [he]
  rw [divS_cross_field (contDiff_slice hh s).neg]
  have hc := meridian_curl hf δ s θ φ
  have hd := ((contDiff_slice hh s).differentiable one_ne_zero (nVec θ φ)).hasFDerivAt.neg.fderiv
  rw [curlS] at hc ⊢
  erw [hd]
  simp [neg_dotProduct,sub_eq_zero.mp hc]

end

end Pulse

end RN


end

end NullPenrose.ShearedFit
