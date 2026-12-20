module

public import NullPenrose.Uniformization.SachsGraphBrioschi

/-!
# Conformal change of a level metric

Differentiate the physical metric written as a square times
a normalized angular field. The Hessian used here is the
differential of the tangential gradient, tested on tangent
vectors. This permits an arbitrary extension away from the sphere.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.ShearedFit.Horizon.Gaussian
open Luminosity Ambient NullPenrose.Potential.Schauder

namespace SachsGraph

def scaled (f : V3 → ℝ) (q : V3 → End3) (y : V3) := f y ^ 2 • q y

def Hess (f : V3 → ℝ) (y a b : V3) := fderiv ℝ (tgrad f) y a ⬝ᵥ b

lemma tangent_pair (f : V3 → ℝ) (y b : V3) :
    fderiv ℝ f y (project y b) = tgrad f y ⬝ᵥ b := by
  rw [← grad_dot,tgrad,tproj,project_apply,dotProduct_sub,dotProduct_smul,
    sub_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_comm]

lemma tangent_at (f : V3 → ℝ) {y b : V3} (hb : b ⬝ᵥ y = 0) :
    fderiv ℝ f y b = tgrad f y ⬝ᵥ b := by
  rw [tgrad,tproj_dot_tan hb,grad_dot]

lemma scaled_angular {f : V3 → ℝ} {q : V3 → End3} (hf : ContDiff ℝ 2 f) (hq : Angular q) :
    Angular (scaled f q) := by
  refine ⟨(hf.pow 2).smul hq.smooth,fun x => ?_,fun x b c => ?_⟩
  · rw [scaled,smul_apply,hq.normal,smul_zero]
  simp only [scaled,smul_apply,smul_dotProduct,hq.symm x b c]

variable {f : V3 → ℝ} {q : V3 → End3} (hf : ContDiff ℝ 2 f) (hq : Angular q)
include hf hq

lemma scaled_dQ (b c e y : V3) :
    dQ (scaled f q) b c e y =
      f y ^ 2 * dQ q b c e y + 2 * f y * (tgrad f y ⬝ᵥ b) * (q y c ⬝ᵥ e) := by
  have hd := hf.differentiable (by norm_num) y
  unfold dQ scaled
  rw [fderiv_fun_smul (hd.fun_pow 2) (hq.smooth.differentiable (by norm_num) y),
    fderiv_fun_pow _ hd]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_dotProduct,
    add_dotProduct,smul_eq_mul,tangent_pair]
  norm_num
  ring

lemma scaled_koszul (b c e y : V3) :
    koszul (scaled f q) b c e y =
      f y ^ 2 * koszul q b c e y + f y * ((tgrad f y ⬝ᵥ b) * (q y c ⬝ᵥ e) +
        (tgrad f y ⬝ᵥ c) * (q y b ⬝ᵥ e) - (tgrad f y ⬝ᵥ e) * (q y b ⬝ᵥ c)) := by
  simp only [koszul,scaled_dQ hf hq]
  ring

lemma scaled_ddQ {x : Sph} {a b c e : V3}
    (ha : a ⬝ᵥ pt x = 0) (hc : c ⬝ᵥ pt x = 0) (he : e ⬝ᵥ pt x = 0) :
    ddQ (scaled f q) (pt x) a b c e =
      f (pt x)^2 * ddQ q (pt x) a b c e +
      2 * f (pt x) * ((tgrad f (pt x) ⬝ᵥ a) * dQ q b c e (pt x) +
        (tgrad f (pt x) ⬝ᵥ b) * dQ q a c e (pt x) + Hess f (pt x) a b * (q (pt x) c ⬝ᵥ e)) +
      2 * (tgrad f (pt x) ⬝ᵥ a) * (tgrad f (pt x) ⬝ᵥ b) * (q (pt x) c ⬝ᵥ e) := by
  have hd := hf.differentiable (by norm_num) (pt x)
  have hg := (contDiff_tgrad hf).differentiable one_ne_zero (pt x)
  have h₁ : DifferentiableAt ℝ (fun y => tgrad f y ⬝ᵥ b) (pt x) := by
    unfold dotProduct
    fun_prop
  have hm := hq.smooth.differentiable (by norm_num) (pt x)
  have h₂ : DifferentiableAt ℝ (fun y => q y c ⬝ᵥ e) (pt x) := by
    unfold dotProduct
    fun_prop
  have h₃ := (dQ_smooth hq.smooth b c e).differentiable one_ne_zero (pt x)
  have h₄ := (differentiableAt_const (2:ℝ)).fun_mul hd
  have hi : dQ (scaled f q) b c e =
      (fun y => f y^2 * dQ q b c e y + 2 * f y * (tgrad f y ⬝ᵥ b) * (q y c ⬝ᵥ e)) :=
    funext (scaled_dQ hf hq b c e)
  rw [ddQ,hi,fderiv_fun_add ((hd.fun_pow 2).fun_mul h₃) ((h₄.fun_mul h₁).fun_mul h₂),
    fderiv_fun_mul (hd.fun_pow 2) h₃,fderiv_fun_mul (h₄.fun_mul h₁) h₂,fderiv_fun_mul h₄ h₁,
    fderiv_fun_mul (differentiableAt_const (2:ℝ)) hd,fderiv_fun_pow 2 hd]
  simp only [add_apply,smul_apply,smul_eq_mul,fderiv_const_apply,zero_apply,
    dot_const_diff hg,dot_const_diff (hm.clm_apply (differentiableAt_const c)),
    applied_diff hm,tangent_at _ ha,← dQ_tan q ha hc he, Hess,ddQ]
  norm_num
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
