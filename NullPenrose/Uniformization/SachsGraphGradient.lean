module

public import NullPenrose.Uniformization.SachsGraphConformalJet

/-!
# Divergence of the angular gradient

Differentiating the lowering equation with the round connection
expresses the derivative of the raised gradient through the Hessian
and the first metric jet. Only values and derivatives on the sphere
enter the divergence formula.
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

variable {x : Sph} {f : V3 → ℝ} {q : V3 → End3} {Y : V3 → V3} {u v : V3}

lemma dQ_arg3 (q : V3 → End3) (x a b u v : V3) (s t : ℝ) :
    dQ q a b (s • u + t • v) x = s * dQ q a b u x + t * dQ q a b v x := by
  simp only [dQ,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

lemma inverse_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (h : DifferentiableAt ℝ f x) (hp : f x ≠ 0) (u : E) :
    fderiv ℝ (fun y => (f y)⁻¹) x u = -(f x ^ 2)⁻¹ * fderiv ℝ f x u := by
  rw [show (fun y => (f y)⁻¹) = (fun t : ℝ => t⁻¹) ∘ f from rfl,
    fderiv_comp x (hasDerivAt_inv hp).differentiableAt h,fderiv_inv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,
    mul_comm]

lemma div_smul (hf : DifferentiableAt ℝ f (pt x)) (hY : DifferentiableAt ℝ Y (pt x))
    (ht : Y (pt x) ⬝ᵥ pt x = 0) :
    Rest.divergence (fun y => f y • Y y) (pt x) =
      f (pt x) * Rest.divergence Y (pt x) + fderiv ℝ f (pt x) (Y (pt x)) := by
  obtain ⟨b,c,F⟩ := frame_at (pt_dot_self x)
  have he (A : End3) : tangentialTrace (pt x) A = A b ⬝ᵥ b + A c ⬝ᵥ c := by
    rw [tangentialTrace,trace3_frame F (by rw [ContinuousLinearMap.comp_apply,
      project_self,map_zero]),ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      project_eq (dot_flip F.hux),project_eq (dot_flip F.hvx)]
  have hv := congrArg (fderiv ℝ f (pt x)) (F.decomp (Y (pt x)))
  rw [ht,zero_smul,add_zero,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hv
  simp only [Rest.divergence,fderiv_fun_smul hf hY,he,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,add_dotProduct,smul_dotProduct,smul_eq_mul]
  linarith only [hv]

lemma div_divide (hf : DifferentiableAt ℝ f (pt x)) (hp : f (pt x) ≠ 0)
    (hY : DifferentiableAt ℝ Y (pt x)) (ht : Y (pt x) ⬝ᵥ pt x = 0) :
    Rest.divergence (fun y => (f y)⁻¹ • Y y) (pt x) =
      Rest.divergence Y (pt x) / f (pt x) -
        (tgrad f (pt x) ⬝ᵥ Y (pt x)) / f (pt x)^2 := by
  rw [div_smul (f := fun y => (f y)⁻¹) (hf.inv hp) hY ht,inverse_diff hf hp,
    tangent_at _ ht]
  ring

structure Raised (q : V3 → End3) (f : V3 → ℝ) (Y : V3 → V3) : Prop where
  metric : Angular q
  smooth : ContDiff ℝ 2 f
  diff : ContDiff ℝ 1 Y
  tangent : ∀ x : Sph, Y (pt x) ⬝ᵥ pt x = 0
  lower : ∀ x : Sph, q (pt x) (Y (pt x)) = tgrad f (pt x)

namespace Raised
variable (H : Raised q f Y)
include H

lemma component (x : Sph) (b : V3) :
    q (pt x) b ⬝ᵥ Y (pt x) = tgrad f (pt x) ⬝ᵥ b := by
  rw [H.metric.symm,H.lower]

lemma expand (F : Dyad x (q (pt x)) u v) :
    Y (pt x) = (tgrad f (pt x) ⬝ᵥ u) • u + (tgrad f (pt x) ⬝ᵥ v) • v := by
  simpa only [H.component] using F.expand (H.tangent x)

lemma norm (F : Dyad x (q (pt x)) u v) :
    tgrad f (pt x) ⬝ᵥ Y (pt x) = (tgrad f (pt x) ⬝ᵥ u)^2 + (tgrad f (pt x) ⬝ᵥ v)^2 := by
  rw [H.expand F,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,sq]

lemma derivative {a b : V3} (ha : a ⬝ᵥ pt x = 0) (hb : b ⬝ᵥ pt x = 0) :
    fderiv ℝ Y (pt x) a ⬝ᵥ q (pt x) b =
      Hess f (pt x) a b - dQ q a b (Y (pt x)) (pt x) := by
  have hm := H.metric.smooth.differentiable (by norm_num) (pt x)
  have hd := hm.clm_apply (differentiableAt_const b)
  have hY := H.diff.differentiable one_ne_zero (pt x)
  have hg := (contDiff_tgrad H.smooth).differentiable one_ne_zero (pt x)
  have he := tangent_congr (F := fun z => q z b ⬝ᵥ Y z)
    (G := fun z => tgrad f z ⬝ᵥ b) (fun z => H.component z b)
    (by unfold dotProduct;fun_prop) (by unfold dotProduct;fun_prop) ha
  rw [dot_diff hd hY,applied_diff hm,dot_const_diff hg,
    ← dQ_tan q ha hb (H.tangent x),dotProduct_comm (q (pt x) b)] at he
  unfold Hess
  linarith only [he]

lemma divergence (F : Dyad x (q (pt x)) u v) :
    Rest.divergence Y (pt x) =
      Hess f (pt x) u u + Hess f (pt x) v v -
        ((tgrad f (pt x) ⬝ᵥ u) * (dQ q u u u (pt x) + dQ q v v u (pt x)) +
        (tgrad f (pt x) ⬝ᵥ v) * (dQ q u u v (pt x) + dQ q v v v (pt x))) := by
  rw [F.div,H.derivative F.hu F.hu,H.derivative F.hv F.hv,
    H.expand F,dQ_arg3,dQ_arg3]
  ring

end Raised

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
