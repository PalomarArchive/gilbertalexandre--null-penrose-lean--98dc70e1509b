module

public import NullPenrose.ShearedComplete.AffineDominant

/-!
# Round divergence of an axial current, including the poles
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


namespace AffineSphere

open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner

namespace Profile

open NullPenrose.Theorem12Fit CapFamily

lemma axial_deriv {F : ℝ → ℝ} {b : V3 → V3} {x v : V3}
    (hx : x ∈ S2) (hv : v ⬝ᵥ v = 1) (ht : x ⬝ᵥ v = 0)
    (hb : DifferentiableAt ℝ b x) (hf : DifferentiableAt ℝ F (x 2))
    (he : ∀ y ∈ S2, b y = F (y 2) • tproj y axis) :
    fderiv ℝ b x v ⬝ᵥ v = deriv F (x 2) * (v 2)^2 - F (x 2) * x 2 := by
  have hd := hasDerivAt_gc_zero x v
  have h₁ := hb.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (gc_zero _ _).symm
  have h₂ := (hasFDerivAt_dot v (b x)).comp_hasDerivAt_of_eq 0 h₁
    (by rw [Function.comp_apply,gc_zero])
  have h₃ := (hasFDerivAt_dot v x).comp_hasDerivAt_of_eq 0 hd (gc_zero _ _).symm
  have h₄ : HasDerivAt (fun t => gc x v t 2) (v 2) 0 := by
    simpa only [Function.comp_def,dotL_apply,height] using
      (hasFDerivAt_dot axis x).comp_hasDerivAt_of_eq 0 hd (gc_zero _ _).symm
  have h₅ := hf.hasDerivAt.comp_of_eq 0 h₄ (by rw [gc_zero])
  have h₆ := h₅.mul ((h₄.mul h₃).const_sub (v 2))
  rw [dotL_apply] at h₂
  apply h₂.unique
  refine (h₆.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [Pi.mul_apply,Function.comp_apply,he _ (gc_unit hx hv ht t),tproj,smul_dotProduct,sub_dotProduct,
      smul_eq_mul,dotProduct_comm axis,height]
  · simp only [Pi.mul_apply,Function.comp_apply, gc_zero, dotL_apply,hv,ht]
    ring

lemma axis_unit : axis ⬝ᵥ axis = 1 := by rw [height]; simp [axis]

lemma axial_div {F : ℝ → ℝ} {b : V3 → V3} {θ φ D : ℝ}
    (hb : DifferentiableAt ℝ b (nVec θ φ)) (hf : DifferentiableAt ℝ F (nVec θ φ 2))
    (he : ∀ y ∈ S2, b y = F (y 2) • tproj y axis)
    (hd : HasDerivAt (fun x => (1-x^2)*F x) D (nVec θ φ 2)) :
    divS b θ φ = D := by
  have hx := SphereGreenOperator.RotFamily.nVec_mem_S2 θ φ
  have e := (frameS θ φ).dot_eq axis axis
  rw [axis_unit] at e
  simp only [dotProduct_comm axis,height] at e
  have h := hd.unique ((hasDerivAt_oneSubSq _).mul hf.hasDerivAt)
  rw [divS,axial_deriv hx (eθ_dot_self θ φ) (nVec_dot_eθ θ φ) hb hf he,
    axial_deriv hx (eφ_dot_self θ φ) (nVec_dot_eφ θ φ) hb hf he,h]
  linear_combination -deriv F (nVec θ φ 2) * e

end Profile

end AffineSphere

end

end NullPenrose.ShearedFit
