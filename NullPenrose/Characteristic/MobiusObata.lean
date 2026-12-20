module

public import NullPenrose.Characteristic.MobiusDivergence

/-!
# Scalar curvature equation for the reciprocal dilation

We write the Liouville equation for the reciprocal dilation. All
fields below use ambient derivatives restricted to the sphere.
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

namespace Gaussian

namespace Affine

namespace Mobius

def Δ (p : V3 → ℝ) := divA (tgrad p)

lemma div_product {p : V3 → ℝ} {X : V3 → V3}
    (hp : ContDiff ℝ 1 p) (hX : ContDiff ℝ 1 X)
    (ht : ∀ x ∈ S2, X x ⬝ᵥ x = 0) {x : V3} (hx : x ∈ S2) :
    divA (fun y => p y • X y) x = p x * divA X x + fderiv ℝ p x (X x) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [← divS_eq_divA,divS_scale hp hX ht,divS_eq_divA,tgrad_dot_tan (ht _ hx)]

lemma div_sub {X Y : V3 → V3} (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y)
    {x : V3} (hx : x ∈ S2) :
    divA (fun y => X y - Y y) x = divA X x - divA Y x := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  erw [F.divA_eq,F.divA_eq X,F.divA_eq Y,
    (((hX.differentiable one_ne_zero x).hasFDerivAt).sub
      (hY.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  simp only [sub_apply,sub_dotProduct]
  ring

structure Dilation where
  p : V3 → ℝ
  smooth : ContDiff ℝ 5 p
  pos : ∀ x, 0 < p x
  scalar : ∀ x ∈ S2,
    p x * Δ p x - tgrad p x ⬝ᵥ tgrad p x + p x ^ 2 = 1

namespace Conformal

variable (B : Conformal)

def reciprocal (x : V3) : ℝ := (B.k x)⁻¹

lemma reciprocal_C5 : ContDiff ℝ 5 B.reciprocal := B.scale.inv (fun x => (B.pos x).ne')

lemma reciprocal_grad :
    tgrad B.reciprocal = fun x => (- B.reciprocal x) • B.b x := by
  have he : B.reciprocal = fun x => exp (- log (B.k x)) :=
    funext fun x => by rw [exp_neg,exp_log (B.pos x)]; rfl
  rw [he,tgrad_exp (B.log_C5.neg.of_le (by norm_num))]
  funext x
  have hg : grad (fun y => -log (B.k y)) x = -grad (fun y => log (B.k y)) x := by
    ext i
    erw [grad,((B.log_C5.differentiable (by norm_num) x).hasFDerivAt.neg).fderiv]
    rfl
  rw [tgrad,hg,b,tgrad,tproj,tproj,neg_dotProduct,neg_smul,neg_smul]
  simp only [smul_sub,smul_neg]
  abel

def dilation : Dilation where
  p := B.reciprocal
  smooth := B.reciprocal_C5
  pos x := inv_pos.mpr (B.pos x)
  scalar x hx := by
    have hg : divA B.b x = 1 - B.k x ^ 2 := B.liouville hx
    have h := div_product (B.reciprocal_C5.neg.of_le (by norm_num))
      (B.b_C4.of_le (by norm_num)) (fun _ hy => B.b_tan hy) hx
    erw [(B.reciprocal_C5.differentiable (by norm_num) x).hasFDerivAt.neg.fderiv,
      neg_apply,← tgrad_dot_tan (B.b_tan hx),B.reciprocal_grad,hg] at h
    rw [Δ,B.reciprocal_grad,h]
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,reciprocal]
    field_simp [(B.pos x).ne']
    ring

end Conformal

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
