module

public import NullPenrose.Characteristic.SkyCoframe

/-!
# Connection of the orthonormal sky lift

When differentiated in an angular direction the lift produces a
skew-symmetric connection and a normal term. The latter drops out of
the tangential coframe, even if its normal eigenvalue is arbitrary.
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

open Boost

namespace Observer

variable (O : Observer) {u : V3} (hu : u ⬝ᵥ u = 1)

include hu

lemma grad_f : tgrad O.f u = O.f u • O.b u := grad_fac_drift O.unit O.t hu

lemma df {z : V3} (hz : z ⬝ᵥ u = 0) :
    fderiv ℝ O.f u z = O.f u * (O.b u ⬝ᵥ z) := by
  rw [← tgrad_dot_tan hz, O.grad_f hu, smul_dotProduct, smul_eq_mul]

lemma dy {z : V3} (hz : z ⬝ᵥ u = 0) :
    fderiv ℝ O.y u z = (O.f u)⁻¹ • O.U u z := by
  rw [O.action hu hz, smul_smul, inv_mul_cancel₀ (O.fpos _).ne', one_smul]

lemma correction : Lift.correction O.v O.t u =
    O.U u (O.b u) + (1 - (O.f u)⁻¹) • O.y u := by
  have hf : O.f u = cosh O.t + sinh O.t * (O.v ⬝ᵥ u) := fac_eq O.unit O.t hu
  have hb : O.f u • O.b u = sinh O.t • (O.v - (O.v ⬝ᵥ u) • u) := fac_drift _ _ _
  have hu₁ : O.U u O.v = O.v +
      ((cosh O.t - 1) • O.v - sinh O.t • O.y u) +
      (O.v ⬝ᵥ u) • ((1-cosh O.t) • O.y u + sinh O.t • O.v) := by
    rw [U, Lift.apply, O.unit, one_smul, dotProduct_comm u O.v]
    rfl
  apply smul_right_injective V3 (O.fpos u).ne'
  dsimp only
  rw [smul_add, ← map_smul, hb, map_smul, map_sub, hu₁, map_smul, O.normal hu,
    smul_smul (O.f u) (1 - (O.f u)⁻¹), mul_sub (O.f u), mul_one, mul_inv_cancel₀ (O.fpos _).ne', hf]
  change _ • ((1 - cosh O.t) • O.y u + sinh O.t • O.v) = _
  linear_combination (norm := module) -(cosh_sq_sub_sinh_sq O.t) • O.y u

omit hu in
lemma applied_C1 (z : V3) : ContDiff ℝ 1 (fun x => O.U x z) :=
  O.U_C1.clm_apply contDiff_const

omit hu in
def dU (u d z : V3) : V3 := fderiv ℝ (fun x => O.U x z) u d

omit hu in
def Q (u d z : V3) : V3 := (d ⬝ᵥ z) • O.b u - (O.b u ⬝ᵥ z) • d

omit hu in
lemma derivative (u d z : V3) :
    O.dU u d z =
      (O.v ⬝ᵥ z) • (-(sinh O.t • fderiv ℝ O.y u d)) +
      ((u ⬝ᵥ z) • fderiv ℝ (Lift.correction O.v O.t) u d +
        (d ⬝ᵥ z) • Lift.correction O.v O.t u) := by
  have hy := ((O.y_C1.differentiable one_ne_zero) u).hasFDerivAt
  have hc := (((Lift.correction_C2 O.v O.t).differentiable (by norm_num)) u).hasFDerivAt
  have hm : HasFDerivAt (fun x => x ⬝ᵥ z) (dotCLM z) u := (dotCLM z).hasFDerivAt
  have h₁ := (((hy.const_smul (sinh O.t)).const_sub ((cosh O.t - 1) • O.v)).const_smul
    (O.v ⬝ᵥ z)).const_add z
  have h := h₁.add (hm.smul hc)
  change HasFDerivAt (fun x => O.U x z) _ u at h
  rw [dU, h.fderiv]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply]
  rfl

lemma derivative_eq {d z : V3} (hd : d ⬝ᵥ u = 0) (hz : z ⬝ᵥ u = 0) :
    O.dU u d z = O.U u (O.Q u d z) +
      ((d ⬝ᵥ z) * (1 - (O.f u)⁻¹)) • O.y u := by
  have h : sinh O.t * (O.v ⬝ᵥ z) = O.f u * (O.b u ⬝ᵥ z) :=
    (d_fac O.unit O.t hu z).symm.trans (O.df hu hz)
  rw [derivative, dotProduct_comm u z, hz, zero_smul, zero_add, O.correction hu,
    O.dy hu hd, Q, map_sub, map_smul, map_smul, smul_neg, smul_smul, smul_smul,
    mul_comm (O.v ⬝ᵥ z), h, mul_comm (O.f _) _, mul_assoc,
    mul_inv_cancel₀ (O.fpos _).ne', mul_one]
  module

end Observer

end

end NullPenrose.ShearedFit
