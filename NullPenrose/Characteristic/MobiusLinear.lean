module

public import NullPenrose.Characteristic.MobiusRigidity

/-!
# First harmonics of the reciprocal dilation

The trace-free Hessian equation makes the corrected scalar
and the ambient momentum constant on the sphere.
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

def north : V3 := ![0,0,1]

lemma north_mem : north ∈ S2 := north_mem_S2

lemma constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V3 → E} (hf : Differentiable ℝ f)
    (hd : ∀ x ∈ S2, ∀ u : V3, u ⬝ᵥ x = 0 → fderiv ℝ f x u = 0)
    {x : V3} (hx : x ∈ S2) : f x = f north := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have he (t : ℝ) : HasDerivAt (fun t => f (nVec t φ)) 0 t :=
    ((hf _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_nVec_θ t φ)).congr_deriv
      (hd _ (nVec_dot_self _ _) _ (frameS t φ).hux)
  have h := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) θ 0
  simpa [nVec,north] using h

namespace Dilation

variable (P : Dilation)

def center (x : V3) := P.p x + P.halfTrace x

def axis (x : V3) := P.g x - P.halfTrace x • x

def a := P.center north

def z := P.axis north

lemma center_C3 : ContDiff ℝ 3 P.center := (P.smooth.of_le (by norm_num)).add P.half_C3

lemma axis_C3 : ContDiff ℝ 3 P.axis :=
  (P.g_C4.of_le (by norm_num)).sub (P.half_C3.smul contDiff_id)

variable {x u : V3}

lemma half_derivative (hx : x ∈ S2) (hu : u ⬝ᵥ x = 0) :
    fderiv ℝ P.halfTrace x u = -(P.g x ⬝ᵥ u) := by
  have h := P.scalar_derivative hx hu
  rw [P.hessian hx hu,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_comm x,P.tangent hx,smul_zero,smul_eq_mul,dotProduct_comm u,halfTrace] at h
  rw [P.deriv_half hx hu]
  apply mul_left_cancel₀ (P.pos x).ne'
  linear_combination h / 2

lemma center_eq (hx : x ∈ S2) : P.center x = P.a := by
  apply constant (P.center_C3.differentiable (by norm_num)) _ hx
  intro y hy u hu
  erw [((P.smooth.differentiable (by norm_num) y).hasFDerivAt.add
    (P.half_C3.differentiable (by norm_num) y).hasFDerivAt).fderiv,
    add_apply,P.half_derivative hy hu,P.pair hu,add_neg_cancel]

lemma axis_eq (hx : x ∈ S2) : P.axis x = P.z := by
  apply constant (P.axis_C3.differentiable (by norm_num)) _ hx
  intro y hy u hu
  obtain ⟨c⟩ := Curve.exists_curve hy hu
  have hh := (c.derivative P.g_C4 (by norm_num)).sub
    ((c.derivative P.half_C3 (by norm_num)).smul c.deriv)
  rw [(c.derivative P.axis_C3 (by norm_num)).unique hh,c.zero,P.half_derivative hy hu,
    show fderiv ℝ P.g = P.H from rfl,P.hessian hy hu,neg_smul]
  abel

lemma affine (hx : x ∈ S2) : P.p x = P.a + P.z ⬝ᵥ x := by
  rw [← P.center_eq hx,← P.axis_eq hx,center,axis,sub_dotProduct,P.tangent hx,
    smul_dotProduct,show x ⬝ᵥ x = 1 from hx,smul_eq_mul]
  ring

lemma norm_identity : P.a^2 - P.z ⬝ᵥ P.z = 1 := by
  have hx := north_mem
  have hs : P.p north * P.d north - P.g north ⬝ᵥ P.g north + P.p north^2 = 1 :=
    P.scalar _ hx
  rw [a,z,center,axis,sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_smul,dotProduct_comm north (P.g north),
    P.tangent hx,show north ⬝ᵥ north = 1 from hx,halfTrace]
  simp only [smul_eq_mul]
  linear_combination hs

lemma positive : 0 < P.a := by
  rw [a,center,halfTrace]
  have h : 0 ≤ P.g north ⬝ᵥ P.g north := NullPenrose.SphereCalculus.dot_self_nonneg' _
  have hs : P.p north * P.d north - P.g north ⬝ᵥ P.g north + P.p north^2 = 1 :=
    P.scalar _ north_mem
  apply pos_of_mul_pos_right _ (P.pos north).le
  nlinarith [sq_nonneg (P.p north)]

lemma hyperbolic :
    ∃ v : V3, ∃ t : ℝ, v ⬝ᵥ v = 1 ∧ ∀ x ∈ S2, P.p x = Boost.fac v t x := by
  have h0 := P.norm_identity
  have ha := P.positive
  by_cases h : P.z = 0
  · rw [h,zero_dotProduct] at h0
    have he : P.a = 1 := by nlinarith
    refine ⟨north,0,north_mem,fun x hx => ?_⟩
    rw [P.affine hx,h,zero_dotProduct,he,add_zero,Boost.fac_zero north_mem hx]
  let r := Real.sqrt (P.z ⬝ᵥ P.z)
  have hsq : r^2 = P.z ⬝ᵥ P.z :=
    Real.sq_sqrt (NullPenrose.SphereCalculus.dot_self_nonneg' _)
  have hr : r ≠ 0 := fun he => h (dotProduct_self_eq_zero.mp (hsq.symm.trans (by rw [he];ring)))
  let v := r⁻¹ • P.z
  have hv : v ⬝ᵥ v = 1 := by
    dsimp only [v]
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← hsq]
    field_simp
  let t := arsinh r
  have hs : sinh t = r := sinh_arsinh _
  have hc : cosh t = P.a := by
    have hh := cosh_sq_sub_sinh_sq t
    rw [hs,hsq] at hh
    nlinarith [cosh_pos t]
  refine ⟨v,t,hv,fun x hx => ?_⟩
  rw [P.affine hx,Boost.fac_eq hv t hx,Boost.raw,hc,hs]
  dsimp only [v]
  rw [smul_dotProduct,smul_eq_mul,mul_inv_cancel_left₀ hr]

end Dilation

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
