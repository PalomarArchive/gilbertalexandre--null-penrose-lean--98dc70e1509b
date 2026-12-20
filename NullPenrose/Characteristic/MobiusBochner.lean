module

public import NullPenrose.Characteristic.MobiusHessian

/-!
# Spherical Bochner identity

The divergence of the Hessian applied to the gradient contributes
the Gauss curvature term of the unit sphere. We keep the two
normal-derivative corrections until their cancellation is explicit.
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

namespace Dilation

variable (P : Dilation)

def A (x : V3) := P.H x (P.g x)

def J (x : V3) := tproj x (P.A x)

lemma A_C3 : ContDiff ℝ 3 P.A := P.H_C3.clm_apply (P.g_C4.of_le (by norm_num))

lemma J_C3 : ContDiff ℝ 3 P.J := contDiff_tproj contDiff_id P.A_C3

variable {x u v : V3}

lemma A_normal (hx : x ∈ S2) : P.A x ⬝ᵥ x = -P.w x :=
  P.normal hx (P.tangent hx)

lemma A_derivative (x u : V3) :
    fderiv ℝ P.A x u =
    fderiv ℝ P.H x (P.g x) u + P.H x (P.H x u) := by
  have h := ((P.H_C3.differentiable (by norm_num) x).hasFDerivAt.clm_apply
    (P.g_C4.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have hs : fderiv ℝ P.H x u (P.g x) = fderiv ℝ P.H x (P.g x) u :=
    P.g_C4.contDiffAt.isSymmSndFDerivAt (by norm_num) u (P.g x)
  erw [h]
  change P.H x (P.H x u) + fderiv ℝ P.H x u (P.g x) = _
  rw [hs,add_comm]

lemma J_derivative (hx : x ∈ S2) (hu : u ⬝ᵥ x = 0) (huu : u ⬝ᵥ u = 1) :
    fderiv ℝ P.J x u ⬝ᵥ u =
    fderiv ℝ P.H x (P.g x) u ⬝ᵥ u + P.H x (P.H x u) ⬝ᵥ u + P.w x := by
  obtain ⟨c⟩ := Curve.exists_curve hx hu
  have hA := c.derivative P.A_C3 (by norm_num)
  have hd := hA.sub ((hasDerivAt_dot hA c.deriv).smul c.deriv)
  rw [(c.derivative P.J_C3 (by norm_num)).unique hd,c.zero,sub_dotProduct,add_dotProduct,
    smul_dotProduct,smul_dotProduct,dotProduct_comm x u,hu,huu,P.A_normal hx,
    smul_zero,smul_eq_mul,P.A_derivative,add_dotProduct]
  ring

lemma trace_derivative (F : Frame u v x) :
    fderiv ℝ P.d x (P.g x) =
      fderiv ℝ P.H x (P.g x) u ⬝ᵥ u + fderiv ℝ P.H x (P.g x) v ⬝ᵥ v +
      P.w x - P.H x x ⬝ᵥ P.g x := by
  have hd := ((P.d_C3.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x (P.g x)) (gc_zero _ _).symm).unique
      (hasDerivAt_divA_gc (P.g_C4.of_le (by norm_num)) x (P.g x))
  rw [hd,ddivA,show fderiv ℝ P.g = P.H from rfl,F.trace_eq,add_dotProduct,
    P.normal F.hxx (P.tangent F.hxx),w]
  ring

def hessianSq (x u v : V3) :=
  (P.H x u ⬝ᵥ u)^2 + 2 * (P.H x u ⬝ᵥ v)^2 + (P.H x v ⬝ᵥ v)^2

lemma second_trace (F : Frame u v x) :
    P.H x (P.H x u) ⬝ᵥ u + P.H x (P.H x v) ⬝ᵥ v =
      P.hessianSq x u v - P.H x x ⬝ᵥ P.g x := by
  conv_lhs => rw [F.decomp (P.H x u),F.decomp (P.H x v)]
  conv_rhs => rw [F.dot_eq (P.H x x) (P.g x)]
  simp only [hessianSq,map_add,map_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,
    P.normal F.hxx F.hux,P.normal F.hxx F.hvx,P.tangent F.hxx,
    P.symmetric F.hxx F.hvx F.hux]
  ring

theorem bochner (F : Frame u v x) :
    divA P.J x = fderiv ℝ P.d x (P.g x) + P.w x + P.hessianSq x u v := by
  rw [F.divA_eq,P.J_derivative F.hxx F.hux F.hu,P.J_derivative F.hxx F.hvx F.hv,
    P.trace_derivative F]
  linear_combination P.second_trace F

end Dilation

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
