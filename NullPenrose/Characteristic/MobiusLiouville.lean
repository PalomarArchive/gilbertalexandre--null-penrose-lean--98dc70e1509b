module

public import NullPenrose.Characteristic.MobiusJet

/-!
# Curvature of a conformal change of sky

Commutation of the two derivatives of the orthogonal frame yields
the Liouville equation without coordinate patches or orientation choices.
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

namespace Conformal

variable (B : Conformal)

variable {x a u : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : u ⬝ᵥ x = 0)
    (hau : u ⬝ᵥ a = 0)
include hx ha hu hau

lemma second (v : V3) :
    fderiv ℝ B.D x a u v =
      ((B.Y x ⬝ᵥ v) • B.D x a u + (fderiv ℝ B.Y x a ⬝ᵥ v) • B.U x u) -
        (u ⬝ᵥ v) • (B.D x a (B.Y x) + B.U x (fderiv ℝ B.Y x a)) := by
  obtain ⟨c⟩ := Curve.exists_curve hx ha
  have hp := c.projection hu
  have hd := c.derivative B.D_C4 (by norm_num)
  have hU := c.derivative B.U_C5 (by norm_num)
  have hY := c.derivative B.Y_C4 (by norm_num)
  have hv := hasDerivAt_const (0:ℝ) v
  have hh := ((hasDerivAt_dot hY hv).smul (hU.clm_apply hp)).sub
    ((hasDerivAt_dot hp hv).smul (hU.clm_apply hY))
  have he := ((hd.clm_apply hp).clm_apply hv).unique (hh.congr_of_eventuallyEq
    (Eventually.of_forall fun t => B.jet (c.unit t) (tproj_tangent (c.unit t) u) v))
  simp only [c.zero,Screen.proj_eq hu,hau,neg_zero,zero_smul,map_zero,add_zero,
    dotProduct_zero,zero_dotProduct] at he
  exact he

omit hu hau in
lemma Y_derivative (h : a ⬝ᵥ a = 1) :
    fderiv ℝ B.Y x a ⬝ᵥ a = fderiv ℝ B.b x a ⬝ᵥ a + (B.k x - 1) := by
  obtain ⟨c⟩ := Curve.exists_curve hx ha
  have hd := (c.derivative B.b_C4 (by norm_num)).add
    (((c.derivative B.scale (by norm_num)).sub_const 1).smul c.deriv)
  rw [(c.derivative B.Y_C4 (by norm_num)).unique hd,c.zero,add_dotProduct,add_dotProduct,
    smul_dotProduct,smul_dotProduct,h,dotProduct_comm x a,ha,smul_zero,smul_eq_mul,
    mul_one,add_zero]

omit hx ha hu hau in
lemma trace_identity (F : Frame a u x) :
    fderiv ℝ B.b x a ⬝ᵥ a + fderiv ℝ B.b x u ⬝ᵥ u = 1 - B.k x ^ 2 := by
  have h := congrArg (fun M : Endo => M a ⬝ᵥ B.U x u)
    (show fderiv ℝ B.D x a u = fderiv ℝ B.D x u a from
      B.U_C5.contDiffAt.isSymmSndFDerivAt (by norm_num) a u)
  have h₁ : u ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans F.huv
  simp only [B.second F.hxx F.hux F.hvx h₁,B.second F.hxx F.hvx F.hux F.huv,
    B.jet F.hxx F.hux,B.jet F.hxx F.hvx,sub_dotProduct,add_dotProduct,smul_dotProduct,
    smul_eq_mul,B.orthogonal F.hxx,F.hu,F.hv,F.huv,h₁,mul_zero,zero_mul,zero_sub,
    B.Y_derivative F.hxx F.hux F.hu,B.Y_derivative F.hxx F.hvx F.hv,
    dotProduct_comm u (B.Y x)] at h
  have h₂ := F.dot_eq (B.Y x) (B.Y x)
  rw [B.Y_normal F.hxx] at h₂
  linarith only [h,h₂]

omit hx ha hu hau in
theorem liouville (hx : x ∈ S2) : Screen.tr x (fderiv ℝ B.b x) = 1 - B.k x ^ 2 := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  rw [Screen.tr_eq F,B.trace_identity F]

end Conformal

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
