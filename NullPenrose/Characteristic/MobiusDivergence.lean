module

public import NullPenrose.Characteristic.MobiusLiouville

/-!
# Divergence of a pulled-back covector on the sky

An angular variation of the scale contributes a first-order term.
The trace of the derivative of the orthogonal lift cancels it in
dimension two.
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

variable {x u v : V3}

lemma mapped_frame (F : Frame u v x) :
    ∃ r : ℝ, r^2 = 1 ∧ Frame (B.U x u) (r • B.U x v) (B.f x) := by
  have H : Frame (B.U x u) (B.U x v) (B.U x u ⨯₃ B.U x v) :=
    ⟨(B.orthogonal F.hxx _ _).trans F.hu,(B.orthogonal F.hxx _ _).trans F.hv,
      (B.orthogonal F.hxx _ _).trans F.huv,rfl⟩
  have hx := H.decomp (B.f x)
  have hn := H.dot_eq (B.f x) (B.f x)
  simp only [dotProduct_comm (B.f x) (B.U x u),dotProduct_comm (B.f x) (B.U x v),
    B.tangent F.hxx F.hux,B.tangent F.hxx F.hvx,zero_smul,zero_add,zero_mul] at hx hn
  let r := B.f x ⬝ᵥ B.U x u ⨯₃ B.U x v
  have hr : r^2 = 1 := (sq r).trans (hn.symm.trans (B.maps F.hxx))
  refine ⟨r,hr,H.hu,?_,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,H.hv,mul_one,← sq,hr]
  · rw [dotProduct_smul,H.huv,smul_zero]
  · rw [map_smul]
    exact hx.symm

lemma mapped_trace (F : Frame u v x) (A : Endo) :
    Screen.tr (B.f x) A = A (B.U x u) ⬝ᵥ B.U x u + A (B.U x v) ⬝ᵥ B.U x v := by
  obtain ⟨r,hr,H⟩ := B.mapped_frame F
  rw [Screen.tr_eq H,map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,hr,one_mul]

lemma mapped_pair (F : Frame u v x) {p : V3} (hp : p ⬝ᵥ B.f x = 0) :
    p ⬝ᵥ B.U x (B.Y x) =
      (B.Y x ⬝ᵥ u) * (p ⬝ᵥ B.U x u) + (B.Y x ⬝ᵥ v) * (p ⬝ᵥ B.U x v) := by
  conv_lhs => rw [F.decomp (B.Y x),map_add,map_add,map_smul,map_smul,map_smul,B.U_normal F.hxx,
    dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,hp,
    smul_zero,add_zero]
  rfl

structure Pulls (z w : V3 → V3) : Prop where
  old : ContDiff ℝ 1 z
  new : ContDiff ℝ 1 w
  source : ∀ x ∈ S2, z x ⬝ᵥ x = 0
  target : ∀ x ∈ S2, w x ⬝ᵥ x = 0
  pair : ∀ x ∈ S2, ∀ a, a ⬝ᵥ x = 0 → w x ⬝ᵥ a = z (B.f x) ⬝ᵥ B.d x a

namespace Pulls

variable {B} {z w : V3 → V3} (h : B.Pulls z w)
include h

lemma diff (hx : x ∈ S2) (hu : u ⬝ᵥ x = 0) (huu : u ⬝ᵥ u = 1) :
    fderiv ℝ w x u ⬝ᵥ u =
      B.k x ^ 2 * (fderiv ℝ z (B.f x) (B.U x u) ⬝ᵥ B.U x u) +
      B.k x * (2 * (B.Y x ⬝ᵥ u) * (z (B.f x) ⬝ᵥ B.U x u) -
        z (B.f x) ⬝ᵥ B.U x (B.Y x)) := by
  obtain ⟨c⟩ := Curve.exists_curve hx hu
  have hp := c.projection hu
  have hz := ((h.old.differentiable (by norm_num)) (B.f x)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (c.derivative B.smooth (by norm_num)) (by rw [c.zero])
  have he := (hasDerivAt_dot (c.derivative h.new (by norm_num)) hp).unique
    ((hasDerivAt_dot hz ((c.derivative B.scale (by norm_num)).smul
      ((c.derivative B.U_C5 (by norm_num)).clm_apply hp))).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by
        dsimp only [Function.comp_apply,Pi.smul_apply']
        rw [h.pair _ (c.unit t) _ (tproj_tangent (c.unit t) u),
          B.derivative (tproj_tangent (c.unit t) u)]))
  simp only [c.zero,Screen.proj_eq hu,huu,Function.comp_apply,Pi.smul_apply',
    show fderiv ℝ B.f = B.d from rfl,show fderiv ℝ B.U = B.D from rfl,B.derivative hu,B.jet hx hu,
    B.scale_derivative hu,← B.Y_tangent hu,map_smul,B.U_normal hx,dotProduct_add,
    dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul,h.target _ hx,
    h.source _ (B.maps hx)] at he
  linear_combination he

theorem trace (hx : x ∈ S2) :
    Screen.tr x (fderiv ℝ w x) = B.k x ^ 2 * Screen.tr (B.f x) (fderiv ℝ z (B.f x)) := by
  obtain ⟨a,b,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  rw [Screen.tr_eq F,B.mapped_trace F,h.diff hx F.hux F.hu,h.diff hx F.hvx F.hv,
    B.mapped_pair F (h.source _ (B.maps hx))]
  ring

lemma square (hx : x ∈ S2) :
    w x ⬝ᵥ w x = B.k x ^ 2 * (z (B.f x) ⬝ᵥ z (B.f x)) := by
  obtain ⟨a,b,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  obtain ⟨r,hr,H⟩ := B.mapped_frame F
  have hs := H.dot_eq (z (B.f x)) (z (B.f x))
  rw [dotProduct_smul,h.source _ (B.maps hx),smul_eq_mul] at hs
  rw [F.dot_eq,h.target _ hx,h.pair _ hx _ F.hux,h.pair _ hx _ F.hvx,
    B.derivative F.hux,B.derivative F.hvx,dotProduct_smul,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,hs]
  linear_combination -(B.k x * (z (B.f x) ⬝ᵥ B.U x b)) ^ 2 * hr

end Pulls

lemma gradient {g : V3 → ℝ} (hg : ContDiff ℝ 2 g) :
    B.Pulls (tgrad g) (tgrad (g ∘ B.f)) where
  old := tg_smooth hg (by norm_num)
  new := tg_smooth (hg.comp (B.smooth.of_le (by norm_num))) (by norm_num)
  source := tgrad_tan _
  target := tgrad_tan _
  pair x hx a ha := by
    have hd : B.d x a ⬝ᵥ B.f x = 0 := by
      rw [B.derivative ha,smul_dotProduct,B.tangent hx ha,smul_zero]
    rw [tgrad_dot_tan ha,tgrad_dot_tan hd,fderiv_comp _ (hg.differentiable (by norm_num) _)
      (B.smooth.differentiable (by norm_num) _)]
    rfl

end Conformal

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
