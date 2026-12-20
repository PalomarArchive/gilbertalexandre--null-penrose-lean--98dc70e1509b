module

public import NullPenrose.Characteristic.MobiusLinear

/-!
# Classification of the smooth conformal sky maps

The reciprocal dilation agrees on the sphere with the time component
of a standard boost. Removing this boost leaves a round isometry.
Its orthogonal extension is constant by the first derivative formula.
This proof permits orientation reversal.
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

lemma fac_C6 (v : V3) (t : ℝ) : ContDiff ℝ 6 (Boost.fac v t) := by
  have h : ContDiff ℝ 6 (Boost.raw v t) :=
    contDiff_const.add (contDiff_const.mul (contDiff_dot contDiff_const contDiff_id))
  exact ((smooth_Fid (k := 6)).comp (contDiff_const.mul h)).div_const _

lemma act_C6 (v : V3) (t : ℝ) : ContDiff ℝ 6 (Boost.act v t) := by
  have h : ContDiff ℝ 6 (Boost.num v t) :=
    contDiff_id.add (((contDiff_const.mul (contDiff_dot contDiff_const contDiff_id)).add
      contDiff_const).smul contDiff_const)
  exact ((fac_C6 v t).inv (fun x => (Boost.fac_pos _ _ x).ne')).smul h

def boost {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) : Conformal where
  f := Boost.act v t
  k x := (Boost.fac v t x)⁻¹
  smooth := act_C6 v t
  scale := ((fac_C6 v t).inv (fun x => (Boost.fac_pos v t x).ne')).of_le (by norm_num)
  pos x := inv_pos.mpr (Boost.fac_pos v t x)
  maps _ hx := Boost.act_unit hv t hx
  law _ hx _ _ ha hb := by
    rw [inv_pow,← Boost.conformal hv t hx ha hb,
      inv_mul_cancel_left₀ (pow_ne_zero _ (Boost.fac_pos _ _ _).ne')]

/-- A spatial orthogonal transformation following a standard boost. -/
structure Lorentz where
  O : Endo
  ortho : ∀ a b, O a ⬝ᵥ O b = a ⬝ᵥ b
  v : V3
  unit : v ⬝ᵥ v = 1
  t : ℝ

namespace Conformal

variable (B : Conformal)

def compose (A : Conformal) : Conformal where
  f := B.f ∘ A.f
  k x := B.k (A.f x) * A.k x
  smooth := B.smooth.comp A.smooth
  scale := (B.scale.comp (A.smooth.of_le (by norm_num))).mul A.scale
  pos x := mul_pos (B.pos _) (A.pos x)
  maps := B.maps.comp A.maps
  law x hx a b ha hb := by
    have h {v : V3} (hv : v ⬝ᵥ x = 0) := map_tangent (A.smooth.of_le (by norm_num)) A.maps hx hv
    rw [fderiv_comp _ (B.smooth.differentiable (by norm_num) _)
      (A.smooth.differentiable (by norm_num) _),
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      B.law _ (A.maps hx) _ _ (h ha) (h hb),A.law _ hx _ _ ha hb,mul_pow,mul_assoc]

lemma isometric (h : ∀ x ∈ S2, B.k x = 1) {x : V3} (hx : x ∈ S2) :
    B.f x = B.U north x := by
  have hY {y : V3} (hy : y ∈ S2) : B.Y y = 0 := by
    have hb : B.b y = 0 := by
      apply ext_tangent hy (B.b_tan hy) (zero_dotProduct _)
      intro a ha
      have he := diff_on_sphere (B.scale.differentiable (by norm_num) y)
        (differentiableAt_const (c := (1:ℝ))) (fun {z} hz => h z hz) hy ha
      rw [B.b_pair ha,he,fderiv_const_apply,zero_apply,mul_zero,
        zero_dotProduct]
    rw [Y,h _ hy,hb,sub_self,zero_smul,add_zero]
  have he : B.U x = B.U north := by
    apply constant (B.U_C5.differentiable (by norm_num)) _ hx
    intro y hy a ha
    change B.D y a = 0
    apply ContinuousLinearMap.ext
    intro z
    rw [B.jet hy ha,hY hy,zero_dotProduct,zero_smul,map_zero,smul_zero,sub_zero,
      zero_apply]
  rw [← he,B.U_normal hx]

theorem classification :
    ∃ L : Lorentz, ∀ x ∈ S2, B.k x = (Boost.fac L.v L.t x)⁻¹ ∧
      B.f x = L.O (Boost.act L.v L.t x) := by
  obtain ⟨v,t,hv,hp⟩ := B.dilation.hyperbolic
  have hk (x : V3) (hx : x ∈ S2) : B.k x = (Boost.fac v t x)⁻¹ := by
    rw [← hp x hx]
    exact (inv_inv _).symm
  let A := B.compose (boost hv (-t))
  refine ⟨⟨A.U north,A.orthogonal north_mem,v,hv,t⟩,fun x hx => ⟨hk _ hx,?_⟩⟩
  have hi (y : V3) (hy : y ∈ S2) : A.k y = 1 := by
    change B.k (Boost.act v (-t) y) * (Boost.fac v (-t) y)⁻¹ = 1
    have ht := Boost.fac_inverse hv (-t) hy
    rw [neg_neg] at ht
    rw [hk _ (Boost.act_unit hv _ hy),ht,inv_inv,mul_inv_cancel₀ (Boost.fac_pos _ _ _).ne']
  have hh := A.isometric hi (Boost.act_unit hv t hx)
  change B.f (Boost.act v (-t) (Boost.act v t x)) = _ at hh
  rw [Boost.act_inverse hv t hx] at hh
  exact hh

end Conformal

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
