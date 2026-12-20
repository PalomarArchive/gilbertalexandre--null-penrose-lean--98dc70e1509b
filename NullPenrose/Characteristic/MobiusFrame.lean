module

public import NullPenrose.Characteristic.MobiusPrelude

/-!
# The orthogonal differential of a conformal sky map

Dividing out the dilation and adjoining the unit normal gives a map
into the orthogonal group. We allow either orientation.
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

structure Conformal where
  f : V3 → V3
  k : V3 → ℝ
  smooth : ContDiff ℝ 6 f
  scale : ContDiff ℝ 5 k
  pos : ∀ x, 0 < k x
  maps : MapsTo f S2 S2
  law : ∀ x ∈ S2, ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
    fderiv ℝ f x u ⬝ᵥ fderiv ℝ f x v = k x ^ 2 * (u ⬝ᵥ v)

namespace Conformal

variable (B : Conformal)

def d := fderiv ℝ B.f

def U (x : V3) : Endo :=
  (B.k x)⁻¹ • (B.d x).comp (tangentMap x) + (dotCLM x).smulRight (B.f x)

def b := tgrad (fun x => Real.log (B.k x))

def Y (x : V3) := B.b x + (B.k x - 1) • x

def D := fderiv ℝ B.U

lemma U_apply (x a : V3) : B.U x a =
    (B.k x)⁻¹ • B.d x (tproj x a) + (a ⬝ᵥ x) • B.f x := by
  simp only [U,add_apply,smul_apply,ContinuousLinearMap.comp_apply,tangentMap_apply]
  rfl

lemma d_C5 : ContDiff ℝ 5 B.d := B.smooth.fderiv_right (by norm_num)

lemma U_C5 : ContDiff ℝ 5 B.U := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  simp only [B.U_apply]
  exact ((B.scale.inv (fun x => (B.pos x).ne')).smul (B.d_C5.clm_apply
    (contDiff_tproj contDiff_id contDiff_const))).add
      ((contDiff_dot contDiff_const contDiff_id).smul (B.smooth.of_le (by norm_num)))

lemma log_C5 : ContDiff ℝ 5 (fun x => Real.log (B.k x)) :=
  B.scale.log (fun x => (B.pos x).ne')

lemma b_C4 : ContDiff ℝ 4 B.b := tg_smooth B.log_C5 (by norm_num)

lemma Y_C4 : ContDiff ℝ 4 B.Y :=
  B.b_C4.add (((B.scale.of_le (by norm_num)).sub contDiff_const).smul contDiff_id)

lemma D_C4 : ContDiff ℝ 4 B.D := B.U_C5.fderiv_right (by norm_num)

variable {x : V3}

lemma b_pair {a : V3} (ha : a ⬝ᵥ x = 0) :
    B.b x ⬝ᵥ a = (B.k x)⁻¹ * fderiv ℝ B.k x a := by
  rw [b,tgrad_dot_tan ha,((B.scale.differentiable (by norm_num) x).hasFDerivAt.log
    (B.pos x).ne').fderiv,smul_apply,smul_eq_mul]

lemma scale_derivative {a : V3} (ha : a ⬝ᵥ x = 0) :
    fderiv ℝ B.k x a = B.k x * (B.b x ⬝ᵥ a) := by
  rw [B.b_pair ha,mul_inv_cancel_left₀ (B.pos x).ne']

lemma Y_tangent {a : V3} (ha : a ⬝ᵥ x = 0) : B.Y x ⬝ᵥ a = B.b x ⬝ᵥ a := by
  rw [Y,add_dotProduct,smul_dotProduct,dotProduct_comm x a,ha,smul_zero,add_zero]

lemma U_tangent {a : V3} (ha : a ⬝ᵥ x = 0) : B.U x a = (B.k x)⁻¹ • B.d x a := by
  rw [B.U_apply,Screen.proj_eq ha,ha,zero_smul,add_zero]

lemma derivative {a : V3} (ha : a ⬝ᵥ x = 0) : B.d x a = B.k x • B.U x a := by
  rw [B.U_tangent ha,smul_inv_smul₀ (B.pos x).ne']

variable (hx : x ∈ S2)
include hx

lemma b_tan : B.b x ⬝ᵥ x = 0 := tgrad_tan _ _ hx

lemma Y_normal : B.Y x ⬝ᵥ x = B.k x - 1 := by
  rw [Y,add_dotProduct,B.b_tan hx,smul_dotProduct,show x ⬝ᵥ x = 1 from hx,smul_eq_mul,
    mul_one,zero_add]

lemma U_normal : B.U x x = B.f x := by
  rw [B.U_apply]
  simp [tproj,show x ⬝ᵥ x = 1 from hx]

lemma tangent {a : V3} (ha : a ⬝ᵥ x = 0) : B.U x a ⬝ᵥ B.f x = 0 := by
  rw [B.U_tangent ha,smul_dotProduct]
  exact smul_eq_zero_of_right _
    (map_tangent (B.smooth.of_le (by norm_num)) B.maps hx ha)

lemma isometry {a c : V3} (ha : a ⬝ᵥ x = 0) (hc : c ⬝ᵥ x = 0) :
    B.U x a ⬝ᵥ B.U x c = a ⬝ᵥ c := by
  rw [B.U_tangent ha,B.U_tangent hc,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    d,B.law x hx _ _ ha hc]
  field_simp [(B.pos x).ne']

lemma orthogonal (a c : V3) : B.U x a ⬝ᵥ B.U x c = a ⬝ᵥ c := by
  have h (v : V3) : B.U x v = B.U x (tproj x v) + (v ⬝ᵥ x) • B.f x := by
    simp [tproj,B.U_normal hx]
  rw [h a,h c,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,B.isometry hx (tproj_tangent hx _) (tproj_tangent hx _),
    B.tangent hx (tproj_tangent hx _),dotProduct_comm (B.f x) (B.U x (tproj x c)),
    B.tangent hx (tproj_tangent hx _),show B.f x ⬝ᵥ B.f x = 1 from B.maps hx]
  simp only [tproj,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    show x ⬝ᵥ x = 1 from hx,dotProduct_comm x c]
  ring

lemma surj : Surjective (B.U x) := by
  apply LinearMap.surjective_of_injective (f := (B.U x).toLinearMap)
  intro u v h
  apply ext_dot
  intro a
  rw [← B.orthogonal hx u a,← B.orthogonal hx v a,show B.U x u = B.U x v from h]

end Conformal

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
