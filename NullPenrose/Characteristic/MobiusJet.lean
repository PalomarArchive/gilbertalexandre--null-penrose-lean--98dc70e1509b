module

public import NullPenrose.Characteristic.MobiusFrame

/-!
# The derivative of the orthogonal lift

Differentiating the orthogonality condition gives skew symmetry.
Commutation of mixed derivatives determines the antisymmetric part
in the other two indices. Together they determine the full derivative.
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

variable {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0)
include hx ha

lemma skew (u v : V3) :
    B.D x a u ⬝ᵥ B.U x v + B.U x u ⬝ᵥ B.D x a v = 0 := by
  obtain ⟨c⟩ := Curve.exists_curve hx ha
  have h := c.field (B.U_C5.differentiable (by norm_num) x)
  have he := (hasDerivAt_dot (h u) (h v)).unique
    ((hasDerivAt_const (0:ℝ) (u ⬝ᵥ v)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => B.orthogonal (c.unit t) u v))
  rw [c.zero] at he
  exact he

lemma normal_jet :
    B.D x a x = (B.k x - 1) • B.U x a := by
  obtain ⟨c⟩ := Curve.exists_curve hx ha
  have h := c.derivative B.U_C5 (by norm_num)
  have he := (h.clm_apply c.deriv).unique
    ((c.derivative B.smooth (by norm_num)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => B.U_normal (c.unit t)))
  change B.D x a (c.p 0) + B.U (c.p 0) a = B.d x a at he
  rw [c.zero,B.derivative ha] at he
  rw [sub_smul,one_smul]
  exact eq_sub_of_add_eq he

lemma second_relation {u : V3} (hu : u ⬝ᵥ x = 0) :
    fderiv ℝ B.d x a u - (u ⬝ᵥ a) • B.d x x =
    B.k x • (B.D x a u - (u ⬝ᵥ a) • B.U x x) +
      fderiv ℝ B.k x a • B.U x u := by
  obtain ⟨c⟩ := Curve.exists_curve hx ha
  have hp := c.projection hu
  have hd := (c.derivative B.d_C5 (by norm_num)).clm_apply hp
  have hh := (c.derivative B.scale (by norm_num)).smul
    ((c.derivative B.U_C5 (by norm_num)).clm_apply hp)
  have he := hd.unique (hh.congr_of_eventuallyEq
    (Eventually.of_forall fun t => B.derivative (tproj_tangent (c.unit t) u)))
  simpa only [c.zero,Screen.proj_eq hu,map_smul,map_neg,neg_smul,← sub_eq_add_neg,D] using he

lemma torsion {u : V3} (hu : u ⬝ᵥ x = 0) :
    B.D x a u - B.D x u a =
      (B.b x ⬝ᵥ u) • B.U x a - (B.b x ⬝ᵥ a) • B.U x u := by
  have he := B.second_relation hx ha hu
  have hf := B.second_relation hx hu ha
  have hs : fderiv ℝ B.d x a u = fderiv ℝ B.d x u a :=
    B.smooth.contDiffAt.isSymmSndFDerivAt (by norm_num) a u
  rw [hs,dotProduct_comm u a,hf,B.scale_derivative hu,B.scale_derivative ha] at he
  rw [← smul_smul,← smul_smul,← smul_add,← smul_add] at he
  have he' := congrArg (fun v : V3 => (B.k x)⁻¹ • v) he
  simp only [inv_smul_smul₀ (B.pos x).ne'] at he'
  linear_combination (norm := abel) -he'

lemma torsion_dot {u : V3} (hu : u ⬝ᵥ x = 0) (v : V3) :
    B.D x a u ⬝ᵥ B.U x v - B.D x u a ⬝ᵥ B.U x v =
      (B.b x ⬝ᵥ u) * (a ⬝ᵥ v) - (B.b x ⬝ᵥ a) * (u ⬝ᵥ v) := by
  rw [← sub_dotProduct,B.torsion hx ha hu,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,B.orthogonal hx,B.orthogonal hx]

lemma koszul {u v : V3} (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) :
    B.D x a u ⬝ᵥ B.U x v = (B.Y x ⬝ᵥ u) * (a ⬝ᵥ v) - (a ⬝ᵥ u) * (B.Y x ⬝ᵥ v) := by
  have h₁ := B.torsion_dot hx ha hu v
  have h₂ := B.torsion_dot hx hu hv a
  have h₃ := B.torsion_dot hx hv ha u
  have s₁ := B.skew hx ha u v
  have s₂ := B.skew hx hu v a
  have s₃ := B.skew hx hv a u
  rw [dotProduct_comm (B.U x u)] at s₁
  rw [dotProduct_comm (B.U x v)] at s₂
  rw [dotProduct_comm (B.U x a)] at s₃
  rw [dotProduct_comm v a,dotProduct_comm u a] at h₂
  rw [dotProduct_comm v u] at h₃
  rw [B.Y_tangent hu,B.Y_tangent hv]
  linarith only [h₁,h₂,h₃,s₁,s₂,s₃]

lemma jet_tangent {u : V3} (hu : u ⬝ᵥ x = 0) :
    B.D x a u = (B.Y x ⬝ᵥ u) • B.U x a - (a ⬝ᵥ u) • B.U x (B.Y x) := by
  apply ext_dot
  intro w
  obtain ⟨v,rfl⟩ := B.surj hx w
  have h := B.koszul hx ha hu (tproj_tangent hx v)
  have hn := B.skew hx ha u x
  rw [B.normal_jet hx ha,dotProduct_smul,smul_eq_mul,B.orthogonal hx,dotProduct_comm u a] at hn
  rw [tproj,map_sub,map_smul,dotProduct_sub,dotProduct_smul,dotProduct_sub,
    dotProduct_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    B.Y_normal hx,ha] at h
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,B.orthogonal hx,B.orthogonal hx,
    smul_eq_mul,smul_eq_mul]
  linear_combination h + (v ⬝ᵥ x) * hn

lemma jet (u : V3) :
    B.D x a u = (B.Y x ⬝ᵥ u) • B.U x a - (a ⬝ᵥ u) • B.U x (B.Y x) := by
  have h := B.jet_tangent hx ha (tproj_tangent hx u)
  simp only [tproj,map_sub,map_smul,B.normal_jet hx ha,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,B.Y_normal hx,ha,mul_zero,sub_zero,smul_smul] at h
  rw [sub_smul] at h
  linear_combination (norm := abel) h

end Conformal

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
