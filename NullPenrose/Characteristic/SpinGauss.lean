module

public import NullPenrose.Characteristic.SpinCurl

/-!
# The null Gauss equation for a sheared level

The lightlike shape operators are independent symmetric matrices. Both
enter the screen curvature. Their mixed trace will cancel the
corresponding contraction in the mixed curvature.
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

lemma turn_area {x : V3} (hx : x ∈ S2) {A : Endo} (h : PlaneMap x A) (a b : V3) :
    crossProduct x (A a) ⬝ᵥ A b = Screen.det x A * (crossProduct x a ⬝ᵥ b) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have F := axes_frame (θ,φ)
  rw [turn_bilinear F, turn_bilinear F, map_det F h, Matrix.det_fin_two]
  have he (c : V3) : A c =
      (c ⬝ᵥ axes (θ,φ) 0) • A (axes (θ,φ) 0) +
      (c ⬝ᵥ axes (θ,φ) 1) • A (axes (θ,φ) 1) := by
    conv_lhs => rw [F.decomp c, map_add, map_add, map_smul, map_smul, map_smul, h.normal,
      smul_zero, add_zero]
  rw [he a, he b]
  simp only [block, Matrix.of_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

namespace Data

variable (D : Data)

def basis (z : Base) (a : V3) : Event := horizontal (D.invE z a)
def intrinsic (z : Base) : ℝ := (1 - skyDiv D.H z) / D.volume z
def mixedTrace (z : Base) : ℝ := Screen.tr z.2 ((D.transShape z).comp (D.shape z))
def sectional (z : Base) (u v : V3) : ℝ :=
  (D.curvature z (D.basis z u) (D.basis z v) (horizontal v)).2.2 ⬝ᵥ u

lemma intrinsic_cont : Continuous D.intrinsic :=
  (continuous_const.sub (skyDiv_cont D.H_C1)).div D.volume_C2.continuous
    fun z => (D.volume_pos z).ne'

lemma basis_tan {z : Base} (hx : z.2 ∈ S2) (a : V3) : Tan z.2 (D.basis z a) :=
  (D.invE_plane hx).tangent _

section Physical

variable {z : Base} (hz : D.Tube z)
include hz

lemma basis_lift {a : V3} (ha : a ⬝ᵥ z.2 = 0) :
    D.lift (atH z) (D.basis z a) = horizontal a := by
  rw [D.lift_origin, basis, horizontal, horizontal]
  simp [D.frame_inv hz ha]

lemma inverse_turn (a : V3) {b : V3} (hb : b ⬝ᵥ z.2 = 0) :
    crossProduct z.2 a ⬝ᵥ D.invE z b =
      (crossProduct z.2 (D.frameE z a) ⬝ᵥ b) / D.volume z := by
  have h := turn_area hz.1 (D.frameE_plane hz.1) a (D.invE z b)
  rw [D.det_frameE hz, D.frame_inv hz hb] at h
  rw [h, mul_div_cancel_left₀ _ (D.volume_pos z).ne']

lemma volume_turn {u v : V3} (F : Frame u v z.2) :
    crossProduct z.2 (D.invE z u) ⬝ᵥ D.invE z v = 1 / D.volume z := by
  rw [D.inverse_turn hz _ F.hvx, D.frame_inv hz F.hux, turn_u F, F.hv]

lemma second_inv {u : V3} (hu : u ⬝ᵥ z.2 = 0) :
    D.second z (D.invE z u) = D.transShape z u := by
  rw [second, ContinuousLinearMap.comp_apply, D.frame_inv hz hu]

omit hz in
lemma V_inv (z : Base) (u : V3) : D.V z (D.invE z u) = D.shape z u := rfl

omit hz in
lemma mixedTrace_eq {z : Base} {u v : V3} (F : Frame u v z.2) :
    D.mixedTrace z =
      (D.shape z u ⬝ᵥ u) * (D.transShape z u ⬝ᵥ u) +
      (D.shape z u ⬝ᵥ v) * (D.transShape z v ⬝ᵥ u) +
      (D.shape z v ⬝ᵥ u) * (D.transShape z u ⬝ᵥ v) +
      (D.shape z v ⬝ᵥ v) * (D.transShape z v ⬝ᵥ v) := by
  have he := D.shape_plane (z := z) F.hxx
  rw [mixedTrace, Screen.tr_eq F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  conv_lhs =>
    rw [decompose F (he.tangent u), decompose F (he.tangent v)]
  simp only [map_add, map_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

theorem gauss {u v : V3} (F : Frame u v z.2) :
    D.sectional z u v = D.intrinsic z + D.theta z * D.p z - D.mixedTrace z := by
  rw [sectional, basis, basis, D.angular_curvature F ((D.invE_plane hz.1).tangent _)
    ((D.invE_plane hz.1).tangent _) F.hvx F.hux, D.volume_turn hz F, turn_v F, neg_dotProduct,
    F.hu, D.second_inv hz F.hvx, D.second_inv hz F.hux, D.V_inv, D.V_inv, D.mixedTrace_eq F,
    intrinsic, theta, p, Screen.tr_eq F, Screen.tr_eq F]
  ring

end Physical

end Data

end Horizon

end

end NullPenrose.ShearedFit
