module

public import NullPenrose.Characteristic.MobiusBochner

/-!
# A positive divergence identity for the reciprocal dilation

Contract the trace-free Hessian with the gradient and divide by
the dilation variable. The differentiated scalar equation cancels
the first-order terms. Stokes forces the trace-free Hessian to vanish.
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

def halfTrace (x : V3) := P.d x / 2

def traceFree (x : V3) := P.J x - P.halfTrace x • P.g x

def field (x : V3) := (P.p x)⁻¹ • P.traceFree x

lemma half_C3 : ContDiff ℝ 3 P.halfTrace := P.d_C3.div_const 2

lemma traceFree_C3 : ContDiff ℝ 3 P.traceFree :=
  P.J_C3.sub (P.half_C3.smul (P.g_C4.of_le (by norm_num)))

lemma field_C3 : ContDiff ℝ 3 P.field :=
  ((P.smooth.inv (fun x => (P.pos x).ne')).of_le (by norm_num)).smul P.traceFree_C3

variable {x u v : V3}

lemma traceFree_tan (hx : x ∈ S2) : P.traceFree x ⬝ᵥ x = 0 := by
  rw [traceFree,J,sub_dotProduct,tproj_tangent hx,smul_dotProduct,P.tangent hx,
    smul_zero,sub_zero]

lemma field_tan (hx : x ∈ S2) : P.field x ⬝ᵥ x = 0 := by
  rw [field,smul_dotProduct,P.traceFree_tan hx,smul_zero]

lemma free_pair (hx : x ∈ S2) :
    P.g x ⬝ᵥ P.traceFree x = P.H x (P.g x) ⬝ᵥ P.g x - P.halfTrace x * P.w x := by
  rw [traceFree,dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm _ (P.J x),J,
    tproj_dot_tan (P.tangent hx)]
  rfl

lemma deriv_half (hx : x ∈ S2) (hu : u ⬝ᵥ x = 0) :
    fderiv ℝ P.halfTrace x u = fderiv ℝ P.d x u / 2 := by
  obtain ⟨c⟩ := Curve.exists_curve hx hu
  exact (c.derivative P.half_C3 (by norm_num)).unique
    ((c.derivative P.d_C3 (by norm_num)).div_const 2)

lemma free_div (F : Frame u v x) :
    divA P.traceFree x = fderiv ℝ P.d x (P.g x) / 2 + P.w x +
      P.hessianSq x u v - (P.d x) ^ 2 / 2 := by
  unfold traceFree
  rw [div_sub (Y := fun y => P.halfTrace y • P.g y) (P.J_C3.of_le (by norm_num))
      (P.half_C3.smul (P.g_C4.of_le (by norm_num)) |>.of_le (by norm_num)) F.hxx,
    P.bochner F,div_product (P.half_C3.of_le (by norm_num)) (P.g_C4.of_le (by norm_num))
      (fun _ h => P.tangent h) F.hxx,show divA P.g = P.d by rfl]
  have hd := P.deriv_half F.hxx (P.tangent F.hxx)
  rw [hd,halfTrace]
  ring

lemma field_div (F : Frame u v x) :
    P.p x * divA P.field x = P.hessianSq x u v - (P.d x) ^ 2 / 2 := by
  have h := div_product (P.smooth.of_le (by norm_num)) (P.field_C3.of_le (by norm_num))
    (fun _ hx => P.field_tan hx) F.hxx
  have he : (fun y => P.p y • P.field y) = P.traceFree :=
    funext fun y => smul_inv_smul₀ (P.pos y).ne' _
  rw [he,P.free_div F,← P.pair (P.field_tan F.hxx),field,dotProduct_smul,smul_eq_mul,
    P.free_pair F.hxx,halfTrace] at h
  have hd := P.scalar_derivative F.hxx (P.tangent F.hxx)
  change P.p x * _ + P.w x * _ - _ + 2 * P.p x * P.w x = 0 at hd
  apply mul_left_cancel₀ (P.pos x).ne'
  linear_combination (norm := (field_simp [(P.pos x).ne']; ring))
    -(P.p x) * h + hd / 2

lemma field_sq (F : Frame u v x) :
    2 * P.p x * divA P.field x =
      (P.H x u ⬝ᵥ u - P.H x v ⬝ᵥ v)^2 + 4 * (P.H x u ⬝ᵥ v)^2 := by
  rw [mul_assoc,P.field_div F,P.tr F,hessianSq]
  ring

lemma field_nonneg (hx : x ∈ S2) : 0 ≤ divA P.field x := by
  obtain ⟨a,b,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0:ℝ) < 2) (P.pos x))
  rw [P.field_sq F]
  positivity

lemma field_zero (hx : x ∈ S2) : divA P.field x = 0 := by
  have hf : ContDiff ℝ 1 P.field := P.field_C3.of_le (by norm_num)
  have hn (θ φ : ℝ) : 0 ≤ divS P.field θ φ :=
    (divS_eq_divA _ _ _).symm ▸ P.field_nonneg (nVec_dot_self θ φ)
  obtain ⟨ω,hω,rfl⟩ := NullPenrose.ShearedComplete.exists_skyDomain_nVec hx
  rw [← divS_eq_divA]
  exact NullPenrose.Characteristic.sky_zero (continuous_divS hf) hn
    (integral_divS_skyProb hf (fun _ h => P.field_tan h)) ω hω

lemma frame_entries (F : Frame u v x) :
    P.H x u ⬝ᵥ u = P.halfTrace x ∧ P.H x v ⬝ᵥ v = P.halfTrace x ∧
      P.H x u ⬝ᵥ v = 0 ∧ P.H x v ⬝ᵥ u = 0 := by
  have h := P.field_sq F
  rw [P.field_zero F.hxx,mul_zero] at h
  have h₁ : P.H x u ⬝ᵥ u = P.H x v ⬝ᵥ v := by
    nlinarith [sq_nonneg (P.H x u ⬝ᵥ v),sq_nonneg (P.H x u ⬝ᵥ u - P.H x v ⬝ᵥ v)]
  have h₂ : P.H x u ⬝ᵥ v = 0 := by
    rw [h₁] at h
    nlinarith
  rw [halfTrace,P.tr F,P.symmetric F.hxx F.hvx F.hux,h₁,h₂]
  constructor <;> simp

lemma hessian (hx : x ∈ S2) {a : V3} (ha : a ⬝ᵥ x = 0) :
    P.H x a = P.halfTrace x • a - (P.g x ⬝ᵥ a) • x := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := P.frame_entries F
  have h (b : V3) : P.H x a ⬝ᵥ b =
      (a ⬝ᵥ u) * (P.H x u ⬝ᵥ b) + (a ⬝ᵥ v) * (P.H x v ⬝ᵥ b) := by
    conv_lhs => rw [F.decomp a,ha,zero_smul,add_zero,map_add,map_smul,map_smul,
      add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  conv_lhs => rw [F.decomp (P.H x a),h u,h v,P.normal hx ha,h₁,h₂,h₃,h₄]
  conv_rhs => lhs; rw [F.decomp a,ha,zero_smul,add_zero]
  simp only [mul_zero,zero_add,add_zero,smul_add,smul_smul,neg_smul,← sub_eq_add_neg,
    mul_comm (P.halfTrace x)]

end Dilation

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
