module

public import NullPenrose.Characteristic.MobiusTransition

/-!
# Radius and end normalization under a conformal change of sky

The derivative of the affine clock at the endpoint scales inversely
to the radius. Thus the normalized outgoing null vector is invariant.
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

namespace Relates

variable {G : Geometry} {A B : Sky G} {C : Conformal}
    (h : Relates A B C.f) {x a : V3} (hx : x ∈ S2)
include h hx

lemma radius : B.R x = C.k x * A.R (C.f x) := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  have he := h.metric hx F.hux F.hux
  rw [C.law _ hx _ _ F.hux F.hux,F.hu,mul_one,mul_one,mul_comm,← mul_pow] at he
  exact (sq_eq_sq₀ (B.R_pos _).le (mul_pos (C.pos _) (A.R_pos _)).le).mp he.symm

lemma rate_pair (ha : a ⬝ᵥ x = 0) :
    radial B.q (B.T x,x) a ⬝ᵥ a =
      radial A.q (A.T (C.f x),C.f x) (C.U x a) ⬝ᵥ C.U x a * C.k x ^ 2 := by
  rw [← B.rate_angular hx,← h.cut hx,← h.vector hx ha,
    A.rate_angular (h.maps hx),show fderiv ℝ C.f = C.d from rfl,C.derivative ha,
    map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

lemma slope : B.slope x = C.k x * A.slope (C.f x) := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  rw [Sky.slope,Sky.slope,Screen.tr_eq F,C.mapped_trace F,h.rate_pair hx F.hux,
    h.rate_pair hx F.hvx,h.radius hx]
  field_simp [(C.pos x).ne']

lemma lapse : B.lapse x = (C.k x)⁻¹ * A.lapse (C.f x) := by
  rw [B.lapse_eq hx,A.lapse_eq (h.maps hx),h.slope hx,mul_inv]

lemma scaled : B.scaled x = A.scaled (C.f x) := by
  rw [Sky.scaled,Sky.scaled,h.radius hx,h.lapse hx]
  field_simp [(C.pos x).ne']

lemma derivative (ha : a ⬝ᵥ x = 0) :
    fderiv ℝ B.scaled x a = fderiv ℝ A.scaled (C.f x) (C.d x a) := by
  have hC := C.smooth.differentiable (by norm_num) x
  have hn (D : Sky G) : ContDiff ℝ 5 D.scaled := D.R_C5.mul D.lapse_C5
  have ha' := (hn A).differentiable (by norm_num) (C.f x)
  have he := diff_on_sphere ((hn B).differentiable (by norm_num) x) (ha'.comp x hC)
    (fun _ hy => h.scaled hy) hx ha
  rw [fderiv_comp _ ha' hC] at he
  exact he

lemma outgoing : B.outgoing x = (C.k x)⁻¹ • A.outgoing (C.f x) := by
  rw [Sky.outgoing,Sky.outgoing,h.lapse hx,mul_smul]

lemma normal : B.normal x = C.k x • A.normal (C.f x) := by
  have hy := h.maps hx
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  have ht : Tan (B.cut x).2.2 (C.k x • A.normal (C.f x)) := by
    rw [← h.cut hx,Tan,Prod.smul_snd,Prod.smul_snd,smul_dotProduct]
    exact smul_eq_zero_of_right _ (A.normal_tan hy)
  have ho {b : V3} (hb : b ⬝ᵥ x = 0) :
      G.M.g (B.cut x) (C.k x • A.normal (C.f x)) (B.unitVector x b) = 0 := by
    rw [Sky.unitVector,← h.cut hx,← h.vector hx hb,map_smul,map_smul,smul_apply,
      A.normal_orthogonal hy (h.tangent hx hb),smul_zero,smul_zero]
  symm
  apply normal_unique (B.cutFrame_valid F) ht _ _ (ho F.hux) (ho F.hvx)
  · rw [← h.cut hx,map_smul,map_smul,smul_apply,A.normal_null hy,smul_zero,smul_zero]
  · change G.M.g (B.cut x) _ (B.outgoing x) = -1
    rw [← h.cut hx,h.outgoing hx,map_smul,map_smul,smul_apply,A.normal_pair hy,
      smul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ (C.pos x).ne']

lemma unscaled : B.unscaled x = A.unscaled (C.f x) := by
  have h₁ (D : Sky G) (y : V3) : D.unscaled y = D.lapse y • D.normal y := by
    rw [Sky.normal,smul_inv_smul₀ (D.lapse_pos y).ne']
  rw [h₁ B,h₁ A,h.lapse hx,h.normal hx,smul_smul]
  field_simp [(C.pos x).ne']

lemma Z (ha : a ⬝ᵥ x = 0) :
    B.Z x ⬝ᵥ a = A.Z (C.f x) ⬝ᵥ C.d x a := by
  rw [show C.d = fderiv ℝ C.f from rfl,B.scaled_connection hx ha,A.scaled_connection (h.maps hx) (h.tangent hx ha),
    h.scaled hx,h.derivative hx ha,h.unscaled hx,h.cut hx,show C.d = fderiv ℝ C.f from rfl,
    h.vector hx ha]

omit hx in
theorem pulls : C.Pulls A.Z B.Z :=
  ⟨A.Z_C1,B.Z_C1,fun _ hy => A.Z_tan hy,fun _ hy => B.Z_tan hy,
    fun _ hy _ ha => h.Z hy ha⟩

end Relates

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
