module

public import NullPenrose.Characteristic.MobiusExpansion

/-!
# Covariance of the conjugate null expansion

The correction from differentiating the rescaling of the normal
drops out because the normal annihilates tangent vectors of the cut.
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

lemma normal_derivative (ha : a ⬝ᵥ x = 0) :
    fderiv ℝ B.normal x a =
      C.k x • fderiv ℝ A.normal (C.f x) (C.d x a) +
        fderiv ℝ C.k x a • A.normal (C.f x) := by
  obtain ⟨c⟩ := Curve.exists_curve hx ha
  have hn := (A.normal_C1.differentiable one_ne_zero (C.f x)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (c.derivative C.smooth (by norm_num)) (by rw [c.zero])
  have hd := (c.derivative B.normal_C1 one_ne_zero).unique
    (((c.derivative C.scale (by norm_num)).smul hn).congr_of_eventuallyEq
      (Eventually.of_forall fun t => h.normal (c.unit t)))
  rw [Function.comp_apply,c.zero] at hd
  exact hd

lemma second (ha : a ⬝ᵥ x = 0) :
    B.secondForm B.normal x a =
      C.k x * A.secondForm A.normal (C.f x) (C.d x a) := by
  rw [Sky.secondForm,Sky.secondForm,h.normal_derivative hx ha,h.normal hx,
    ← h.cut hx,← h.vector hx ha,map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,
    A.normal_orthogonal (h.maps hx) (h.tangent hx ha),smul_zero,add_zero,Tetrad.k_smul',
    smul_eq_mul,mul_add]
  rfl

lemma shape (ha : a ⬝ᵥ x = 0) :
    B.shape x a ⬝ᵥ a =
      C.k x ^ 3 * (A.shape (C.f x) (C.U x a) ⬝ᵥ C.U x a) := by
  rw [B.shape_normal,h.second hx ha,← A.shape_normal,C.derivative ha,map_smul,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem pressure :
    B.pressureAt x = C.k x * A.pressureAt (C.f x) := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  rw [Sky.pressureAt,Sky.pressureAt,h.radius hx,Screen.tr_eq F,C.mapped_trace F,
    h.shape hx F.hux,h.shape hx F.hvx]
  field_simp [(C.pos x).ne',(A.R_pos _).ne']

end Relates

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
