module

public import NullPenrose.Uniformization.GlobalCoframeSystem

/-!
# Complex coordinates for the triangular coframe

The two real equations are precisely the integrability condition
for the scaled complex coframe. On the plane, symmetry of the
derivative can be checked on the single pair 1 and i.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Complex

/-- Complex function with prescribed real and imaginary parts. -/
def combine (a b : ℂ → ℝ) (z : ℂ) : ℂ := a z • (1:ℂ) + b z • I

@[simp] lemma combine_re (a b : ℂ → ℝ) (z : ℂ) : (combine a b z).re = a z := by
  simp [combine]

@[simp] lemma combine_im (a b : ℂ → ℝ) (z : ℂ) : (combine a b z).im = b z := by
  simp [combine]

lemma combine_smooth {a b : ℂ → ℝ} {k : ℕ} (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) :
    ContDiff ℝ k (combine a b) :=
  (ha.smul (contDiff_const (c := (1:ℂ)))).add (hb.smul (contDiff_const (c := I)))

lemma combine_deriv {a b : ℂ → ℝ} {z : ℂ} (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (u : ℂ) :
    fderiv ℝ (combine a b) z u = fderiv ℝ a z u • (1:ℂ) + fderiv ℝ b z u • I := by
  have h := (ha.hasFDerivAt.smul_const (1:ℂ)).add (hb.hasFDerivAt.smul_const I)
  unfold combine
  erw [h.fderiv]
  rfl

/-- Real-linear map with prescribed values on the coordinate frame. -/
def row (A B : ℂ) : ℂ →L[ℝ] ℂ := reCLM.smulRight A + imCLM.smulRight B

lemma row_apply (A B z : ℂ) : row A B z = z.re • A + z.im • B := rfl

@[simp] lemma row_one (A B : ℂ) : row A B 1 = A := by simp [row_apply]
@[simp] lemma row_i (A B : ℂ) : row A B I = B := by simp [row_apply]

lemma row_smooth {A B : ℂ → ℂ} {k : ℕ} (ha : ContDiff ℝ k A) (hb : ContDiff ℝ k B) :
    ContDiff ℝ k (fun z => row (A z) (B z)) :=
  ((contDiff_const (c := reCLM)).smulRight ha).add ((contDiff_const (c := imCLM)).smulRight hb)

lemma axes (u : ℂ) : u = u.re • (1:ℂ) + u.im • I := by
  apply Complex.ext <;> simp

lemma symmetric (H : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (h : H I 1 = H 1 I) (u v : ℂ) :
    H u v = H v u := by
  rw [axes u,axes v]
  simp only [map_add,map_smul,add_apply,smul_apply,h]
  module


lemma row_deriv {A B : ℂ → ℂ} {z : ℂ}
    (ha : DifferentiableAt ℝ A z) (hb : DifferentiableAt ℝ B z) (u : ℂ) :
    fderiv ℝ (fun w => row (A w) (B w)) z u =
      row (fderiv ℝ A z u) (fderiv ℝ B z u) := by
  let S := ContinuousLinearMap.smulRightL ℝ ℂ ℂ
  have h := ((S reCLM).hasFDerivAt.comp z ha.hasFDerivAt).add
    ((S imCLM).hasFDerivAt.comp z hb.hasFDerivAt)
  unfold row
  erw [h.fderiv]
  rfl

lemma row_closed {A B : ℂ → ℂ} {z : ℂ}
    (ha : DifferentiableAt ℝ A z) (hb : DifferentiableAt ℝ B z)
    (h : fderiv ℝ A z I = fderiv ℝ B z 1) (u v : ℂ) :
    fderiv ℝ (fun w => row (A w) (B w)) z u v =
      fderiv ℝ (fun w => row (A w) (B w)) z v u := by
  apply symmetric
  rw [row_deriv ha hb,row_deriv ha hb,row_one,row_i,h]

lemma exp_closed {w τ : ℂ → ℂ} {z : ℂ}
    (hw : DifferentiableAt ℝ w z) (ht : DifferentiableAt ℝ τ z)
    (h : fderiv ℝ w z I = τ z * fderiv ℝ w z 1 + fderiv ℝ τ z 1) :
    fderiv ℝ (fun y => exp (w y)) z I =
      fderiv ℝ (fun y => exp (w y)*τ y) z 1 := by
  have he := hw.hasFDerivAt.cexp
  erw [he.fderiv,(he.mul ht.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,h]
  ring

namespace Plane

variable {k : ℕ} (H : Plane k)

def tau := combine H.a H.b

lemma tau_smooth : ContDiff ℝ k H.tau := combine_smooth H.ha H.hb

lemma tau_outside : ∀ᶠ z in Bornology.cobounded ℂ, H.tau z = I := by
  filter_upwards [H.outside] with z hz
  simp [tau,combine,hz.1,hz.2]

lemma complex_system {u v : ℂ → ℝ} (h : H.System u v) {z : ℂ}
    (hk : 1 ≤ k) (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    fderiv ℝ (combine u v) z I =
      H.tau z * fderiv ℝ (combine u v) z 1 + fderiv ℝ H.tau z 1 := by
  have hn : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  rw [combine_deriv hu hv, combine_deriv hu hv,tau,combine_deriv
    (H.ha.differentiable hn _) (H.hb.differentiable hn _)]
  obtain ⟨h₁,h₂⟩ := h z
  unfold dx dy at h₁ h₂
  apply Complex.ext <;>
    simp only [add_re,add_im,Complex.mul_re,Complex.mul_im,Complex.smul_re,Complex.smul_im,
      combine_re,combine_im,one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,add_zero,
      zero_add] <;> linarith

end Plane

end

end NullPenrose.Uniformization.Global
