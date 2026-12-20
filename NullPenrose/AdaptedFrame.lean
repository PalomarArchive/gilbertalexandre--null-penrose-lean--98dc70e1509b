module

public import NullPenrose.NonzeroImpactAndBalance

/-!
# The adapted frame of the impact field

Each comparison ray of `sec:test` is written in the frame adapted to its sky point, in which the
impact one-form is `b = |b| e¹`. Here this frame and the matrix `H = ∇b` in it are constructed
from an ambient field `b` tangent to the unit sphere:

* `bC b θ φ = b_θ + i b_φ` are the components of `b(n)` in the coordinate frame `(eθ, eφ)`, and
  `ψ = arg(b_θ + i b_φ)` is the angle of `b` (`ψ = 0` where `b = 0`).
* `Hadapt b θ φ = R(ψ)ᵀ H R(ψ)`, with `H = Hframe b θ φ` the matrix `Hᵢⱼ = ⟨Db(n) eⱼ, eᵢ⟩` of
  `∇b` in `(eθ, eφ)` and `R(ψ)` the rotation by `ψ`, is the matrix of `∇b` in the adapted frame
  `ê₁ = cos ψ eθ + sin ψ eφ`, `ê₂ = -sin ψ eθ + cos ψ eφ` (`Hadapt_apply`).
* **The invariants are those of `∇b`** (the hypotheses `hplus`, `hdet` of the solved cones):
  `H⁺ = (div b + i curl b)/2` (`plus_Hadapt`) and `det H = det ∇b` (`det_Hadapt`).
* **The frame is adapted**: `b(n) = |b| ê₁` (`b_eq_adapted`), hence
  `|b|² Ĥ₁₁ = ⟨Db(n) b(n), b(n)⟩` (`sqS_mul_Hadapt00`), the only component of `H` that enters
  the comparison through the impact derivative of the kernels (`eq:nablaX`).
-/

@[expose] public section

namespace NullPenrose.AdaptedFrame

noncomputable section

open Real Matrix
open NullPenrose.Matrix2x2 NullPenrose.SphereCalculus
open NullPenrose.NonzeroImpactAndBalance (Hframe plus_Hframe)

/-- The rotation by an angle `ψ`. -/
def Rot (ψ : ℝ) : M2 := !![cos ψ, -sin ψ; sin ψ, cos ψ]

/-- Conjugation by a rotation preserves `N⁺`. -/
lemma plus_conj_rot (N : M2) (ψ : ℝ) : plus ((Rot ψ)ᵀ * N * Rot ψ) = plus N := by
  have hc := sin_sq_add_cos_sq ψ
  apply Complex.ext
  · show (((Rot ψ)ᵀ * N * Rot ψ) 0 0 + ((Rot ψ)ᵀ * N * Rot ψ) 1 1) / 2 = (N 0 0 + N 1 1) / 2
    simp only [Rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue]
    linear_combination (N 0 0 + N 1 1) / 2 * hc
  · show (((Rot ψ)ᵀ * N * Rot ψ) 1 0 - ((Rot ψ)ᵀ * N * Rot ψ) 0 1) / 2 = (N 1 0 - N 0 1) / 2
    simp only [Rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue]
    linear_combination (N 1 0 - N 0 1) / 2 * hc

/-- Conjugation by a rotation preserves the determinant. -/
lemma det_conj_rot (N : M2) (ψ : ℝ) : ((Rot ψ)ᵀ * N * Rot ψ).det = N.det := by
  have hc := sin_sq_add_cos_sq ψ
  simp only [Matrix.det_fin_two, Rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue]
  linear_combination (N 0 0 * N 1 1 - N 0 1 * N 1 0) * (sin ψ ^ 2 + cos ψ ^ 2 + 1) * hc

/-- The components `b_θ + i b_φ` of `b(n)` in the coordinate frame. -/
def bC (b : V3 → V3) (θ φ : ℝ) : ℂ := ⟨b (nVec θ φ) ⬝ᵥ eθ θ φ, b (nVec θ φ) ⬝ᵥ eφ θ φ⟩

/-- The angle of `b` in the coordinate frame. -/
def ψ (b : V3 → V3) (θ φ : ℝ) : ℝ := Complex.arg (bC b θ φ)

/-- **The matrix of `∇b` in the adapted frame.** -/
def Hadapt (b : V3 → V3) (θ φ : ℝ) : M2 := (Rot (ψ b θ φ))ᵀ * Hframe b θ φ * Rot (ψ b θ φ)

/-- The adapted frame vectors `ê₁ = cos ψ eθ + sin ψ eφ`, `ê₂ = -sin ψ eθ + cos ψ eφ`. -/
def ehat (b : V3 → V3) (θ φ : ℝ) (i : Fin 2) : V3 :=
  if i = 0 then cos (ψ b θ φ) • eθ θ φ + sin (ψ b θ φ) • eφ θ φ
  else -sin (ψ b θ φ) • eθ θ φ + cos (ψ b θ φ) • eφ θ φ

/-- **`H⁺` is that of `∇b`**: `Ĥ⁺ = (div b + i curl b)/2`. -/
theorem plus_Hadapt (b : V3 → V3) (θ φ : ℝ) : plus (Hadapt b θ φ) = plus (Hframe b θ φ) :=
  plus_conj_rot _ _

lemma det_Hframe (b : V3 → V3) (θ φ : ℝ) : (Hframe b θ φ).det = detS b θ φ := by
  rw [detS_eq, Matrix.det_fin_two]
  simp [Hframe, Bθ, Bφ]

/-- **`det H = det ∇b`.** -/
theorem det_Hadapt (b : V3 → V3) (θ φ : ℝ) : (Hadapt b θ φ).det = detS b θ φ := by
  rw [Hadapt, det_conj_rot, det_Hframe]

/-- `Ĥᵢⱼ = ⟨Db(n) êⱼ, êᵢ⟩`: `Hadapt` is the matrix of `∇b` in the adapted frame. -/
theorem Hadapt_apply (b : V3 → V3) (θ φ : ℝ) (i j : Fin 2) :
    Hadapt b θ φ i j = fderiv ℝ b (nVec θ φ) (ehat b θ φ j) ⬝ᵥ ehat b θ φ i := by
  fin_cases i <;> fin_cases j <;>
    simp [Hadapt, Rot, ehat, Hframe, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_smul,
      map_neg, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
      neg_dotProduct, dotProduct_neg] <;> ring

/-- `|bC|² = |b|²` at a sphere point, for `b` tangent. -/
lemma normSq_bC {b : V3 → V3} (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) (θ φ : ℝ) :
    Complex.normSq (bC b θ φ) = sqS b θ φ := by
  have hn := htan _ (nVec_dot_self θ φ)
  rw [sqS, (frameS θ φ).dot_eq, hn, Complex.normSq_apply]
  simp [bC]

lemma norm_bC {b : V3 → V3} (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) (θ φ : ℝ) :
    ‖bC b θ φ‖ = Real.sqrt (sqS b θ φ) := by
  rw [← normSq_bC htan, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **The frame is adapted**: `b(n) = |b| ê₁`. -/
theorem b_eq_adapted {b : V3 → V3} (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) (θ φ : ℝ) :
    b (nVec θ φ) = Real.sqrt (sqS b θ φ) • ehat b θ φ 0 := by
  have hn := htan _ (nVec_dot_self θ φ)
  have hd := (frameS θ φ).decomp (b (nVec θ φ))
  rw [hn, zero_smul, add_zero] at hd
  have hc : Real.sqrt (sqS b θ φ) * cos (ψ b θ φ) = b (nVec θ φ) ⬝ᵥ eθ θ φ := by
    rw [← norm_bC htan]; exact Complex.norm_mul_cos_arg _
  have hs : Real.sqrt (sqS b θ φ) * sin (ψ b θ φ) = b (nVec θ φ) ⬝ᵥ eφ θ φ := by
    rw [← norm_bC htan]; exact Complex.norm_mul_sin_arg _
  have he : ehat b θ φ 0 = cos (ψ b θ φ) • eθ θ φ + sin (ψ b θ φ) • eφ θ φ := by simp [ehat]
  rw [he, smul_add, smul_smul, smul_smul, hc, hs]
  exact hd

/-- **`|b|² Ĥ₁₁ = ⟨Db(n) b(n), b(n)⟩`.** -/
theorem sqS_mul_Hadapt00 {b : V3 → V3} (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
    (θ φ : ℝ) :
    sqS b θ φ * Hadapt b θ φ 0 0 = fderiv ℝ b (nVec θ φ) (b (nVec θ φ)) ⬝ᵥ b (nVec θ φ) := by
  have h0 : 0 ≤ sqS b θ φ := dot_self_nonneg' _
  rw [Hadapt_apply, b_eq_adapted htan θ φ, map_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt h0]

end

end NullPenrose.AdaptedFrame
