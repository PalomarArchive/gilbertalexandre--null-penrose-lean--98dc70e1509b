module

public import NullPenrose.Characteristic.ShearScale

/-!
# Optical trace and cofactor variations

The trace obeys the two-dimensional Riccati equation on the open
branch. Its endpoint value uses the continuous scalar Jacobi derivative,
even when the trace-free derivative jumps.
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

namespace Optics

variable (X : ShearRay) (s : ℝ)

lemma velocity (hs : 0 ≤ s) :
    expansion X s * E X s = E₁ X s := by
  rw [expansion_matrix, Matrix.mul_assoc, inverse_left _ (det_E_pos X hs).ne',
    Matrix.mul_one]

lemma trace : (expansion X s).trace = 2 * X.P s / X.ρ s := by
  rw [expansion, Matrix.trace_smul, smul_eq_mul, det_E, Matrix.trace_fin_two, E₁, E,
    product_trace, div_eq_inv_mul]
  rfl

lemma trace_end : (expansion X X.T).trace = 2 / (X.T + X.u) := by
  rw [trace, X.P_tail le_rfl, X.ρ_tail le_rfl]
  field_simp [X.hTu.ne']

lemma trace_cont : ContinuousOn (fun t => (expansion X t).trace) (Ici 0) := by
  simp_rw [trace]
  exact (continuousOn_const.mul X.continuousOn_P).div X.continuousOn_ρ
    fun _ h => (X.ρ_pos h).ne'

lemma P₁_eq (hs : 0 ≤ s) :
    X.P₁ s = ((expansion X s).det - X.j s) * X.ρ s := by
  have hd := congrArg Matrix.det (velocity X s hs)
  rw [Matrix.det_mul, det_E, E₁, Matrix2x2.det_eq (ofPM (X.α₁ s) (X.β₁ s)), GeneralCoframeReduction.plus_ofPM,
    GeneralCoframeReduction.minus_ofPM] at hd
  rw [ShearRay.P₁, sub_mul, hd]

variable {X s}

lemma derivative_area (hs : s ∈ Ioo 0 X.T) :
    HasDerivAt X.ρ ((expansion X s).trace * X.ρ s) s := by
  rw [trace, div_mul_cancel₀ _ (X.ρ_pos hs.1.le).ne']
  exact X.hasDerivAt_ρ hs.1.le hs.2.ne

lemma derivative_trace (hs : s ∈ Ioo 0 X.T) :
    HasDerivAt (fun t => (expansion X t).trace)
      (2 * ((expansion X s).det - X.j s) - (expansion X s).trace ^ 2) s := by
  simp_rw [trace]
  have hρ := X.ρ_pos hs.1.le
  refine (((X.hasDerivAt_P hs.1 hs.2.ne).const_mul 2).div
    (X.hasDerivAt_ρ hs.1.le hs.2.ne) hρ.ne').congr_deriv ?_
  rw [P₁_eq X _ hs.1.le]
  field_simp

lemma symmetric (hs : s ∈ Icc 0 X.T) : (expansion X s).IsSymm := by
  have hc : ContinuousOn (fun t =>
      (starRingEnd ℂ (X.α t) * X.α₁ t - starRingEnd ℂ (X.β t) * X.β₁ t).im) (Icc 0 X.T) :=
    Complex.continuous_im.comp_continuousOn
      (((Complex.continuous_conj.comp_continuousOn
        (X.continuousOn_α.mono Icc_subset_Ici_self)).mul
          (X.hα₁c.mono Icc_subset_Ici_self)).sub
      ((Complex.continuous_conj.comp_continuousOn X.hβc).mul X.hβ₁c))
  have h := product_twist (X.α s) (X.β s) (X.α₁ s) (X.β₁ s)
  have hh := close_eq X.hT hc (continuousOn_const (c := (0:ℝ))) X.hcof hs
  dsimp only at hh
  rw [hh, mul_zero, sub_eq_zero] at h
  have he : expansion X s 1 0 = expansion X s 0 1 := by
    rw [expansion, Matrix.smul_apply, Matrix.smul_apply, E₁, E, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [he]

lemma p_deriv_algebra {A : M2} (hA : A.IsSymm) (M : M2) (b : Plane) :
    P (A * M) b = A.trace • P M b - A *ᵥ P M b := by
  have h := hA.apply 0 1
  ext i
  fin_cases i <;> simp [P, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h] <;> ring

lemma p_deriv (hs : s ∈ Ioo 0 X.T) (b : Plane) :
    HasDerivAt (fun t => P (E X t) b)
      ((expansion X s).trace • P (E X s) b - expansion X s *ᵥ P (E X s) b) s := by
  rw [← p_deriv_algebra (symmetric (Ioo_subset_Icc_self hs))]
  have hd := physical_derivative hs
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact ((hd 1 1).mul_const _).sub ((hd 1 0).mul_const _)
  · exact ((hd 0 0).mul_const _).sub ((hd 0 1).mul_const _)

lemma action_deriv (hs : s ∈ Ioo 0 X.T) (b : Plane) :
    HasDerivAt (fun t => E X t *ᵥ b) (expansion X s *ᵥ E X s *ᵥ b) s := by
  rw [Matrix.mulVec_mulVec]
  refine hasDerivAt_pi.mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((physical_derivative hs i 0).mul_const _).add
    ((physical_derivative hs i 1).mul_const _)

lemma characteristic (A : M2) (p : Plane) :
    A *ᵥ A *ᵥ p = A.trace • (A *ᵥ p) - A.det • p := by
  ext i
  fin_cases i <;> simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] <;> ring

lemma adj_transpose (M : M2) : (adj M)ᵀ = cof M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma P_dual (hs : s ∈ Icc 0 X.T) (b : Plane) :
    P (E X s) ((inverse (E X s) * E₁ X s)ᵀ *ᵥ b) =
      expansion X s *ᵥ P (E X s) b := by
  have h : inverse (E X s) * E₁ X s * adj (E X s) =
      adj (E X s) * expansion X s := by
    rw [expansion_matrix, inverse, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_assoc]
  rw [P_eq, P_eq, ← adj_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, h, Matrix.transpose_mul, (symmetric hs).eq]

lemma P_add (M : M2) (a b : Plane) : P M (a + b) = P M a + P M b := by
  simp only [P_eq, Matrix.mulVec_add]

lemma P_sub (M : M2) (a b : Plane) : P M (a - b) = P M a - P M b := by
  simp only [P_eq, Matrix.mulVec_sub]

lemma P_smul (M : M2) (c : ℝ) (b : Plane) : P M (c • b) = c • P M b := by
  simp only [P_eq, Matrix.mulVec_smul]

lemma P_scale (M : M2) (c : ℝ) (b : Plane) : P (c • M) b = c • P M b := by
  rw [P_eq, ← adj_transpose, Dilation.adj_smul, Matrix.transpose_smul,
    Matrix.smul_mulVec, adj_transpose, ← P_eq]

lemma symm_dot {A : M2} (hA : A.IsSymm) (a b : Plane) :
    (A *ᵥ a) ⬝ᵥ b = a ⬝ᵥ A *ᵥ b := by
  rw [dotProduct_comm, hA.dotProduct_mulVec_comm]

end Optics

end

end NullPenrose.ShearedFit
