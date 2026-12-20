module

public import NullPenrose.Characteristic.AngularCurvature

/-!
# A radial realization for an arbitrary positive two-metric

Join the positive square root to a scalar matrix by an affine segment.
Its expansion has the required terminal normalization. Its second
coframe derivative vanishes, so the null Ricci component is zero.
This removes the energy condition from the angular curvature identity.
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

namespace Surface.Segment

def frame (E : M2) (r s : ℝ) : M2 := (1-s) • E + (s*r) • (1:M2)
def velocity (E : M2) (r : ℝ) := r • (1:M2) - E

lemma terminal (E : M2) (r : ℝ) : frame E r 1 = r • (1:M2) := by simp [frame]

lemma deriv (E : M2) (r s : ℝ) : HasMatrixDerivAt (frame E r) (velocity E r) s := by
  intro i j
  have hd := hasDerivAt_id' s
  refine (((hd.const_sub 1).mul_const (E i j)).add
    ((hd.mul_const r).mul_const ((1:M2) i j))).congr_deriv ?_
  simp only [velocity, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma rate (E : M2) (r s : ℝ) :
    HasMatrixDerivAt (fun t => (frame E r t)ᵀ * frame E r t)
      (metricRate (frame E r s) (velocity E r)) s :=
  (deriv E r s).transpose.mul (deriv E r s)

lemma acceleration (E : M2) (r s : ℝ) :
    HasMatrixDerivAt (fun t => metricRate (frame E r t) (velocity E r))
      (metricAcceleration (frame E r s) (velocity E r) 0) s := by
  have hd := deriv E r s
  have h0 : HasMatrixDerivAt (fun _ => velocity E r) 0 s := fun i j => hasDerivAt_const ..
  exact (h0.transpose.mul hd).add (hd.transpose.mul h0)

lemma metric (E : M2) (r s : ℝ) (he : Eᵀ = E) :
    (frame E r s)ᵀ * frame E r s =
      (1-s)^2 • (Eᵀ * E) + (2*s*(1-s)*r) • E + (s*r)^2 • (1:M2) := by
  simp only [frame, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, he]
  module

lemma det_eq (E : M2) (r s : ℝ) :
    (frame E r s).det = (1-s)^2 * E.det + s*r*(1-s) * Matrix.trace E + (s*r)^2 := by
  simp [frame,Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two]
  ring

lemma det_pos {E : M2} {r s : ℝ} (hd : 0 < E.det) (ht : 0 < Matrix.trace E)
    (hr : 0 < r) (hs : s ∈ Icc 0 1) : 0 < (frame E r s).det := by
  rw [det_eq]
  have h₀ := hs.1
  have h₁ := sub_nonneg.mpr hs.2
  rcases hs.2.eq_or_lt with he | he
  · subst s
    simp [sq_pos_of_pos hr]
  · have hp := sub_pos.mpr he
    positivity

lemma trace_pos {M : M2} (hd : 0 < M.det) : 0 < Matrix.trace (Mᵀ * M) := by
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.transpose_apply]
  nlinarith only [hd, sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]

lemma symmetric {E : M2} (he : Eᵀ = E) (r s : ℝ) :
    (velocity E r)ᵀ * frame E r s = (frame E r s)ᵀ * velocity E r := by
  simp only [frame, velocity, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_add, he, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  module

lemma parallel {M V : M2} (hm : M.det ≠ 0) (h : Vᵀ * M = Mᵀ * V) :
    (V * inverse M)ᵀ = V * inverse M := by
  calc
    (V * inverse M)ᵀ = (inverse M)ᵀ * (Vᵀ * M) * inverse M := by
      rw [Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,inverse_right _ hm,Matrix.mul_one]
    _ = V * inverse M := by
      rw [h,← Matrix.mul_assoc,← Matrix.transpose_mul,inverse_right _ hm,
        Matrix.transpose_one,Matrix.one_mul]

lemma null {E : M2} {r s : ℝ} (he : Eᵀ = E) (hd : 0 < (frame E r s).det) :
    metricFocus ((frame E r s)ᵀ * frame E r s)
      (metricRate (frame E r s) (velocity E r))
      (metricAcceleration (frame E r s) (velocity E r) 0) = 0 := by
  rw [Parallel.focus hd.ne' (parallel hd.ne' (symmetric he r s))]
  simp [focusing]

lemma normalized {E : M2} {r : ℝ} (hr : r = 1 + Matrix.trace E / 2) :
    Matrix.trace (metricRate (frame E r 1) (velocity E r)) = 4 * r := by
  simp [terminal, metricRate, velocity, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul]
  rw [hr]
  ring

end Surface.Segment

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
