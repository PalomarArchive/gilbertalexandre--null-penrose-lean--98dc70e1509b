module

public import NullPenrose.ShearedComplete.MetricAngle

/-!
# The oriented parallel coframe of the metric

The integrated rotation preserves the metric and orientation. The radial
optical tensor is the orthogonal conjugate of the logarithmic derivative
of the square root after its skew part is removed.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)

def HasMatrixDerivAt (M : ℝ → M2) (D : M2) (s : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => M t i j) (D i j) s

namespace HasMatrixDerivAt

variable {M N : ℝ → M2} {U V : M2} {s : ℝ}

lemma unique (h : HasMatrixDerivAt M U s) (g : HasMatrixDerivAt M V s) : U = V := by
  ext i j
  exact (h i j).unique (g i j)

lemma add (h : HasMatrixDerivAt M U s) (g : HasMatrixDerivAt N V s) :
    HasMatrixDerivAt (fun t => M t + N t) (U + V) s :=
  fun i j => (h i j).add (g i j)

lemma transpose (h : HasMatrixDerivAt M U s) :
    HasMatrixDerivAt (fun t => (M t)ᵀ) Uᵀ s := fun i j => h j i

lemma mul (h : HasMatrixDerivAt M U s) (g : HasMatrixDerivAt N V s) :
    HasMatrixDerivAt (fun t => M t * N t) (U * N s + M s * V) s := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  refine (((h i 0).mul (g 0 j)).add ((h i 1).mul (g 1 j))).congr_deriv ?_
  ring

lemma congr (h : HasMatrixDerivAt M U s) (he : ∀ t, M t = N t) :
    HasMatrixDerivAt N U s := (funext he : M = N) ▸ h

lemma rotation {a : ℝ → ℝ} {b : ℝ} (h : HasDerivAt a b s) :
    HasMatrixDerivAt (fun t => Rot (a t)) (Rot (a s) * (b • Matrix2x2.J)) s := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · exact h.cos.congr_deriv (by simp [Rot,Matrix2x2.J])
  · exact h.sin.neg.congr_deriv (by simp [Rot,Matrix2x2.J])
  · exact h.sin.congr_deriv (by simp [Rot,Matrix2x2.J])
  · exact h.cos.congr_deriv (by simp [Rot,Matrix2x2.J])

end HasMatrixDerivAt

lemma skyBlock_deriv {M : Base → Endo} (h : ContDiff ℝ 1 M) (ω : ℝ × ℝ) (s : ℝ) :
    HasMatrixDerivAt (skyBlock M ω) (skyBlock (radial M) ω s) s :=
  block_radial h (axes ω)

namespace Parallel

lemma orthogonal (a : ℝ) : (Rot a)ᵀ * Rot a = 1 := by
  have h : Rot (-a) = (Rot a)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rot]
  have hg := Turn.orthogonal (-a)
  rwa [h,Matrix.transpose_transpose] at hg

lemma determinant (a : ℝ) : (Rot a).det = 1 := by
  simp [Rot, Matrix.det_fin_two]
  nlinarith [Real.cos_sq_add_sin_sq a]

lemma unturned : Rot 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rot]

lemma symmetrize (H : M2) (v : ℝ) (hv : v = (H 0 1 - H 1 0) / 2) :
    (v • Matrix2x2.J + H)ᵀ = v • Matrix2x2.J + H := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix2x2.J] <;> linarith

lemma symmetric {M V : M2} (hm : M.det ≠ 0) {a v : ℝ}
    (hv : v = ((V * inverse M) 0 1 - (V * inverse M) 1 0) / 2) :
    let A := (Rot a * (v • Matrix2x2.J) * M + Rot a * V) * inverse (Rot a * M)
    Aᵀ = A := by
  let H := v • Matrix2x2.J + V * inverse M
  have hh : Hᵀ = H := symmetrize _ _ hv
  have hd : (Rot a * M).det ≠ 0 := by
    rw [Matrix.det_mul,determinant,one_mul]
    exact hm
  have he : Rot a * (v • Matrix2x2.J) * M + Rot a * V =
      (Rot a * H * (Rot a)ᵀ) * (Rot a * M) := by
    rw [Matrix.mul_assoc _ (Rot a)ᵀ, ← Matrix.mul_assoc (Rot a)ᵀ,orthogonal,
      Matrix.one_mul,Matrix.mul_assoc (Rot a) H]
    unfold H
    rw [Matrix.add_mul,Matrix.mul_assoc V,inverse_left _ hm,Matrix.mul_one,Matrix.mul_add,
      ← Matrix.mul_assoc]
  dsimp only
  rw [he, Matrix.mul_assoc, inverse_right _ hd, Matrix.mul_one,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hh, Matrix.mul_assoc]

end Parallel

namespace ScreenMetric

variable (S : ScreenMetric) (ω : ℝ × ℝ) {s : ℝ}

lemma Q_metric (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (skyBlock S.Q ω s)ᵀ * skyBlock S.Q ω s = skyBlock S.q ω s := by
  rw [S.Q_block, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Rot _)ᵀ, Parallel.orthogonal, Matrix.one_mul, S.root_metric ω hs]

lemma Q_volume (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (skyBlock S.Q ω s).det = S.volume (s,nVec ω.1 ω.2) := by
  rw [S.Q_block,Matrix.det_mul,Parallel.determinant,one_mul,S.root_volume ω hs]

lemma Q_positive (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    0 < (skyBlock S.Q ω s).det := by rw [S.Q_volume ω hs]; exact S.volume_pos _

lemma Q_graph :
    skyBlock S.Q ω (S.T (nVec ω.1 ω.2)) = S.R (nVec ω.1 ω.2) • (1 : M2) := by
  rw [S.Q_block, S.angle_graph, Parallel.unturned, Matrix.one_mul, S.root_graph]

lemma velocity (s : ℝ) :
    let a := S.angle (s,nVec ω.1 ω.2)
    let v := S.speed (s,nVec ω.1 ω.2)
    skyBlock (radial S.Q) ω s =
      Rot a * (v • Matrix2x2.J) * skyBlock S.root ω s + Rot a * skyBlock (radial S.root) ω s := by
  have ht := HasMatrixDerivAt.rotation (S.angle_deriv (nVec ω.1 ω.2) s)
  exact (skyBlock_deriv (S.Q_C3.of_le (by norm_num)) ω s).unique
    ((ht.mul (skyBlock_deriv (S.root_C4.of_le (by norm_num)) ω s)).congr
      (fun t => (S.Q_block ω t).symm))

theorem parallel (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    let A := skyBlock (radial S.Q) ω s * inverse (skyBlock S.Q ω s)
    Aᵀ = A := by
  dsimp only
  rw [S.velocity, S.Q_block]
  have hd : (skyBlock S.root ω s).det ≠ 0 :=
    (S.root_volume ω hs).trans_ne (S.volume_pos _).ne'
  exact Parallel.symmetric hd (S.speed_eq ω hs)

end ScreenMetric


end

end NullPenrose.ShearedFit
