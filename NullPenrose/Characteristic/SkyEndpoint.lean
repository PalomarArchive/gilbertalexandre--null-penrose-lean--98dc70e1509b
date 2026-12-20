module

public import NullPenrose.Characteristic.SkyPhysical

/-!
# The derivative jump in the physical polar frame

Terminal continuity of the scalar optical field determines the trace
of the jump. Inverting the rotating comparison frame gives the
inner velocity on either polar axis.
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

open Observer

namespace Turn

lemma matrix_one (a : ℝ) : matrix a 1 = 1 := by
  rw [matrix, Matrix.mul_one]
  exact mul_eq_one_comm.mp (orthogonal a)

lemma matrix_add (a : ℝ) (M N : M2) :
    matrix a (M + N) = matrix a M + matrix a N := by
  rw [matrix, Matrix.mul_add, Matrix.add_mul]
  rfl

lemma matrix_injective (a : ℝ) : Injective (matrix a) := by
  have h (M : M2) : Rot a * matrix a M * (Rot a)ᵀ = M := by
    rw [matrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, orthogonal, Matrix.one_mul,
      Matrix.mul_assoc, orthogonal, Matrix.mul_one]
  intro M N e
  rw [← h M, e, h]

end Turn

namespace Polar

variable (S : Polar) (ω : ℝ × ℝ)

lemma seam_velocity :
    E₁ (S.X ω) (S.X ω).T = 1 + block (axes ω) (S.D (S.T (n ω)) (n ω)) := by
  let Q := S.solution.trial
  have h : (1 : M2) - E₁ (Turn.ray (Q.angle ω) (S.X ω)) (S.X ω).T =
      -block (Turn.basis (Q.angle ω) (axes ω)) (S.D (S.T (n ω)) (n ω)) := by
    ext i j
    exact (S.comparison Q).jump_seam ω i j
  apply Turn.matrix_injective (Q.angle ω)
  rw [Turn.matrix_add, Turn.matrix_one, ← turn_E₁, ← Turn.block_basis]
  linear_combination (norm := abel) -h

lemma inverse_end :
    inverse (E (S.X ω) (S.X ω).T) = (1 / (S.T (n ω) + S.u (n ω))) • (1 : M2) := by
  have hr := (S.X ω).hTu
  change _ = (1 / (S.T (nVec ω.1 ω.2) + S.u (nVec ω.1 ω.2))) • (1 : M2)
  rw [← S.graph, ← S.radius, inverse, det_E, (S.X ω).ρ_tail le_rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, (S.X ω).α_T, (S.X ω).β_T, ofPM, adj] <;> field_simp

lemma seam_B :
    block (axes ω) (dual (S.B (S.T (n ω),n ω))) =
      (1 / (S.T (n ω) + S.u (n ω))) •
        (1 + block (axes ω) (dual (S.D (S.T (n ω)) (n ω)))) := by
  have he := S.block_B_dual ω ⟨(S.X ω).hT.le, le_rfl⟩
  rw [S.inverse_end, S.seam_velocity, Matrix.smul_mul, Matrix.one_mul,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, S.graph] at he
  rw [block_dual _ (S.D _ _)]
  exact he

lemma seam_b {b : V3} (hb : b ⬝ᵥ n ω = 0) :
    let x := n ω
    project (axes ω) (dual (S.B (S.T x,x)) b) =
      (1 / (S.T x + S.u x)) • (project (axes ω) b +
        project (axes ω) (dual (S.D (S.T x) x) b)) := by
  dsimp only
  rw [block_apply (axes_frame ω) _ hb, S.seam_B, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, block_apply (axes_frame ω) _ hb]

end Polar

end

end NullPenrose.ShearedFit
