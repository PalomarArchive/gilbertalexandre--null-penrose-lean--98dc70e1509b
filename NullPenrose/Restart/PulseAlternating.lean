module

public import NullPenrose.Restart.PulseSheet

/-!
# Exterior differentiation of the metric Hodge dual
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

open Component Stereo

namespace Electromagnetic

def dual (A : Mat) : Mat := Matrix.of fun i j =>
  (∑ k, ∑ l, alternating i j k l * A k l) / 2

def skewPart (A : Mat) (i j : Index) := (A i j - A j i) / 2

set_option maxHeartbeats 3000000 in
theorem dual_formula (A : Mat) :
    let b := skewPart A
    dual A =
      !![0,b 2 3,-b 1 3,b 1 2; -b 2 3,0,b 0 3,-b 0 2;
        b 1 3,-b 0 3,0,b 0 1; -b 1 2,b 0 2,-b 0 1,0] := by
  ext i j
  simp only [dual,Matrix.of_apply,Fin.sum_univ_four,alternating]
  simp only [Matrix.det_succ_row_zero (n := 3),Fin.sum_univ_four,Matrix.det_fin_three,
    Matrix.submatrix_apply,Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.succAbove,skewPart] <;> ring

def trace (D : Index → Mat) (k : Index) : ℝ := ∑ i, skewPart (D i) i k

theorem cyclic (D : Index → Mat) (h : ∀ k, trace D k = 0) (i j k : Index) :
    dual (D i) j k + dual (D j) k i + dual (D k) i j = 0 := by
  have h' (l : Index) := h l
  simp only [trace,Fin.sum_univ_four,skewPart] at h'
  have h₀ := h' 0
  have h₁ := h' 1
  have h₂ := h' 2
  have h₃ := h' 3
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [dual_formula,skewPart] <;>
    linarith only [h₀,h₁,h₂,h₃]

end Electromagnetic

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
