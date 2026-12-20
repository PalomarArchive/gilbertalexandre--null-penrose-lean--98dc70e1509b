module

public import NullPenrose.ShearedComplete.ResolutionGraph

/-!
# Identification of the two angular measurements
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
open Polar FiniteInequality


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open scoped ContDiff

namespace Resolution

namespace Lens

variable (A : Lens)

lemma field_end (x : V3) :
    A.P (A.S.T x,x) = A.G x / A.R^2 := A.electric_end x

lemma pressure_end (θ φ : ℝ) :
    A.S.rawPg A.W A.pressure θ φ = A.sheet.pg θ φ := by
  have hx := SphereGreenOperator.RotFamily.nVec_mem_S2 θ φ
  have h : A.R + A.R^2 * A.S.rawPg A.W A.pressure θ φ + A.ν*A.R^3 =
      chDensity A.ν A.R A.u A.G θ φ := by
    dsimp only [ScreenMetric.rawPg]
    rw [A.pressure_value hx (A.S.hT _ hx).le,A.terminal,A.at_end,A.slope,A.lap_time]
    change A.R + A.R^2 * (_ + (_ + _ - _ / A.R) / A.R^2) + _ = _
    unfold chDensity intensity
    simp only [neg_dotProduct,dotProduct_neg,dotProduct_smul,smul_eq_mul]
    have he : A.S.T (nVec θ φ) = A.R - A.u (nVec θ φ) := rfl
    rw [he]
    have hr := A.R_pos
    have hu := A.positive hx
    field_simp
    ring
  have h₀ := A.R_pos
  apply mul_left_cancel₀ (pow_ne_zero 2 h₀.ne')
  linarith only [h,A.readout θ φ]

lemma measured (θ φ : ℝ) :
    A.S.rawMeasured A.W A.pressure A.ν θ φ = chDensity A.ν A.R A.u A.G θ φ := by
  dsimp only [ScreenMetric.rawMeasured]
  rw [A.zero_connection,A.round,A.pressure_end,← A.readout]
  rw [show divS (fun _ => 0) θ φ = 0 by simp [divS],zero_dotProduct,mul_zero,zero_div,add_zero,add_zero]
  change A.R^3 * (1/A.R^2) + A.R^2 * A.sheet.pg θ φ + A.ν * A.R^3 = _
  field_simp [A.R_pos.ne']

end Lens

end Resolution

end

end NullPenrose.ShearedFit
