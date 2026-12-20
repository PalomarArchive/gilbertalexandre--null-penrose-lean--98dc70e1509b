module

public import NullPenrose.Restart.PulseDensitized

/-!
# Both exterior Maxwell equations for the geometric pulse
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

open Coefficients

set_option maxHeartbeats 3200000 in
theorem trace_eq (J : Coefficients) (ha : J.a ≠ 0) (k : Index) :
    trace (derivative J) k = J.a * (J.g⁻¹ *ᵥ J.electricTable) k := by
  simp only [trace,Fin.sum_univ_four,skewPart,derivative,jac,
    Coefficients.g,metricTable_inv ha,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct]
  fin_cases k <;>
    simp [dualTable,F,dF,form,Coefficients.electricTable,dg,plane,tensor,changeInverse] <;>
    field_simp <;> ring

end Electromagnetic

namespace Fields

open Electromagnetic

theorem hodge_closed (F : Fields) (s x d : ℝ) (hd : d^2 = 1-x^2)
    (hc : F.Constraints (0,x) s) :
    ClosedAt (fun p => hodge (F.chart x d p) (F.field x d p)) (o s) := by
  let J := F.coefficients (0,x) s d
  have ha : 0 < J.a := F.area_pos _ _
  refine Electromagnetic.closed (derivative J)
    (weighted_derivative (F.chart_smooth _ _) ha (F.chart_jet s x d)
      (F.chart_shape _ _) (F.field_smooth _ _) (F.field_value s x d) (F.field_first s x d)) ?_
  intro k
  have he : J.electricTable = 0 := F.electric_eq (0,x) s d hd hc
  rw [trace_eq J ha.ne',he,Matrix.mulVec_zero,Pi.zero_apply,mul_zero]

end Fields

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
