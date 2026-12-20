module

public import NullPenrose.Restart.PulseComponents

/-!
# The smooth Gaussian null metric realizing the computed Ricci tensor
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

namespace Fields

open Component Stereo

variable (F : Fields) (s x d : ℝ)

/-- In these coordinates the round angular matrix is γ I, and the trace-free
square of dX has diagonal entries ±(U²−V²)/2 and off-diagonal entry UV. -/
def components : Components :=
  let b := profile s x d
  let m := b F.area * γ
  let l := constant 2 * b F.w
  let a := b F.h * (U x d * U x d - V x d * V x d)
  covariant (poly (constant 0) (constant 0) (b F.A))
    (poly (constant 0) (l * U x d) (b F.B * U x d))
    (poly (constant 0) (l * V x d) (b F.B * V x d))
    (poly m (m * b F.p + a) (b F.C * m))
    (poly (constant 0) (constant 2 * b F.h * U x d * V x d) (constant 0))
    (poly m (m * b F.p - a) (b F.C * m))

def chart (x d : ℝ) : Coord → Mat := ev (F.components 0 x d)

theorem chart_eq : F.chart x d = ev (F.components s x d) := by
  funext p
  unfold chart components
  dsimp only
  rw [ev_covariant,ev_covariant]
  rfl

theorem accurate : Accurate (F.components s x d) (o s) := by
  have hm := (valid_profile s x d F.area_smooth).mul (valid_γ s)
  have hl := (valid_const (o s) 2).mul (valid_profile s x d F.hw)
  have hu := valid_U s x d
  have hv := valid_V s x d
  have hh := valid_profile s x d F.h_smooth
  have ha := hh.mul ((hu.mul hu).sub (hv.mul hv))
  have hp := hm.mul (valid_profile s x d F.hp)
  have hB := valid_profile s x d F.B_smooth
  have hC := (valid_profile s x d F.C_smooth).mul hm
  have hz := valid_const (o s) 0
  exact accurate_covariant
    (valid_poly hz hz (valid_profile s x d F.A_smooth))
    (valid_poly hz (hl.mul hu) (hB.mul hu))
    (valid_poly hz (hl.mul hv) (hB.mul hv))
    (valid_poly hm (hp.add ha) hC)
    (valid_poly hz ((((valid_const _ 2).mul hh).mul hu).mul hv) hz)
    (valid_poly hm (hp.sub ha) hC)

theorem chart_smooth : matrixSmooth (F.chart x d) := (F.accurate 0 x d).smooth

theorem chart_value :
    value (F.components s x d) = (F.coefficients (0,x) s d).g := by
  simp [components,profile,y,Coefficients.g,coefficients,slots,metricTable]

private theorem tensor_zero : Coefficients.tensor 0 0 0 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl


theorem chart_first :
    first (F.components s x d) = (F.coefficients (0,x) s d).dg := by
  funext i
  fin_cases i <;>
    simp [components,profile,y,Coefficients.dg,Coefficients.plane,coefficients,
      Component.unit,tensor_zero] <;>
    congr 1 <;> ring

set_option maxHeartbeats 2000000 in
theorem chart_second :
    second (F.components s x d) = (F.coefficients (0,x) s d).ddg := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [components,profile,y,Coefficients.ddg,Coefficients.plane,coefficients,
      Coefficients.d01,Coefficients.d11,Coefficients.d12,Coefficients.d13,
      axis,Component.unit,tensor_zero] <;>
    congr 1 <;> ring

theorem chart_jet :
    metricJet (F.chart x d) (o s) = (F.coefficients (0,x) s d).jet := by
  rw [F.chart_eq s,(F.accurate s x d).jet,F.chart_value,F.chart_first,F.chart_second]
  rfl

end Fields

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
