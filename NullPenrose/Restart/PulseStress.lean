module

public import NullPenrose.Restart.PulseTables

/-!
# Curvature and Maxwell contractions of the complete normal jet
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


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

namespace Coefficients

def symmetricTable (u v w r t b c : ℝ) : Mat :=
  !![u,v,w,0;v,r,t,0;w,t,b,0;0,0,0,c]

variable (J : Coefficients)

def isotropic :=
  1 + (J.a*J.pS+J.aS*J.p) - (J.d^2*J.wX-2*J.x*J.w) - J.d^2*J.w^2 -
    (J.d^2 * (J.aXX/(2*J.a) - J.aX^2/(2*J.a^2)) - J.x*J.aX/J.a)

def anisotropic :=
  J.d^2 * (J.hS - J.aS/(2*J.a)*J.h - J.wX - J.w^2 + J.aX/J.a * J.w)

def ricciTable := symmetricTable
  (-(J.aSS-J.aS*(J.aS/(2*J.a)))/J.a)
  (-J.A + (2*J.d^2*J.w^2 + (J.d^2*J.wX - 2*J.x*J.w))/J.a -
    J.pS - J.aS/(2*J.a)*J.p)
  (J.d * (J.wS + 2*(J.aS/(2*J.a))*J.w -
    (J.aSX/(2*J.a)-J.aS*J.aX/(2*J.a^2))))
  (-2*J.C + (J.p^2 + J.d^4*J.h^2/J.a^2)/2)
  (J.d * (-J.B + (J.d^2 * J.h * J.w - 2*J.h*J.x + J.d^2 * J.hX / 2)/J.a - J.pX/2))
  (J.isotropic+J.anisotropic) (J.isotropic-J.anisotropic)

def maxwellTable := symmetricTable
  (2 * J.d^2 * J.t^2/J.a) (J.E^2) (2*J.E*J.d*J.t)
  (2 * J.d^2 * J.k^2/J.a) (-2*J.E*J.d*J.k)
  (J.a*J.E^2 - 2*J.d^2*J.k*J.t) (J.a*J.E^2 + 2*J.d^2*J.k*J.t)

def electricTable : Coord :=
  ![J.ES + 2*(J.aS/(2*J.a))*J.E - (J.d^2*J.tX - 2*J.x*J.t)/J.a,
    2*J.D - 2*(J.d^2*J.k*J.w + (J.d^2*J.kX-2*J.x*J.k)/2)/J.a - J.E*J.p,
    J.d*(J.d^2*J.h*J.t/J.a - 2*J.E*J.w - J.EX - 2*J.kS),0]

set_option maxHeartbeats 1000000 in
theorem electric_eq (ha : J.a ≠ 0) :
    J.jet.current J.F J.dF = J.electricTable := by
  ext i
  simp only [MetricJet.current,J.gamma_eq ha]
  simp only [jet,g,metricTable_inv ha]
  fin_cases i <;>
    simp [Fin.sum_univ_four,electricTable,upper,F,dF,form,dualTable] <;>
    field_simp <;> ring

set_option maxHeartbeats 1500000 in
theorem stress_eq (ha : J.a ≠ 0) : stress J.g J.F = J.maxwellTable := by
  ext i j
  simp only [stress,raised,g,metricTable_inv ha,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [F,form,maxwellTable,symmetricTable,metricTable,dualTable] <;> field_simp <;> ring

end Coefficients

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
