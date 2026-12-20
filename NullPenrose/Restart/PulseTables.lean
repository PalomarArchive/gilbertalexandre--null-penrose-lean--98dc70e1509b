module

public import NullPenrose.Restart.PulseCoordinateJet

/-!
# Normal-chart coefficients of the metric and field at the sheet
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

/-!
At the center of a stereographic chart the angular metric of the unit
sphere is Euclidean with vanishing first derivatives. The height is x,
its gradient is (d,0), and its Hessian is minus x times the identity.
We keep d signed and never divide by it.
-/

structure Coefficients where
  x : ℝ
  d : ℝ
  a : ℝ
  aS : ℝ
  aX : ℝ
  aSS : ℝ
  aSX : ℝ
  aXX : ℝ
  p : ℝ
  pS : ℝ
  pX : ℝ
  w : ℝ
  wS : ℝ
  wX : ℝ
  h : ℝ
  hS : ℝ
  hX : ℝ
  k : ℝ
  kS : ℝ
  kX : ℝ
  E : ℝ
  ES : ℝ
  EX : ℝ
  t : ℝ
  tS : ℝ
  tX : ℝ
  ν : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ

namespace Coefficients

def tensor (l b c e f h : ℝ) : Mat :=
  !![l,0,b,c;0,0,0,0;b,0,e,f;c,0,f,h]

def plane (a : ℝ) : Mat := tensor 0 0 0 a 0 a

def form (u v w y z : ℝ) : Mat :=
  !![0,u,v,w;-u,0,y,z;-v,-y,0,0;-w,-z,0,0]

variable (J : Coefficients)

def g : Mat := metricTable 0 J.a

def F : Mat := form J.E (J.t*J.d) 0 (J.k*J.d) 0

def dF : Index → Mat :=
  ![form J.ES (J.tS*J.d) 0 (J.kS*J.d) 0,
    form (-2*J.D) ((J.kS+J.EX)*J.d) 0 0 0,
    form (J.EX*J.d) (J.tX*J.d^2-J.x*J.t) 0 (J.kX*J.d^2-J.x*J.k) 0,
    form 0 0 (-J.x*J.t) 0 (-J.x*J.k)]

def dg : Index → Mat :=
  ![plane J.aS,
    tensor 0 (2*J.w*J.d) 0 (J.a*J.p+J.d^2*J.h) 0 (J.a*J.p-J.d^2*J.h),
    plane (J.aX*J.d),0]

def d01 : Mat := tensor 0 (2*J.wS*J.d) 0
  (J.aS*J.p+J.a*J.pS+J.d^2*J.hS) 0 (J.aS*J.p+J.a*J.pS-J.d^2*J.hS)

def d11 : Mat := tensor (2*J.A) (2*J.B*J.d) 0 (2*J.C*J.a) 0 (2*J.C*J.a)

def d12 : Mat := tensor 0 (2*(J.wX*J.d^2-J.x*J.w)) 0
  (J.d*(J.pX*J.a+J.p*J.aX+J.hX*J.d^2-2*J.h*J.x)) 0
  (J.d*(J.pX*J.a+J.p*J.aX-J.hX*J.d^2+2*J.h*J.x))

def d13 : Mat := tensor 0 0 (-2*J.x*J.w) 0 (-2*J.x*J.h*J.d) 0

def ddg : Index → Index → Mat :=
  ![![plane J.aSS,J.d01,plane (J.aSX*J.d),0],
    ![J.d01,J.d11,J.d12,J.d13],
    ![plane (J.aSX*J.d),J.d12,plane (J.aXX*J.d^2-J.x*J.aX-J.a),0],
    ![0,J.d13,0,plane (-J.x*J.aX-J.a)]]

def jet : MetricJet := ⟨J.g,J.dg,J.ddg⟩

theorem invertible (ha : J.a ≠ 0) : IsUnit J.g := by
  rw [Matrix.isUnit_iff_isUnit_det,g,metricTable_det,isUnit_iff_ne_zero]
  exact neg_ne_zero.mpr (pow_ne_zero 2 ha)

theorem symmetric : J.gᵀ = J.g := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem alternating : J.Fᵀ = -J.F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F,form]

theorem closed (i j k : Index) : J.dF i j k + J.dF j k i + J.dF k i j = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [dF,form] <;> ring


def upper : Index → Mat :=
  ![!![0,0,J.d*J.w,0;0,0,0,0;
      J.d*J.w,0,(J.a*J.p+J.d^2*J.h)/2,0;
      0,0,0,(J.a*J.p-J.d^2*J.h)/2],
    !![0,0,0,0;0,0,-J.d*J.w,0;0,-J.d*J.w,J.aS/2,0;0,0,0,J.aS/2],
    !![0,J.d*J.w/J.a,J.aS/(2*J.a),0;
      J.d*J.w/J.a,0,(J.a*J.p+J.d^2*J.h)/(2*J.a),0;
      J.aS/(2*J.a),(J.a*J.p+J.d^2*J.h)/(2*J.a),J.aX*J.d/(2*J.a),0;
      0,0,0,-J.aX*J.d/(2*J.a)],
    !![0,0,0,J.aS/(2*J.a);0,0,0,(J.a*J.p-J.d^2*J.h)/(2*J.a);
      0,0,0,J.aX*J.d/(2*J.a);
      J.aS/(2*J.a),(J.a*J.p-J.d^2*J.h)/(2*J.a),J.aX*J.d/(2*J.a),0]]

def changeInverse : Index → Mat :=
  ![plane (-J.aS/J.a^2),
    !![0,0,0,0;0,0,2*J.d*J.w/J.a,0;
      0,2*J.d*J.w/J.a,-(J.a*J.p+J.d^2*J.h)/J.a^2,0;
      0,0,0,-(J.a*J.p-J.d^2*J.h)/J.a^2],
    plane (-J.aX*J.d/J.a^2),0]

set_option maxHeartbeats 1500000 in
theorem gamma_eq (ha : J.a ≠ 0) : J.jet.gamma = J.upper := by
  ext k i j
  simp only [MetricJet.gamma,jet,g,metricTable_inv ha,Matrix.of_apply,Fin.sum_univ_four]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [dg,upper,dualTable,plane,tensor] <;> ring

set_option maxHeartbeats 1500000 in
theorem variation_eq (ha : J.a ≠ 0) : J.jet.variation = J.changeInverse := by
  ext k i j
  simp only [MetricJet.variation,jet,g,metricTable_inv ha,Matrix.neg_apply,
    Matrix.mul_apply,Fin.sum_univ_four]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [dg,changeInverse,dualTable,plane,tensor] <;> ring

end Coefficients

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
