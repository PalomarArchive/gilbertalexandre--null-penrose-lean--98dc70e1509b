module

public import NullPenrose.ShearedComplete.MetricConnection

/-!
# Covariant differentiation in the two frames

The coordinate Weingarten map is M⁻¹V, while its orthonormal representative
is VM⁻¹. Differentiating these expressions introduces opposite commutators
with the connection.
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

namespace Parallel

/-- Twice the derivative of MᵀV, the metric rate of a parallel coframe. -/
def velocityJet (M V : M2) (D H : Jet) : Jet := fun i =>
  (2:ℝ) • ((D i)ᵀ * V + Mᵀ * H i)

/-- The coordinate derivative of VM⁻¹, for M = E and V = E′. -/
def opticalJet (M V : M2) (D H : Jet) : Jet := fun i =>
  (H i - (V * inverse M) * D i) * inverse M

/-- The coordinate derivative of M⁻¹V. -/
def coordinateJet (M V : M2) (D H : Jet) : Jet := fun i =>
  inverse M * (H i - D i * (inverse M * V))

def frameCovariant (A : M2) (dA : Jet) (w : Plane) : Jet := fun i =>
  dA i + w i • (Matrix2x2.J * A - A * Matrix2x2.J)

variable {M V : M2} (hm : M.det ≠ 0) (D H : Jet)
include hm

lemma mixed_shape_derivative (hv : (V * inverse M)ᵀ = V * inverse M) :
    shapeJet (Mᵀ * M) (metricRate M V) (fun i => metricRate M (D i))
      (velocityJet M V D H) = coordinateJet M V D H := by
  funext i
  rw [shapeJet,velocityJet,smul_smul,show (1/2:ℝ) * 2 = 1 by norm_num,
    one_smul,mixed_shape hm hv,metricRate, Matrix.add_mul, Matrix.mul_assoc (D i)ᵀ,
    ← Matrix.mul_assoc M (inverse M),inverse_right _ hm,Matrix.one_mul,add_sub_add_left_eq_sub,
    Matrix.mul_assoc Mᵀ, ← Matrix.mul_sub, ← Matrix.mul_assoc, inverse_gram hm]
  rfl

lemma change_frame (i : Fin 2) :
    covariantShape (inverse M * V) (coordinateJet M V D H) (connection M D) i =
      inverse M * frameCovariant (V * inverse M) (opticalJet M V D H) (spin M D) i * M := by
  have he : M * (inverse M * V) = V := by
    rw [← Matrix.mul_assoc,inverse_right _ hm,Matrix.one_mul]
  have hv : (V * inverse M) * M = V := by
    rw [Matrix.mul_assoc,inverse_left _ hm, Matrix.mul_one]
  have h1 : M * covariantShape (inverse M * V) (coordinateJet M V D H) (connection M D) i =
      frameCovariant (V * inverse M) (opticalJet M V D H) (spin M D) i * M := by
    rw [covariantShape,coordinateJet,Matrix.mul_sub,Matrix.mul_add,← Matrix.mul_assoc,
      inverse_right _ hm,Matrix.one_mul,← Matrix.mul_assoc M (connection M D i),
      connection_action hm,← Matrix.mul_assoc M (inverse M * V),he,connection,derivative,
      ← Matrix.mul_assoc V (inverse M),Matrix.add_mul,Matrix.smul_mul,
      Matrix.mul_assoc Matrix2x2.J M, he,Matrix.mul_add,Matrix.mul_smul,
      frameCovariant,opticalJet,Matrix.add_mul,Matrix.mul_assoc _ (inverse M) M,
      inverse_left _ hm, Matrix.mul_one,Matrix.smul_mul,Matrix.sub_mul,
      Matrix.mul_assoc Matrix2x2.J, hv, Matrix.mul_assoc (V * inverse M) Matrix2x2.J, smul_sub]
    abel
  rw [Matrix.mul_assoc (inverse M), ← h1,← Matrix.mul_assoc,inverse_left _ hm,Matrix.one_mul]

omit hm in
lemma trace_covariant (B : M2) (dB Γ : Jet) (i : Fin 2) :
    Matrix.trace (covariantShape B dB Γ i) = Matrix.trace (dB i) := by
  rw [covariantShape, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm,
    add_sub_cancel_right]

end Parallel


end

end NullPenrose.ShearedFit
