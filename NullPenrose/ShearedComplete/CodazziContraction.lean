module

public import NullPenrose.ShearedComplete.ShapeTransport

/-!
# Covariance of the Codazzi contraction

The trace subtraction is folded into the differentiated endomorphism.
This makes the contraction transform as a one-form under a general
invertible coframe, including its angular velocity.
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
open NullPenrose.NullConstraints

namespace Parallel

def reduced (B : M2) : M2 := B - Matrix.trace B • (1 : M2)

def contracted (M : M2) (Y : Jet) (k : Fin 2) : ℝ :=
  ∑ i, (inverse M * reduced (Y i)) i k

lemma codazzi_reduced (B : M2) (dB Γ : Jet) (j : Fin 2) :
    codazzi B dB Γ j = ∑ i, reduced (covariantShape B dB Γ i) i j := by
  simp only [codazzi, reduced, Matrix.sub_apply, trace_covariant, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib]
  simp [Matrix.one_apply]

lemma reduced_conjugate {M : M2} (hm : M.det ≠ 0) (A : M2) :
    reduced (inverse M * A * M) = inverse M * reduced A * M := by
  have ht : Matrix.trace (inverse M * A * M) = Matrix.trace A := by
    rw [Matrix.trace_mul_cycle, inverse_right _ hm, Matrix.one_mul]
  rw [reduced, reduced, ht, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, inverse_left _ hm]

lemma covariant_contraction {M : M2} (hm : M.det ≠ 0) (B : M2) (dB Γ Y : Jet)
    (h : ∀ i, covariantShape B dB Γ i = inverse M * Y i * M) (j : Fin 2) :
    codazzi B dB Γ j = contracted M Y 0 * M 0 j + contracted M Y 1 * M 1 j := by
  rw [codazzi_reduced, contracted,contracted]
  simp only [Fin.sum_univ_two,h,reduced_conjugate hm]
  rw [Matrix.mul_apply (i := 0), Matrix.mul_apply (i := 1)]
  simp only [Fin.sum_univ_two]
  ring

lemma inverse_entry (M : M2) (i j : Fin 2) : inverse M i j = tinv M i j := by
  fin_cases i <;> fin_cases j <;> simp [inverse, adj, tinv, cof, div_eq_mul_inv,mul_comm]

lemma spin_eval {M : M2} (hm : M.det ≠ 0) (D : Jet) (j : Fin 2) :
    tinv M 0 j * spin M D 0 + tinv M 1 j * spin M D 1 = omF M (D 0) (D 1) j := by
  fin_cases j <;> simp [tinv,cof,spin,conn,omF] <;> field_simp <;>
    rw [Matrix.det_fin_two] <;> ring

lemma contracted_frame {M A : M2} (hm : M.det ≠ 0) (D dA : Jet) (ha : A 1 0 = A 0 1)
    (k : Fin 2) :
    contracted M (frameCovariant A dA (spin M D)) k =
      betaF M (D 0) (D 1) A (dA 0) (dA 1) k := by
  simp only [contracted, reduced, frameCovariant, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.add_apply,Matrix.smul_apply, smul_eq_mul,Matrix.trace,Matrix.diag_apply,
    Fin.sum_univ_two, inverse_entry]
  fin_cases k <;> simp [Matrix2x2.J,Matrix.one_apply,ha,betaF,fder,← spin_eval hm D] <;> ring

lemma codazzi_eq {M V : M2} (hm : M.det ≠ 0) (hv : (V * inverse M)ᵀ = V * inverse M)
    (D H : Jet) :
    codazzi (inverse M * V) (coordinateJet M V D H) (connection M D) =
    betaC M (D 0) (D 1) (V * inverse M) (opticalJet M V D H 0) (opticalJet M V D H 1) := by
  have ha : (V * inverse M) 1 0 = (V * inverse M) 0 1 :=
    congrArg (fun B : M2 => B 0 1) hv
  ext j
  rw [covariant_contraction hm _ _ _ _ (change_frame hm D H), contracted_frame hm D _ ha,
    contracted_frame hm D _ ha]
  rfl

end Parallel


end

end NullPenrose.ShearedFit
