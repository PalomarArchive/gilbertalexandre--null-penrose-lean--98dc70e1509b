module

public import NullPenrose.ShearedComplete.MetricCodazzi

/-!
# The metric connection in a moving coframe

Solving the first structure equations gives a connection in coordinates.
Metric compatibility and vanishing torsion identify it with the Levi-Civita
formula. This also identifies its covariant derivative of the shape tensor.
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

def spin (M : M2) (D : Jet) (i : Fin 2) : ℝ := conn M (D 0) (D 1) i

def derivative (M : M2) (D : Jet) (i : Fin 2) : M2 :=
  D i + spin M D i • (Matrix2x2.J * M)

def connection (M : M2) (D : Jet) : Jet := fun i => inverse M * derivative M D i

def torsionFree (Γ : Jet) : Prop := ∀ i j k, Γ i j k = Γ k j i

lemma levi_unique {g : M2} (hg : g.det ≠ 0) (hgt : gᵀ = g) {dg Γ : Jet}
    (ht : torsionFree Γ) (hc : ∀ i, dg i = (Γ i)ᵀ * g + g * Γ i) :
    leviCivita g dg = Γ := by
  have he (i : Fin 2) : dg i = (g * Γ i)ᵀ + g * Γ i := by
    rw [hc, Matrix.transpose_mul, hgt]
  have hs (a i k : Fin 2) : (g * Γ i) a k = (g * Γ k) a i := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [ht i 0 k,ht i 1 k]
  have hpair (a i k : Fin 2) :
      dg i a k + dg k a i - dg a i k = 2 * (g * Γ i) a k := by
    simp only [he,Matrix.add_apply,Matrix.transpose_apply]
    rw [hs a k i,hs i k a,hs k i a]
    ring
  funext i
  ext j k
  have hv := congrArg (fun X : M2 => X j k)
    (show inverse g * (g * Γ i) = Γ i by
      rw [← Matrix.mul_assoc,inverse_left _ hg, Matrix.one_mul])
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hv
  simp only [leviCivita,Matrix.of_apply,Fin.sum_univ_two,hpair]
  linarith only [hv]

variable {M : M2} (hm : M.det ≠ 0) (D : Jet)
include hm

lemma derivative_symm (i j k : Fin 2) : derivative M D i j k = derivative M D k j i := by
  have h0 := (structure_eq (Θ₀ := D 0) (Θ₁ := D 1) hm).1
  have h1 := (structure_eq (Θ₀ := D 0) (Θ₁ := D 1) hm).2
  simp only [wedgeC,cdθ,NullConstraints.row] at h0 h1
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [derivative,spin,Matrix2x2.J,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>
    linarith only [h0,h1]

lemma torsion_free : torsionFree (connection M D) := by
  intro i j k
  simp only [connection,Matrix.mul_apply,Fin.sum_univ_two]
  rw [derivative_symm hm D i 0 k,derivative_symm hm D i 1 k]

lemma connection_action (i : Fin 2) : M * connection M D i = derivative M D i := by
  rw [connection,← Matrix.mul_assoc,inverse_right _ hm,Matrix.one_mul]

omit hm in
lemma skew_turn (M : M2) :
    (Matrix2x2.J * M)ᵀ * M + Mᵀ * (Matrix2x2.J * M) = 0 := by
  have he : Matrix2x2.Jᵀ = -Matrix2x2.J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix2x2.J]
  rw [Matrix.transpose_mul,he,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,neg_add_cancel]

lemma compatible (i : Fin 2) :
    metricRate M (D i) =
      (connection M D i)ᵀ * (Mᵀ * M) + (Mᵀ * M) * connection M D i := by
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, connection_action hm,
    Matrix.mul_assoc Mᵀ, connection_action hm, derivative, Matrix.transpose_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    metricRate]
  have he := congrArg (spin M D i • ·) (skew_turn M)
  rw [smul_add,smul_zero] at he
  rw [add_add_add_comm, he, add_zero]

lemma connection_eq :
    leviCivita (Mᵀ * M) (fun i => metricRate M (D i)) = connection M D :=
  levi_unique (gram_det hm) (by rw [Matrix.transpose_mul, Matrix.transpose_transpose])
    (torsion_free hm D) (compatible hm D)

end Parallel


end

end NullPenrose.ShearedFit
