module

public import NullPenrose.Characteristic.ReducedMetric

/-!
# Symmetry of the reduced Einstein source in every symmetric coordinate jet
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

lemma gamma_symm {dG : Index → Mat} (hd : ∀ i, (dG i).IsSymm) (I : Mat) (k i j : Index) :
    gamma I dG k i j = gamma I dG k j i := by
  simp only [gamma, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [add_comm, (hd l).apply i j]

lemma quadratic_symm {dG : Index → Mat} (hd : ∀ i, (dG i).IsSymm) (I : Mat) (i j : Index) :
    quadratic (gamma I dG) i j = quadratic (gamma I dG) j i := by
  simp only [quadratic, Matrix.of_apply, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [gamma_symm hd I k i j]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => mul_comm _ _

lemma trace_variation {dG : Index → Mat} {I : Mat} (hi : I.IsSymm)
    (hd : ∀ i, (dG i).IsSymm) (i j : Index) :
    (∑ k, gamma (dInv I dG j) dG k k i) = -((I * dG j) * (I * dG i)).trace / 2 := by
  have hs : (dInv I dG j).IsSymm := by
    simp only [IsSymm, dInv, transpose_neg, transpose_mul, hi.eq, (hd j).eq, Matrix.mul_assoc]
  rw [gamma_trace hs, ← Matrix.mul_assoc, ← Matrix.trace_neg, ← neg_mul]
  simp only [← Finset.sum_div, Matrix.trace, Matrix.diag_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [(hd i).apply k l]; rfl

lemma ricci_symm {dG : Index → Mat} {I : Mat} (hi : I.IsSymm)
    (hd : ∀ i, (dG i).IsSymm) (i j : Index) :
    ricciFirst I dG i j = ricciFirst I dG j i := by
  rw [ricciFirst, ricciFirst, quadratic_symm hd I i j, trace_variation hi hd,
    trace_variation hi hd, Matrix.trace_mul_comm]
  congr 2
  exact Finset.sum_congr rfl fun k _ => gamma_symm hd _ k i j

lemma stress_symm {G I : Mat} (hg : G.IsSymm) (hi : I.IsSymm) (F : Mat) :
    (stressFirst G I F).IsSymm := by
  rw [IsSymm, stressFirst, transpose_smul, transpose_sub, transpose_smul, hg.eq,
    transpose_mul, transpose_transpose, transpose_mul, hi.eq, Matrix.mul_assoc F I Fᵀ]

theorem rhsG_symm (B : GaugeData) (ν : ℝ) (p : Coord) {G I : Mat} (A : Coord)
    {dG : Index → Mat} (dA : Mat) (hg : G.IsSymm) (hi : I.IsSymm)
    (hd : ∀ i, (dG i).IsSymm) (i j : Index) :
    B.rhsG ν p G I A dG dA i j = B.rhsG ν p G I A dG dA j i := by
  rw [rhsG, rhsG, ricci_symm hi hd i j, hg.apply i j, (stress_symm hg hi _).apply i j]
  ring

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
