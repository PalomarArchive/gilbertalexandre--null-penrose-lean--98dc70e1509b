module

public import NullPenrose.Restart.ExtensionChange

/-!
# Transformation of the four uncorrected constraint residuals
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg
open TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
variable {G H J : MetricFamily} {A T W : PotentialFamily}
variable {p : Coord} {i j : Bool}


open ExtensionMomentum (theta cross)

lemma pull_11 (h : p ∈ Stereo.domain i j) (M : Mat) :
    Rechart.pull (jacMat (Φ i j) p) M 1 1 = M 1 1 := by
  simp [Rechart.pull_apply,axes.jac_col h]

lemma pull_1i (h : p ∈ Stereo.domain i j) (M : Mat) (k : Index) (hk : k ∈ screen 0 1) :
    Rechart.pull (jacMat (Φ i j) p) M 1 k =
      ∑ a ∈ screen 0 1, jacMat (Φ i j) p a k * M 1 a := by
  have hh : screen 0 1 = {2,3} := by decide
  rw [hh] at hk ⊢
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl <;>
    simp [Rechart.pull_apply,axes.jac_col h,Fin.sum_univ_four,axes.jac_row,axes.flip.jac_row]

def AngularForm (O : Set ℝ) (X : Bool → Coord → Coord) :=
  ∀ ⦃i j p⦄, p ∈ Stereo.domain i j → p 0 = 0 → p 1 ∈ O → ∀ k ∈ screen 0 1,
    X i p k = ∑ a ∈ screen 0 1, jacMat (Φ i j) p a k * X j (Φ i j p) a

namespace Initial
variable (S : Initial ν O D G A)
include S

lemma stress_same : Same O (fun i p => stress (G i p) (exterior (A i) p) 1 1) := by
  intro i j p h hu ht
  dsimp only
  rw [S.flux_pull h hu ht,pull_11 h]

lemma focus_same : Same O (fun i p => EinsteinResidual (G i) (A i) ν p 1 1) := by
  intro i j p h hu ht
  change remaining (G i) (A i) ν p 1 1 = _
  rw [S.remaining_pull h hu ht,pull_11 h]
  rfl

lemma mixed_change : AngularForm O (fun i p => EinsteinResidual (G i) (A i) ν p 1) := by
  intro i j p h hu ht k hk
  change remaining (G i) (A i) ν p 1 k = _
  rw [S.remaining_pull h hu ht,pull_1i h _ k hk]
  rfl

lemma cross_same : Same O (fun i => cross (G i) (A i) ν) := by
  intro i j p h hu ht
  change angularTrace 0 1 (G i p) (remaining (G i) (A i) ν p) = _
  rw [S.remaining_pull h hu ht]
  exact S.patch.axes.trace h (S.patch.block i p ⟨hu,ht,S.window.contains h⟩)
    (S.patch.block j _ (S.patch.axes.strip_change h hu ht (subset_closure.trans (S.patch.covers j))))
    (S.rechart h hu ht).here _

end Initial

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
