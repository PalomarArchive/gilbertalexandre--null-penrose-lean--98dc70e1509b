module

public import NullPenrose.Restart.ExtensionNormalizeData

/-!
# Invariance of the null plane and the angular projection

A stereographic change fixes both null coordinates and both coordinate
vectors. The plane and the angular projection are therefore natural.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
    {G H : MetricFamily} {A T : PotentialFamily}
    {g g' : Coord → Mat} {a a' : Coord → Coord}
    {p : Coord} {i j : Bool} {b c : Index}

set_option maxHeartbeats 600000

namespace Adjust

lemma angular_iff (hp : p ∈ Stereo.domain i j)
    (h : jacMat (Φ i j) p b c ≠ 0) : b ∈ screen 0 1 ↔ c ∈ screen 0 1 := by
  constructor
  · intro hb
    refine mem_screen.mpr ⟨?_,?_⟩
    · intro h'
      exact h (by rw [h',axes.flip.jac_col hp,ite_eq_right (mem_screen.mp hb).1])
    · intro h'
      exact h (by rw [h',axes.jac_col hp,ite_eq_right (mem_screen.mp hb).2])
  intro hc
  exact by_contradiction fun hb => h (axes.flip.jac_angular i j p hc hb)

lemma pull_screenPart (hp : p ∈ Stereo.domain i j) (M : Mat) :
    Rechart.pull (jacMat (Φ i j) p) (screenPart M) =
      screenPart (Rechart.pull (jacMat (Φ i j) p) M) := by
  ext r s
  rw [Rechart.pull_apply,screenPart,screenPart,of_apply,Rechart.pull_apply]
  by_cases h : r ∈ screen 0 1 ∧ s ∈ screen 0 1
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hk : jacMat (Φ i j) p k r = 0
    · rw [hk,zero_mul,zero_mul,zero_mul]
    by_cases hl : jacMat (Φ i j) p l s = 0
    · rw [hl,mul_zero,zero_mul,zero_mul]
    rw [of_apply,ite_eq_left ⟨(angular_iff hp hk).mpr h.1,(angular_iff hp hl).mpr h.2⟩]
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  by_cases hk : jacMat (Φ i j) p k r = 0
  · rw [hk,zero_mul,zero_mul]
  by_cases hl : jacMat (Φ i j) p l s = 0
  · rw [hl,mul_zero,zero_mul]
  rw [of_apply,ite_eq_right (fun hk' => h ⟨(angular_iff hp hk).mp hk'.1,
    (angular_iff hp hl).mp hk'.2⟩),mul_zero]

lemma pull_dualPlane (i j : Bool) (p : Coord) (r : ℝ) :
    Rechart.pull (jacMat (Φ i j) p) (dualPlane r) = dualPlane r := by
  ext b c
  simp [Rechart.pull_apply,dualPlane,mul_add,Finset.sum_add_distrib,mul_ite,ite_mul,
    axes.jac_row,axes.flip.jac_row]

lemma pull_single (i j : Bool) (p : Coord) (r : ℝ) :
    (jacMat (Φ i j) p)ᵀ *ᵥ (Pi.single 1 r : Coord) = Pi.single 1 r := by
  ext b
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,axes.jac_row]

lemma pull_rate (hp : p ∈ Stereo.domain i j) (M : Mat) :
    Rechart.pull (jacMat (Φ i j) p) M 1 1 = M 1 1 := by
  simp [Rechart.pull_apply,axes.jac_col hp]

end Adjust

end Continuation

end NullPenrose.ShearedFit.RN.Pulse.Development
