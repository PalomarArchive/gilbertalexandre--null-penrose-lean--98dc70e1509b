module

public import NullPenrose.Restart.ExtensionThroughCut

/-!
# Preservation of vanishing potential on the continued characteristic leg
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


lemma Adjust.potential_zero : Adjust.potential 0 = 0 := by
  funext p k
  simp [Adjust.potential,freeze]

lemma zero_electric (O : Set ℝ) (D : Set Plane) (G : MetricFamily) : Electric O D G 0 := by
  intro i p _
  simp [current4,exterior,pd]

/-- The vacuum construction can omit the Gauss correction, leaving the
four-potential zero on the entire ambient strip. -/
theorem extend_zero (S : Stereo.GaugeExtension.UpperFields ν O D G 0) :
    ∃ I K H, I ⊆ O ∧ K ⊆ D ∧ Strip ν I K H 0 ∧
      DataEquations 0 1 ν I K H 0 ∧ Agrees I K G 0 H 0 := by
  obtain ⟨I₀,K₀,hi₀,hk₀,R₀,e₀⟩ := normalize_explicit S
  have hz : (fun i => Adjust.potential ((0 : PotentialFamily) i)) = 0 :=
    funext fun _ => Adjust.potential_zero
  rw [hz] at R₀ e₀
  obtain ⟨I₁,K₁,G₁,hi₁,hk₁,R₁,hf,e₁⟩ := R₀.focusing
  obtain ⟨I,K,H,hi,hk,R,h,e⟩ := R₁.complete hf (zero_electric _ _ _)
  have eq₁ := (e₀.restrict hi₁ hk₁).trans e₁
  exact ⟨I,K,H,(hi.trans hi₁).trans hi₀,(hk.trans hk₁).trans hk₀,
    R,h,(eq₁.restrict hi hk).trans e⟩

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
