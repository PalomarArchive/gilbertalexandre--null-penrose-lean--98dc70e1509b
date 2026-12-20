module

public import NullPenrose.Restart.ExtensionNormalize
public import NullPenrose.Restart.ExtensionTransverse

/-!
# Smooth continuation of both null Einstein–Maxwell constraints and their corner data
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


/-- Extend the prescribed characteristic data through the terminal sphere.
The output strip may be shorter. The new representatives agree throughout
the open old side and therefore have the same jets of every order at the cut. -/
theorem extend (S : Stereo.GaugeExtension.UpperFields ν O D G A) :
    ∃ I K H T, I ⊆ O ∧ K ⊆ D ∧ Strip ν I K H T ∧
      DataEquations 0 1 ν I K H T ∧ Agrees I K G A H T := by
  obtain ⟨I₀,K₀,G₀,A₀,hi₀,hk₀,R₀,e₀⟩ := normalize S
  obtain ⟨I₁,K₁,G₁,hi₁,hk₁,R₁,hf,e₁⟩ := R₀.focusing
  obtain ⟨I₂,K₂,A₂,hi₂,hk₂,R₂,hf',he,e₂⟩ := R₁.electric_field hf
  obtain ⟨I,K,H,hi,hk,R,h,e⟩ := R₂.complete hf' he
  have eq₁ := (e₀.restrict hi₁ hk₁).trans e₁
  have eq₂ := (eq₁.restrict hi₂ hk₂).trans e₂
  exact ⟨I,K,H,A₂,((hi.trans hi₂).trans hi₁).trans hi₀,
    ((hk.trans hk₂).trans hk₁).trans hk₀,R,h,(eq₂.restrict hi hk).trans e⟩

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
