module

public import NullPenrose.Restart.ExtensionInitialComplete
public import NullPenrose.Restart.ExtensionVacuum

/-!
# Characteristic leg with arbitrary smooth seed and unaltered corner values and derivatives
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


namespace Initial

/-- Solve the four constraints from a single cut in the two overlapping
angular charts. No field equation, even at the cut, is required of the
initial smooth extension. The constraints specify second derivatives. -/
theorem solve (S : Initial ν O D G A) :
    ∃ I K H T, I ⊆ O ∧ K ⊆ D ∧ Strip ν I K H T ∧
      DataEquations 0 1 ν I K H T ∧ FixedJets K G A H T := by
  obtain ⟨I₁,K₁,G₁,hi₁,hk₁,R₁,hf,e₁⟩ := S.focusing
  obtain ⟨I₂,K₂,A₂,hi₂,hk₂,R₂,hf',he,e₂⟩ := R₁.electric_field hf
  obtain ⟨I,K,H,hi,hk,R,h,e⟩ := R₂.complete hf' he
  have eq₂ := (e₁.restrict hk₂).trans e₂
  exact ⟨I,K,H,A₂,(hi.trans hi₂).trans hi₁,(hk.trans hk₂).trans hk₁,
    R,h,(eq₂.restrict hk).trans e⟩

theorem solve_zero (S : Initial ν O D G 0) :
    ∃ I K H, I ⊆ O ∧ K ⊆ D ∧ Strip ν I K H 0 ∧
      DataEquations 0 1 ν I K H 0 ∧ FixedJets K G 0 H 0 := by
  obtain ⟨I₁,K₁,G₁,hi₁,hk₁,R₁,hf,e₁⟩ := S.focusing
  obtain ⟨I,K,H,hi,hk,R,h,e⟩ := R₁.complete hf (zero_electric _ _ _)
  exact ⟨I,K,H,hi.trans hi₁,hk.trans hk₁,R,h,(e₁.restrict hk).trans e⟩

end Initial

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
