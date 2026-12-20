module

public import NullPenrose.Restart.ExtensionNormalizePositive
public import NullPenrose.Restart.ExtensionNormalizeNatural

/-!
# Normalizing the continuation of upper characteristic data

Starting with a smooth continuation across the terminal cut, impose
the algebraic null gauge, affine parameter and longitudinal potential
conditions on a common open strip. The only shrinking concerns openness
of invertibility and positivity. No equation on the new side is assumed.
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

/-- The transformed fields on the entire adjusted strip. On its known
side they agree throughout a full transverse neighborhood. -/
theorem normalize_explicit (s : GaugeExtension.UpperFields ν O D G A) :
    ∃ I K, I ⊆ O ∧ K ⊆ D ∧
      Strip ν I K (fun i => Adjust.metric (G i)) (fun i => Adjust.potential (A i)) ∧
      Agrees I K G A (fun i => Adjust.metric (G i)) (fun i => Adjust.potential (A i)) := by
  obtain ⟨I,K,hi,hk,w,hu⟩ := Adjust.common_window s
  have hg := fun i => Adjust.metric_smooth (s.metric i)
  have ha := fun i => Adjust.potential_smooth (s.potential i)
  have h := (Adjust.agrees s).restrict hi hk
  have h₁ := past_mono hi hk
  refine ⟨I,K,hi,hk,?_,h⟩
  refine ⟨w.zero,⟨axes.flip,w.opened,w.window,w.covers,hg,
    fun i => Adjust.symmetric (s.symmetric i),ha,?_,?_⟩,?_,?_,?_,?_⟩
  · intro i p hp
    exact Adjust.block (s.symmetric i) hp.1 (hu i p hp).1
  · exact fun i _ hp => Adjust.affine (s.metric i) hp.1
  · exact fun i j p hp h₀ ht => Adjust.natural s i j p hp h₀ (hi ht)
  · exact fun i p hp => (hu i p hp).2
  · exact fun i _ hp => Adjust.tangent hp.1 (A i)
  exact h.equations w s.metric hg s.potential ha
    (fun i p hp => (s.block i p (h₁ hp)).unit) (fun i p hp => s.equations i p (h₁ hp))

theorem normalize (s : GaugeExtension.UpperFields ν O D G A) :
    ∃ I K H T, I ⊆ O ∧ K ⊆ D ∧ Strip ν I K H T ∧ Agrees I K G A H T := by
  obtain ⟨I,K,hi,hk,h,e⟩ := normalize_explicit s
  exact ⟨I,K,_,_,hi,hk,h,e⟩

end Continuation

end NullPenrose.ShearedFit.RN.Pulse.Development
