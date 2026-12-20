module

public import NullPenrose.Restart.ExtensionFocusing
public import NullPenrose.Restart.ExtensionGauss

/-!
# Restore the source-free electric constraint without changing the optical equation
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


open ExtensionGauss (repair)

namespace Strip
variable (S : Strip ν O D G A)
include S

lemma repair_strip {f : Reading} (hf : ScalarSolution O D f) :
    let T := fun i => repair (A i) (f i)
    Strip ν O D G T ∧ Agrees O D G A G T := by
  have h : Agrees O D G A G (fun i => repair (A i) (f i)) := by
    intro i p ht h₀ hp
    have he : f i p = 0 := hf.past i ⟨ht,h₀,hp⟩
    exact ⟨rfl,(ExtensionGauss.vanishes (A i) he).symm⟩
  refine ⟨S.replace S.frame (fun i => ExtensionGauss.smooth (S.patch.potential i) (hf.smooth i))
    (ExtensionGauss.natural S.patch.opened S.natural hf.natural) S.positive ?_ h,h⟩
  intro i p hp
  rw [ExtensionGauss.same _ _ hp.1,S.tangent i p hp]

theorem electric_field (he : Focused ν O D G A) :
    ∃ I K T, I ⊆ O ∧ K ⊆ D ∧ Strip ν I K G T ∧ Focused ν I K G T ∧
      Electric I K G T ∧ Agrees I K G A G T := by
  have ha : Profile O D (fun i p => -current4 (G i) (exterior (A i)) p 1) :=
    ⟨fun i _ hp => (S.initial.current_smooth i hp).neg,fun _ _ _ hp hu ht =>
      congrArg Neg.neg (S.initial.current_same hp hu ht)⟩
  obtain ⟨I,K,f,w,hi,hk,hf,hl⟩ := profile_lin ha S.expansion_profile
    (fun i p hp => neg_eq_zero.mpr (S.past i p hp).1.gauss) S.window
  have R := S.restrict w hi hk
  have H := R.repair_strip hf
  refine ⟨I,K,_,hi,hk,H.1,?_,?_,H.2⟩
  · intro i p hp
    rw [ExtensionGauss.focus (R.frame i) (R.patch.potential i) (hf.smooth i) hp]
    exact he i p (strip_mono 0 1 hi hk hp)
  intro i p hp
  rw [ExtensionGauss.current (R.frame i) (R.patch.potential i) (hf.smooth i) hp,
    hl i p hp,add_neg_cancel]

end Strip

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
