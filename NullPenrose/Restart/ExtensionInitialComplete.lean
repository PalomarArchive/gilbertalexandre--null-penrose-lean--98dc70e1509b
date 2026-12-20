module

public import NullPenrose.Restart.ExtensionInitialScalar

/-!
# Completion of the short leg from the momentum and trace equations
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


open ExtensionMomentum (adjust cross)

namespace Initial
variable (S : Initial ν O D G A)
include S

lemma adjust_strip {X : PotentialFamily} {w : Reading} (hs : ∀ i, ContDiff ℝ ∞ (X i))
    (hx : OneForm O X) (hp : ∀ i, EqOn (X i) 0 (face D)) (hw : Start O D w) :
    let H := fun i => adjust (G i) (X i) (w i)
    Initial ν O D H A ∧ FixedJets D G A H A := by
  exact ⟨S.patch_of (fun i => (S.frame i).adjust (hs i) (hw.smooth i)) S.patch.potential
    (adjust_natural S.patch.opened S.natural hx hw.natural) (adjust_positive S.positive X w)
    S.tangent,hw.adjust_jets S.patch.metric hs hp A⟩

lemma trace_profile : Profile O D (fun i p => -cross (G i) (A i) ν p / 2) :=
  ⟨fun i _ hp => (S.cross_smooth i hp).neg.div_const 2,fun _ _ _ hp hu ht =>
    congrArg (fun x : ℝ => -x / 2) (S.cross_same hp hu ht)⟩

theorem complete (hf : Focused ν O D G A) (he : Electric O D G A) :
    ∃ I K H, I ⊆ O ∧ K ⊆ D ∧ Strip ν I K H A ∧ DataEquations 0 1 ν I K H A ∧
      FixedJets K G A H A := by
  obtain ⟨U,V,X,hw,hu,hv,hx,hs,hp,_,hm⟩ := S.initial_momentum
  have R := S.restrict hw hu hv
  have z : Start U V 0 :=
    ⟨fun _ => contDiff_const,fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨Q,eq⟩ := R.adjust_strip hs hx hp z
  obtain ⟨I,K,w,hw',hi,hk,hw₁,_,ht⟩ := initial_lin Q.trace_profile R.expansion_profile Q.window
  have Q' := Q.restrict hw' hi hk
  obtain ⟨P,et⟩ := Q'.adjust_strip (fun _ => contDiff_const) (OneForm.zero I)
    (fun _ _ _ => rfl) hw₁
  suffices hh : DataEquations 0 1 ν I K
      (fun i => adjust (adjust (G i) (X i) 0) 0 (w i)) A from
    ⟨I,K,_,hi.trans hu,hk.trans hv,P.toStrip hh,hh,(eq.restrict hk).trans et⟩
  intro i p h
  have h₁ := strip_mono 0 1 hi hk h
  have h₂ := strip_mono 0 1 hu hv h₁
  exact ⟨(R.frame i).constraints (hs i) (hw₁.smooth i) h₁ (A i) ν
      (hf i p h₂) (he i p h₂) (hm i p h₁) (ht i p h),P.tangent i p h⟩

end Initial

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
