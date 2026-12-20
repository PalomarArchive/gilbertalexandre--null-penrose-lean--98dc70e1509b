module

public import NullPenrose.Restart.ExtensionFocusing
public import NullPenrose.Restart.ExtensionInitialJets

/-!
# Short characteristic constraints with prescribed corner jet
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


open ExtensionMomentum (theta Frame adjust cross)
open ExtensionFocus (vary)
open ExtensionGauss (repair)

namespace Initial
variable (S : Initial ν O D G A)
include S

lemma patch_of (B : ∀ i, Frame (H i) (strip O D)) (ht : ∀ i, ContDiff ℝ ∞ (T i))
    (hn : Natural 0 1 O H T) (hr : ScreenPositive 0 1 O D H)
    (ha : ∀ i, ∀ p ∈ strip O D, T i p 1 = 0) : Initial ν O D H T :=
  ⟨S.zero,⟨S.patch.axes,S.patch.opened,S.patch.window,S.patch.covers,
    fun i => (B i).smooth,fun i => (B i).symmetric,ht,fun i => (B i).block,
    fun i => (B i).affine⟩,hn,hr,ha⟩

lemma expansion_profile : Profile O D (fun i => theta (G i)) :=
  ⟨fun i _ hp => S.theta_smooth i hp,S.theta_same⟩

theorem focusing :
    ∃ I K H, I ⊆ O ∧ K ⊆ D ∧ Initial ν I K H A ∧ Focused ν I K H A ∧ FixedJets K G A H A := by
  have ha : Profile O D (fun i p => EinsteinResidual (G i) (A i) ν p 1 1) :=
    ⟨fun i _ hp => S.residual_smooth i hp 1 1,S.focus_same⟩
  have hc : Profile O D (fun i p => stress (G i p) (exterior (A i) p) 1 1) :=
    ⟨fun i _ hp => S.stress_smooth i hp,S.stress_same⟩
  obtain ⟨I,K,f,w,hi,hk,hf,h₁,_,he⟩ := initial_focus ha S.expansion_profile hc S.window
  have R := S.restrict w hi hk
  refine ⟨I,K,fun i => vary (G i) (f i),hi,hk,?_,?_,
    hf.focus_jets w.window h₁ S.patch.metric A⟩
  · exact R.patch_of (fun i => ExtensionFocus.frame (R.frame i) (hf.smooth i)) R.patch.potential
      (vary_natural w.opened R.natural hf.natural) (vary_positive R.positive f) R.tangent
  intro i p hp
  rw [ExtensionFocus.residual (R.frame i) (hf.smooth i) _ ν hp]
  exact he i p hp

theorem electric_field (he : Focused ν O D G A) :
    ∃ I K T, I ⊆ O ∧ K ⊆ D ∧ Initial ν I K G T ∧ Focused ν I K G T ∧
      Electric I K G T ∧ FixedJets K G A G T := by
  have ha : Profile O D (fun i p => -current4 (G i) (exterior (A i)) p 1) :=
    ⟨fun i _ hp => (S.current_smooth i hp).neg,fun _ _ _ hp hu ht =>
      congrArg Neg.neg (S.current_same hp hu ht)⟩
  obtain ⟨I,K,f,w,hi,hk,hf,_,hl⟩ := initial_lin ha S.expansion_profile S.window
  have R := S.restrict w hi hk
  refine ⟨I,K,fun i => repair (A i) (f i),hi,hk,?_,?_,?_,hf.electric_jets G S.patch.potential⟩
  · refine R.patch_of R.frame (fun i => ExtensionGauss.smooth (R.patch.potential i) (hf.smooth i))
      (ExtensionGauss.natural w.opened R.natural hf.natural) R.positive ?_
    intro i p hp
    rw [ExtensionGauss.same _ _ hp.1,R.tangent i p hp]
  · intro i p hp
    rw [ExtensionGauss.focus (R.frame i) (R.patch.potential i) (hf.smooth i) hp]
    exact he i p (strip_mono 0 1 hi hk hp)
  intro i p hp
  rw [ExtensionGauss.current (R.frame i) (R.patch.potential i) (hf.smooth i) hp,
    hl i p hp,add_neg_cancel]

end Initial

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
