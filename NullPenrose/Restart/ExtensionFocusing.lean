module

public import NullPenrose.Restart.ExtensionMomentumODE
public import NullPenrose.Restart.ExtensionOneFormFocus
public import NullPenrose.Restart.ExtensionFocusResidual

/-!
# Continuation of the affine focusing equation across a cut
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


open ExtensionMomentum (theta Frame)
open ExtensionFocus (vary)

def Focused (ν : ℝ) (O : Set ℝ) (D : Set Plane) (G : MetricFamily)
    (A : PotentialFamily) := ∀ i, ∀ p ∈ strip O D,
  EinsteinResidual (G i) (A i) ν p 1 1 = 0

def Electric (O : Set ℝ) (D : Set Plane) (G : MetricFamily)
    (A : PotentialFamily) := ∀ i, ∀ p ∈ strip O D,
  current4 (G i) (exterior (A i)) p 1 = 0

namespace Strip
variable (S : Strip ν O D G A)
include S

theorem replace (B : ∀ i, Frame (H i) (strip O D)) (ht : ∀ i, ContDiff ℝ ∞ (T i))
    (hn : Natural 0 1 O H T) (hr : ScreenPositive 0 1 O D H)
    (ha : ∀ i, ∀ p ∈ strip O D, T i p 1 = 0) (h : Agrees O D G A H T) :
    Strip ν O D H T :=
  ⟨S.zero,⟨S.patch.axes,S.patch.opened,S.patch.window,S.patch.covers,
      fun i => (B i).smooth,fun i => (B i).symmetric,ht,fun i => (B i).block,
      fun i => (B i).affine⟩,hn,hr,ha,
    h.equations S.window S.patch.metric (fun i => (B i).smooth) S.patch.potential ht
      (fun i p hp => (S.patch.block i p (past_subset hp)).unit) S.past⟩

lemma expansion_profile : Profile O D (fun i => theta (G i)) :=
  ⟨fun i _ hp => S.initial.theta_smooth i hp,S.initial.theta_same⟩

lemma vary_strip {f : Reading} (hf : ScalarSolution O D f) :
    let H := fun i => vary (G i) (f i)
    Strip ν O D H A ∧ Agrees O D G A H A := by
  have h : Agrees O D G A (fun i => vary (G i) (f i)) A := by
    intro i p ht h₀ hp
    have he : f i p = 0 := hf.past i ⟨ht,h₀,hp⟩
    exact ⟨(ExtensionFocus.eq_of_zero (g := G i) (u := 0) (v := 1) he).symm,rfl⟩
  exact ⟨S.replace (fun i => ExtensionFocus.frame (S.frame i) (hf.smooth i)) S.patch.potential
    (vary_natural S.patch.opened S.natural hf.natural) (vary_positive S.positive f) S.tangent h,h⟩

theorem focusing :
    ∃ I K H, I ⊆ O ∧ K ⊆ D ∧ Strip ν I K H A ∧ Focused ν I K H A ∧ Agrees I K G A H A := by
  have ha : Profile O D (fun i p => EinsteinResidual (G i) (A i) ν p 1 1) :=
    ⟨fun i _ hp => S.initial.residual_smooth i hp 1 1,S.initial.focus_same⟩
  have hc : Profile O D (fun i p => stress (G i p) (exterior (A i) p) 1 1) :=
    ⟨fun i _ hp => S.initial.stress_smooth i hp,S.initial.stress_same⟩
  obtain ⟨I,K,f,w,hi,hk,hf,he⟩ := profile_focus ha S.expansion_profile hc
    (fun i p hp => (S.past i p hp).1.focus) S.window
  have R := S.restrict w hi hk
  have H := R.vary_strip hf
  refine ⟨I,K,_,hi,hk,H.1,?_,H.2⟩
  intro i p hp
  rw [ExtensionFocus.residual (R.frame i) (hf.smooth i) _ ν hp]
  exact he i p hp

end Strip

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
