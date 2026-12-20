module

public import NullPenrose.Restart.ExtensionElectric

/-!
# Solving for the remaining transverse metric derivatives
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


open ExtensionMomentum (adjust theta cross)

lemma adjust_zero {g : Coord → Mat} {X : Coord → Coord} {w : Coord → ℝ}
    (hx : X p = 0) (hw : w p = 0) : adjust g X w p = g p := by
  ext a b
  simp [adjust,ExtensionMomentum.correction,hx,hw]

namespace Strip
variable (S : Strip ν O D G A)
include S

lemma adjust_strip {X : PotentialFamily} {w : Reading} (hs : ∀ i, ContDiff ℝ ∞ (X i))
    (hx : OneForm O X) (hp : ∀ i, EqOn (X i) 0 (Past O D)) (hw : ScalarSolution O D w) :
    let H := fun i => adjust (G i) (X i) (w i)
    Strip ν O D H A ∧ Agrees O D G A H A := by
  have h : Agrees O D G A (fun i => adjust (G i) (X i) (w i)) A := by
    intro i p ht h₀ hk
    have h₁ : p ∈ Past O D := ⟨ht,h₀,hk⟩
    exact ⟨(adjust_zero (g := G i) (X := X i) (w := w i) (hp i h₁) (hw.past i h₁)).symm,rfl⟩
  exact ⟨S.replace (fun i => (S.frame i).adjust (hs i) (hw.smooth i)) S.patch.potential
    (adjust_natural S.patch.opened S.natural hx hw.natural) (adjust_positive S.positive X w)
    S.tangent h,h⟩

lemma trace_profile : Profile O D (fun i p => -cross (G i) (A i) ν p / 2) :=
  ⟨fun i _ hp => (S.initial.cross_smooth i hp).neg.div_const 2,fun _ _ _ hp hu ht =>
    congrArg (fun x : ℝ => -x / 2) (S.initial.cross_same hp hu ht)⟩

theorem complete (hf : Focused ν O D G A) (he : Electric O D G A) :
    ∃ I K H, I ⊆ O ∧ K ⊆ D ∧ Strip ν I K H A ∧ DataEquations 0 1 ν I K H A ∧
      Agrees I K G A H A := by
  obtain ⟨U,V,X,hw,hu,hv,hx,hs,hp,hm⟩ := S.momentum_solution
  have R := S.restrict hw hu hv
  have z : ScalarSolution U V 0 :=
    ⟨fun _ => contDiff_const,fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨Q,eq⟩ := R.adjust_strip hs hx hp z
  have hpast : ZeroPast U V
      (fun i p => -cross (adjust (G i) (X i) 0) (A i) ν p / 2) := by
    intro i p h
    exact (congrArg (fun x : ℝ => -x / 2) (Q.past i p h).1.cross).trans (by norm_num)
  obtain ⟨I,K,w,hw',hi,hk,hw₁,ht⟩ :=
    profile_lin Q.trace_profile R.expansion_profile hpast Q.window
  have Q' := Q.restrict hw' hi hk
  obtain ⟨P,et⟩ := Q'.adjust_strip (fun _ => contDiff_const) (OneForm.zero I)
    (fun _ _ _ => rfl) hw₁
  refine ⟨I,K,_,hi.trans hu,hk.trans hv,P,?_,(eq.restrict hi hk).trans et⟩
  intro i p h
  have h₁ := strip_mono 0 1 hi hk h
  have h₂ := strip_mono 0 1 hu hv h₁
  exact ⟨(R.frame i).constraints (hs i) (hw₁.smooth i) h₁ (A i) ν
    (hf i p h₂) (he i p h₂) (hm i p h₁) (ht i p h),P.tangent i p h⟩

end Strip

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
