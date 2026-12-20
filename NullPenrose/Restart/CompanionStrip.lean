module

public import NullPenrose.Restart.CompanionEquations
public import NullPenrose.Restart.CornerStereoTargets

/-!
# A common affine strip for the two incoming charts
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff


open GaugeData.Leg

namespace Companion

open NullPenrose.Characteristic.Goursat.Chart
open Stereo

namespace Seed

variable (C : Seed)


lemma window {D : Set Plane} (hc : IsCompact (closure D)) :
    ∃ O : Set ℝ, IsOpen O ∧ 0 ∈ O ∧ ∀ p ∈ LegStrip 0 1 O D, 1/2 < C.raw p := by
  let V := {z : ℝ × Plane | 1/2 < C.raw (toChart (z.1,0,z.2))}
  have ho : IsOpen V :=
    isOpen_lt continuous_const (C.raw_smooth.continuous.comp
      (toChart.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))))
  have hv : ({0} : Set ℝ) ×ˢ closure D ⊆ V := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    change 1/2 < C.raw (toChart (0,0,x))
    rw [C.raw_start rfl]
    norm_num
  obtain ⟨I,U,hI,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton hc ho hv
  refine ⟨I,hI,h₁ rfl,?_⟩
  rintro p ⟨hp,hv,hw⟩
  have hr : (p 1,(fromChart p).2.2) ∈ V := h₃ ⟨hv,h₂ (subset_closure hw)⟩
  change 1/2 < C.raw (toChart (p 1,0,(fromChart p).2.2)) at hr
  rw [← hp] at hr
  change 1/2 < C.raw (toChart (fromChart p)) at hr
  rwa [to_from] at hr

theorem strip (F : Bool → Seed) (ν : ℝ) {D : Set Plane} (hw : IsOpen D)
    (hc : IsCompact (closure D)) (hd : ∀ i, closure (cover.angle i).target ⊆ D) :
    ∃ O : Set ℝ, IsOpen O ∧ 0 ∈ O ∧
      LegPatch 0 1 O D (fun i => (F i).metric ν) (fun i => (F i).potential) ∧
      DataEquations 0 1 ν O D (fun i => (F i).metric ν) (fun i => (F i).potential) := by
  obtain ⟨I,hI,hi,h₀⟩ := (F false).window hc
  obtain ⟨U,hU,hu,h₁⟩ := (F true).window hc
  refine ⟨I ∩ U,hI.inter hU,⟨hi,hu⟩,⟨Or.inr ⟨rfl,rfl⟩,hI.inter hU,hw,hd,
    fun i => ((F i).screen ν).smooth,fun i => ((F i).screen ν).symm,
    fun i => (F i).smooth_potential,fun i _ hp => (F i).nullBlock ν hp.1,
    fun i p _ => (F i).affine ν p⟩,?_⟩
  intro i p hp
  refine ⟨(F i).equations ν hp.1 ?_,(F i).tangential hp.1⟩
  cases i
  · exact h₀ p ⟨hp.1,hp.2.1.1,hp.2.2⟩
  · exact h₁ p ⟨hp.1,hp.2.1.2,hp.2.2⟩
end Seed
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
