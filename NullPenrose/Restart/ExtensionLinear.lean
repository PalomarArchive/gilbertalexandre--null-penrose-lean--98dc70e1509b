module

public import NullPenrose.Restart.ExtensionSources

/-!
# Scalar corrections that vanish on the unmodified side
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


abbrev Reading := Bool → Coord → ℝ

structure Profile (O : Set ℝ) (D : Set Plane) (a : Reading) : Prop where
  smooth : ∀ i, ∀ p ∈ strip O D, ContDiffAt ℝ ∞ (a i) p
  natural : Same O a

def ZeroPast (O : Set ℝ) (D : Set Plane) (a : Reading) :=
  ∀ i, ∀ p ∈ strip (O ∩ Iic 0) D, a i p = 0

structure ScalarSolution (O : Set ℝ) (D : Set Plane) (f : Reading) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  natural : OnOverlap O f
  past : ∀ i, EqOn (f i) 0 (Past O D)

lemma Paths.vanish {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Bool → Force E} {u : Bool → Coord → E} (P : Paths O D F u)
    (h : ∀ i, Smooth (F i) O D) (hz : StartsFlat O D F)
    (hc : Convex ℝ O) (ho : 0 ∈ O) (i : Bool) :
    EqOn (u i) 0 (Past O D) := by
  intro p hp
  rw [P.vertical]
  exact P.past h hz hc ho i _ (point_mem (show p 1 ∈ O ∩ Iic 0 from ⟨hp.1,hp.2.1.le⟩)
    (show angular p ∈ D from hp.2.2))

def face (D : Set Plane) : Set Coord := {p | p 1 = 0 ∧ angular p ∈ D}

structure Start (O : Set ℝ) (D : Set Plane) (f : Reading) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  natural : OnOverlap O f
  zero : ∀ i, EqOn (f i) 0 (face D)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Bool → Force E} {u : Bool → Coord → E}

lemma Paths.zero_face (P : Paths O D F u) (i : Bool) :
    EqOn (u i) 0 (face D) := by
  intro p hp
  rw [P.vertical,hp.1,P.start i _ hp.2]
  rfl

lemma Paths.overlap (P : Paths O D F u) (h : ∀ i, Smooth (F i) O D) (w : Window O D)
    (hc : Convex ℝ O) (hn : NaturalForce O F) : OnOverlap O u := by
  intro i j p hp ht
  refine P.compare h w hc hp ht (ContinuousLinearMap.id ℝ E) (fun t h₁ y => ?_)
  have e := hn (time_overlap hp t) rfl h₁ y
  rwa [time_natural] at e

end

lemma initial_lin {a b : Reading} (ha : Profile O D a) (hb : Profile O D b)
    (w : Window O D) :
    ∃ I K f, Window I K ∧ I ⊆ O ∧ K ⊆ D ∧ Start I K f ∧
      (ZeroPast O D a → ScalarSolution I K f) ∧
      ∀ i, ∀ p ∈ strip I K, pd 1 (f i) p + b i p * f i p = a i p := by
  let F := fun i (p : Coord) (y : ℝ) => a i p - b i p*y
  have h (i : Bool) : Smooth (F i) O D := by
    intro p hp y
    exact ((ha.smooth i p hp).comp (p,y) contDiffAt_fst).sub
      (((hb.smooth i p hp).comp (p,y) contDiffAt_fst).mul contDiffAt_snd)
  have hn : NaturalForce O F := by
    intro i j p hp hu ht y
    simp only [F,ha.natural hp hu ht,hb.natural hp hu ht]
  have hz (h₀ : ZeroPast O D a) : StartsFlat O D F := fun i p hp => by simp [F,h₀ i p hp]
  obtain ⟨I,K,f,hw,hc,hi,hk,P⟩ := w.paths h
  have h' := fun i => (h i).restrict hi hk
  have hn' := P.overlap h' hw hc (hn.restrict hi)
  refine ⟨I,K,f,hw,hi,hk,⟨P.smooth,hn',P.zero_face⟩,
    fun h₀ => ⟨P.smooth,hn',P.vanish h' ((hz h₀).restrict hi hk) hc hw.zero⟩,?_⟩
  intro i p hp
  have hd : pd 1 (f i) p = a i p - b i p * f i p := (P.equation i p hp).deriv
  rw [hd,sub_add_cancel]

lemma profile_lin {a b : Reading} (ha : Profile O D a) (hb : Profile O D b)
    (h₀ : ZeroPast O D a) (w : Window O D) :
    ∃ I K f, Window I K ∧ I ⊆ O ∧ K ⊆ D ∧ ScalarSolution I K f ∧
      ∀ i, ∀ p ∈ strip I K, pd 1 (f i) p + b i p * f i p = a i p := by
  obtain ⟨I,K,f,hw,hi,hk,_,hf,he⟩ := initial_lin ha hb w
  exact ⟨I,K,f,hw,hi,hk,hf h₀,he⟩

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
