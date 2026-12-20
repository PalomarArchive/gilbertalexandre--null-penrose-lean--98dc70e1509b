module

public import NullPenrose.Restart.ExtensionFlow

/-!
# Common angular and time windows for a two-chart correction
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Force E} {O I : Set ℝ} {D K : Set Plane}


structure Window (O : Set ℝ) (D : Set Plane) : Prop where
  opened : IsOpen O
  zero : 0 ∈ O
  window : IsOpen D
  covers : ∀ i, closure (cover.angle i).target ⊆ D

lemma Window.compact (h : Window O D) :
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ D ∧ ∀ i, closure (cover.angle i).target ⊆ interior K := by
  obtain ⟨K,hk,hu,hd⟩ := exists_compact_between
    ((target_compact false).union (target_compact true)) h.window
    (union_subset (h.covers false) (h.covers true))
  exact ⟨K,hk,hd,fun i => by cases i; exact subset_union_left.trans hu; exact subset_union_right.trans hu⟩

lemma Window.contains (h : Window O D) {i j : Bool} {p : Coord} (hp : p ∈ Stereo.domain i j) :
    angular p ∈ D := h.covers i (subset_closure hp.1)

lemma axes : Axes 1 0 := Or.inl ⟨rfl,rfl⟩

lemma replace_time (p : Coord) (t : ℝ) :
    atPoint (angular p) t = update (update p 0 0) 1 t := by
  funext i
  fin_cases i <;> rfl

lemma time_overlap {i j : Bool} {p : Coord} (hp : p ∈ Stereo.domain i j) (t : ℝ) :
    atPoint (angular p) t ∈ Stereo.domain i j := by
  rw [replace_time]
  exact axes.update_domain (axes.flip.update_domain hp 0) t

lemma time_natural (i j : Bool) (p : Coord) (t : ℝ) :
    Φ i j (atPoint (angular p) t) = atPoint (angular (Φ i j p)) t := by
  rw [replace_time,axes.update_Φ,axes.flip.update_Φ,replace_time]

lemma time_J {i j : Bool} {p : Coord} (hp : p ∈ Stereo.domain i j) (t : ℝ) :
    jacMat (Φ i j) (atPoint (angular p) t) = jacMat (Φ i j) p := by
  rw [replace_time,axes.update_jac (axes.flip.update_domain hp 0),axes.flip.update_jac hp]

def OnOverlap (O : Set ℝ) (u : Bool → Coord → E) :=
  ∀ ⦃i j p⦄, p ∈ Stereo.domain i j → p 1 ∈ O → u i p = u j (Φ i j p)

def NaturalForce (O : Set ℝ) (F : Bool → Force E) :=
  ∀ ⦃i j p⦄, p ∈ Stereo.domain i j → p 0 = 0 → p 1 ∈ O → ∀ y, F i p y = F j (Φ i j p) y

structure Correction (O : Set ℝ) (D : Set Plane) (F : Bool → Force E)
    (u : Bool → Coord → E) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (u i)
  natural : OnOverlap O u
  past : ∀ i, ∀ p ∈ LegStrip 0 1 (O ∩ Iic 0) D, u i p = 0
  equation : ∀ i, ∀ p ∈ LegStrip 0 1 O D,
    HasDerivAt (fun t => u i (update p 1 t)) (F i p (u i p)) (p 1)

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
