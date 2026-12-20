module

public import NullPenrose.Restart.ExtensionWindow

/-!
# Comparison of the extended data on the common negative interval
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
variable {F : Bool → Force E} {O I : Set ℝ} {D K : Set Plane}
variable {u : Bool → Coord → E}


structure Paths (O : Set ℝ) (D : Set Plane) (F : Bool → Force E)
    (u : Bool → Coord → E) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (u i)
  vertical : ∀ i p, u i p = u i (atPoint (angular p) (p 1))
  start : ∀ i, ∀ x ∈ D, u i (atPoint x 0) = 0
  path : ∀ i, ∀ x ∈ D, Along (F i) x O (fun t => u i (atPoint x t))

def StartsFlat (O : Set ℝ) (D : Set Plane) (F : Bool → Force E) :=
  ∀ i, ∀ p ∈ LegStrip 0 1 (O ∩ Iic 0) D, F i p 0 = 0

namespace Paths

variable (P : Paths O D F u)
include P

lemma equation (i : Bool) (p : Coord) (hp : p ∈ LegStrip 0 1 O D) :
    HasDerivAt (fun t => u i (update p 1 t)) (F i p (u i p)) (p 1) := by
  have h := P.path i (angular p) hp.2.2 _ hp.2.1
  have he (t : ℝ) : update p 1 t = atPoint (angular p) t := by
    conv_lhs => rw [← point_eq hp.1]
    exact point_update _ _ _
  simp only [point_eq hp.1] at h
  simp only [he]
  exact h

lemma past (h : ∀ i, Smooth (F i) O D) (hz : StartsFlat O D F)
    (hc : Convex ℝ O) (ho : 0 ∈ O) (i : Bool) (p : Coord)
    (hp : p ∈ LegStrip 0 1 (O ∩ Iic 0) D) : u i p = 0 := by
  have hh : Along (F i) (angular p) (O ∩ Iic 0) (fun _ => 0) := by
    intro t ht
    dsimp only
    rw [hz i _ (point_mem (x := angular p) ht hp.2.2)]
    exact hasDerivAt_const _ _
  rw [P.vertical]
  exact (h i).unique hp.2.2 (hc.inter (convex_Iic _)).isPreconnected inter_subset_left
    (fun t ht => P.path i _ hp.2.2 t ht.1) hh ⟨ho,le_rfl⟩ hp.2.1 (P.start i _ hp.2.2)

theorem compare (h : ∀ i, Smooth (F i) O D) (w : Window O D) (hc : Convex ℝ O)
    {i j : Bool} {p : Coord} (hp : p ∈ Stereo.domain i j) (ht : p 1 ∈ O)
    (L : E →L[ℝ] E) (hl : ∀ t ∈ O, ∀ y, F i (atPoint (angular p) t) (L y) =
      L (F j (atPoint (angular (Φ i j p)) t) y)) :
    u i p = L (u j (Φ i j p)) := by
  have hi := w.contains hp
  have hj := w.contains (maps_domain hp)
  have hh : Along (F i) (angular p) O (fun t => L (u j (atPoint (angular (Φ i j p)) t))) := by
    intro t h₁
    rw [hl t h₁]
    exact L.hasFDerivAt.comp_hasDerivAt t (P.path j _ hj t h₁)
  rw [P.vertical i p,P.vertical j (Φ i j p),axes.param]
  exact (h i).unique hi hc.isPreconnected Subset.rfl (P.path i _ hi) hh w.zero ht
    (by simp only [P.start i _ hi,P.start j _ hj,map_zero])

theorem correction (h : ∀ i, Smooth (F i) O D) (w : Window O D) (hc : Convex ℝ O)
    (hz : StartsFlat O D F) (hn : NaturalForce O F) : Correction O D F u := by
  refine ⟨P.smooth,?_,P.past h hz hc w.zero,P.equation⟩
  intro i j p hp ht
  refine P.compare h w hc hp ht (ContinuousLinearMap.id ℝ E) (fun t h₁ y => ?_)
  have e := hn (time_overlap hp t) rfl h₁ y
  rwa [time_natural] at e

end Paths

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
