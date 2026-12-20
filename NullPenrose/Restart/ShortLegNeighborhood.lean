module

public import NullPenrose.Restart.ShortLegRecovery
public import NullPenrose.Restart.ShortLegCollar
public import NullPenrose.Restart.CornerGeometric

/-!
# Crossing in the original affine parameters

Reflection gives the same positive transverse width in every angular
direction. The returned optical data are the prescribed outgoing data
on the entire interval.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open Filter Topology Set Metric
open scoped ContDiff

open RadialChart Matrix Function
open GaugeData.Leg
open NullPenrose.Characteristic.Goursat.Chart
open Stereo

variable {i j : Bool} {p : Coord}

open NullPenrose.Characteristic.Goursat
open Einstein
open Transverse (slab)
open Stereo.Global
open Crossing.Upper
open scoped Matrix.Norms.Operator

open NullPenrose.Curvature (jacMat pullMetric)

namespace LongLeg.Reversal

variable {w : Bool → Slice → Value} {a W H : ℝ} {q : Slice} {k l : Index}

variable {G : MetricFamily} {A : PotentialFamily}
    {X : Bool → Coord → Coord} {b : ℝ} {D₀ : Data} {O I : Set ℝ} {D : Set Plane}

variable (h : Normalized w (Data.reversed w a) D₀.ν b O I D G A X)

variable {c d V : ℝ} {u : Bool → Slice → Value}
    (C : Stereo.Collared h.long D₀.ν c d V u)
include h C


theorem neighborhood {l r : ℝ} (ho : D₀.Outgoing W H w)
    (hl : Ioo l r ⊆ Icc 0 H) (ht : ∀ t ∈ Ioo l r, a - t ∈ Ioo 0 V)
    (hO : Ioo 0 V ⊆ O) : D₀.TwoSided l r := by
  refine ⟨min (-c) d,lt_min (neg_pos.mpr C.negative) C.positive,
    fun i => reflect a (u i),coherent C.coherent a,?_,?_⟩
  · intro i q hu hv
    have hq : time a q ∈ Crossing.collar c d V univ := by
      refine ⟨⟨?_,?_⟩,ht _ hv,mem_univ _⟩
      · change c < -q.1
        linarith [hu.2,min_le_left (-c) d]
      change -q.1 < d
      linarith [hu.1,min_le_right (-c) d]
    exact ⟨smooth_at (C.smooth i _ hq),physical (C.smooth i _ hq) (C.physical i _ hq)⟩
  intro i p hp
  have hv : mirror a p 0 ∈ Ioo 0 V := ht _ hp.2.1
  have hp' : mirror a p ∈ LegStrip 1 0 O D := by
    refine ⟨by simp [mirror,hp.1],hO hv,?_⟩
    rw [time_mirror]
    exact h.long.covers i (subset_closure (Stereo.cover.common_subset i i hp.2.2).1)
  have he := ho.data i p ⟨hp.1,hl hp.2.1,hp.2.2⟩
  have hm := transfer_e1 h C ho.slab.smooth i hp' hv (D₀ := D₀) (by rwa [mirror_twice])
  rwa [mirror_twice] at hm

omit C in
/-- For a compact subinterval strictly below the upper cut, a normalized
incoming window suffices. Reflection takes the two-sided solution back
to the original null frame. -/
theorem from_normalized {l r : ℝ} (ho : D₀.Outgoing W H w)
    (hl : 0 < l) (hr : l < r) (ha : r ≤ a) (hH : a ≤ H)
    (hO : Icc 0 (a - l / 2) ⊆ O) : D₀.TwoSided l r := by
  have hv : 0 < a - l := by linarith
  have hv' : a - l < a - l / 2 := by linarith
  obtain ⟨c,_,d,_,u,hc⟩ := h.cross hv hv' hO
  refine neighborhood h hc ho ?_ ?_ ?_
  · intro t ht
    exact ⟨le_trans hl.le ht.1.le,ht.2.le.trans (ha.trans hH)⟩
  · intro t ht
    exact ⟨sub_pos.mpr (lt_of_lt_of_le ht.2 ha),sub_lt_sub_left ht.1 a⟩
  exact fun _ ht => hO ⟨ht.1.le,(ht.2.trans hv').le⟩

end LongLeg.Reversal
end NullPenrose.ShearedFit.RN.Pulse.Development
