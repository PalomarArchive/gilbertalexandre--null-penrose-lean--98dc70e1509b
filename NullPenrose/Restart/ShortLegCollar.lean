module

public import NullPenrose.Restart.ShortLegGlobal

/-!
# A two-sided electrovacuum cylinder

The open radial interval can be restricted without changing the
common transverse width or the physical fields. All directions are
covered by the compact chart cores.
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

namespace LongLeg.Data

variable (D : Data)

/-- One smooth pair of compatible fields on a common open neighborhood
of the physical cylinder, carrying all of (E1) on its central face. -/
def TwoSided (l V : ℝ) : Prop :=
  ∃ d > 0, ∃ w : Bool → Slice → Value, Stereo.Global.Coherent w ∧
    (∀ i, ∀ q : Slice, q.1 ∈ Ioo (-d) d → q.2.1 ∈ Ioo l V →
      ContDiffAt ℝ ∞ (w i) q ∧ Stereo.Global.Physical D.ν (w i) q) ∧
    ∀ i, ∀ z ∈ LegStrip 1 0 (Ioo l V) (Stereo.cover.common i i),
      D.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) z

namespace TwoSided

variable {D : Data} {l V : ℝ} (h : D.TwoSided l V)
include h

theorem restrict {l' V' : ℝ} (hl : l ≤ l') (hv : V' ≤ V) : D.TwoSided l' V' := by
  obtain ⟨d,hd,w,hc,hp,he⟩ := h
  have hm := Ioo_subset_Ioo hl hv
  exact ⟨d,hd,w,hc,fun i q hq ht => hp i q hq (hm ht),
    fun i p hz => he i p ⟨hz.1,hm hz.2.1,hz.2.2⟩⟩

theorem sphere :
    ∃ d > 0, ∃ w : Bool → Slice → Value, Stereo.Global.Coherent w ∧
      (∀ i, ∀ q : Slice, q.1 ∈ Ioo (-d) d → q.2.1 ∈ Ioo l V →
        ContDiffAt ℝ ∞ (w i) q ∧ Stereo.Global.Physical D.ν (w i) q) ∧
      ∀ x : Direction, x ⬝ᵥ x = 1 → ∀ v ∈ Ioo l V, ∃ i p,
        RadialChart.chart (Stereo.pole i) p = (v,0,x) ∧
        D.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) p := by
  obtain ⟨d,hd,w,hc,hp,he⟩ := h
  refine ⟨d,hd,w,hc,hp,?_⟩
  intro x hx v hv
  obtain ⟨i,p,hv',hu,hx',_,hi⟩ := angular_cover x hx v
  exact ⟨i,p,Prod.ext hv' (Prod.ext hu hx'),he i _ ⟨hu,hv'.symm ▸ hv,hi⟩⟩

end TwoSided
end LongLeg.Data

end NullPenrose.ShearedFit.RN.Pulse.Development
