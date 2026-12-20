module

public import NullPenrose.Restart.ShortLegSolution
public import NullPenrose.Restart.LongLegTransport

/-!
# Optical and Maxwell readings throughout the long leg

The first jet obtained on the initial sphere determines all the radial
optical readings and the entire Maxwell tensor by transport along each
generator.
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

namespace Developed

variable {D : Data} {d V : ℝ} {S : Sources} {f w : Bool → Slice → Value}
  (h : D.Developed d V S f w)

include h

theorem e1 (hd : 0 < d) (hv : 0 < V) (i : Bool) :
    ∀ z ∈ LegStrip 1 0 (Icc 0 V) (Stereo.cover.common i i),
      D.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) z :=
  D.transport _ _ h.pair hd hv i fun _ hp h₀ => h.start hd.le hv.le hp h₀

theorem physical_at (hp : fromChart p ∈ slab d V (Stereo.cover.common i i)) :
    Lorentzian (Einstein.metric (w i) p) ∧
    EinsteinMaxwellAt (Einstein.metric (w i)) (exterior (Einstein.potential (w i))) D.ν p := by
  have ha := (h.physical.physical i _ hp).1
  simpa only [to_from] using And.intro ha.signature ha.physical

end Developed

/-- One-sided form of the radial electrovacuum realization (E1).
The first transverse fields on the full leg are conclusions. -/
theorem realize_E1 {V : ℝ} (hv : 0 < V) :
    ∃ d > 0, ∃ S f w, D.Developed d V S f w ∧
      ∀ i, ∀ z ∈ LegStrip 1 0 (Icc 0 V) (Stereo.cover.common i i),
        D.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) z := by
  obtain ⟨d,hd,S,f,w,h⟩ := D.realize hv
  exact ⟨d,hd,S,f,w,h,h.e1 hd hv⟩

end LongLeg.Data

end NullPenrose.ShearedFit.RN.Pulse.Development
