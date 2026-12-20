module

public import NullPenrose.Restart.ShortLegNeighborhood
public import NullPenrose.Characteristic.QuasilinearUpperNormalization

/-!
# Electrovacuum on a neighborhood of the outgoing hypersurface

Every compact outgoing interval strictly above the auxiliary lower cut
is realized by a single smooth Lorentzian Einstein–Maxwell solution.
All directions are covered by two compatible stereographic charts.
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

namespace LongLeg.Data

variable (D : Data)


/-- The affine interval may start arbitrarily close to the lower
auxiliary corner. Reflection at a strictly later regular section and
normalization at the upper corner give a uniform two-sided domain. -/
theorem two_sided {l V : ℝ} (hl : 0 < l) (hV : l < V) : D.TwoSided l V := by
  obtain ⟨W,w,h⟩ := D.outgoing_exists (H := V + 2) (by linarith)
  have hw := h.window (a := V + 1) ⟨by linarith,by linarith⟩
  have hi : Icc 0 (V + 1 - l / 2) ⊆ reverseInterval (V + 1) (V + 2) := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨b,O,I,K,G,A,X,ho,_,hn⟩ := hw.normalize (by linarith) hi
  exact Reversal.from_normalized hn h hl hV (by linarith) (by linarith) ho

end LongLeg.Data
end NullPenrose.ShearedFit.RN.Pulse.Development
