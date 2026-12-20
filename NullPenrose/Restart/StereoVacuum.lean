module

public import NullPenrose.Restart.StereoTensors
public import NullPenrose.Restart.CornerVacuumWindow

/-!
# The vacuum subclass in the intrinsic atlas

Vanishing of the chartwise two-form gives both the zero section and
the Ricci equation with cosmological constant. This also follows from
vanishing of the potential on the physical domain.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN Matrix
open Pulse.Development
open scoped Manifold ContDiff Matrix.Norms.Operator
open Bundle Set Filter Topology
open NullPenrose.Curvature (jacMat pullMetric)

namespace World

variable {x y : World} {i j : Bool} {p : Coord}

open RadialChart (Mat Index)
open Einstein

variable {w : Bool → Slice → Value} {U : TopologicalSpace.Opens World} {ν : ℝ}

/-- The vacuum specialization only concerns the electromagnetic field.
A potential need not vanish in every gauge. -/
def Solution.Vacuum (S : Solution U ν) : Prop :=
  (∀ x ∈ U, S.field x = 0) ∧
    ∀ i p, (chart i).symm p ∈ U →
      RadialChart.ricci (matrix S.metric i) p = (-3 * ν) • matrix S.metric i p

theorem Charts.vacuum (h : Charts U ν w)
    (hz : ∀ i p, (chart i).symm p ∈ U → exterior (Einstein.potential (w i)) p = 0) :
    h.intrinsic.Vacuum := by
  constructor
  · intro x hx
    have hp : (chart (index x)).symm (chart (index x) x) ∈ U := by
      rwa [(chart _).left_inv (at_index x)]
    change bilinearMap (exterior (Einstein.potential (w (index x))) (chart (index x) x)) = 0
    rw [hz _ _ hp,map_zero]
  intro i p hp
  obtain ⟨hs,he⟩ := h.physical i p hp
  rw [(h.intrinsic_components i).1]
  simpa only [to_from] using Stereo.Vacuum.ricci hs he (by rw [to_from,hz i p hp])

theorem Charts.vacuum_of_potential (h : Charts U ν w)
    (hz : ∀ i p, (chart i).symm p ∈ U → (w i (fromChart p)).2 = 0) :
    h.intrinsic.Vacuum := by
  apply h.vacuum
  intro i p hp
  have ht : Continuous (fun q => (chart i).symm (toChart q)) :=
    (smooth_event i).continuous.comp toChart.continuous
  have hh : ∀ q, (chart i).symm (toChart q) ∈ U → (w i q).2 = 0 :=
    fun q hq => by simpa only [from_to] using hz i (toChart q) hq
  have he := Stereo.Vacuum.field_zero_open (U.isOpen.preimage ht)
    (h.physical i p hp).1 hh (show (chart i).symm (toChart (fromChart p)) ∈ U by rwa [to_from])
  rwa [to_from] at he

end World
end NullPenrose.Characteristic.Goursat.Chart.Stereo
