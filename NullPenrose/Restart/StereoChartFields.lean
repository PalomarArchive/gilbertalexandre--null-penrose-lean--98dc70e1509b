module

public import NullPenrose.Restart.StereoComponents

/-!
# Assembling smooth fields from the Einstein–Maxwell atlas

The compatibility of the electromagnetic field follows by differentiating
the overlap law for the potential. Only local regularity in the actual
open spacetime region is used.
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

/-- The inputs are just the chartwise smooth electrovacuum equations and
the overlap law for the metric and potential. -/
structure Charts (U : TopologicalSpace.Opens World) (ν : ℝ) (w : Bool → Slice → Value) : Prop where
  coherent : Stereo.Global.Coherent w
  physical : ∀ i p, (chart i).symm p ∈ U →
    ContDiffAt ℝ ∞ (w i) (fromChart p) ∧ Stereo.Global.Physical ν (w i) (fromChart p)

namespace Charts

variable (h : Charts U ν w)
include h

theorem chart_metric (i : Bool) (hp : (chart i).symm p ∈ U) :
    Gauge.SmoothAt (Einstein.metric (w i)) p := by
  simpa only [to_from] using metric_smooth_at (h.physical i p hp).1

theorem chart_potential (i : Bool) (hp : (chart i).symm p ∈ U) :
    ContDiffAt ℝ ∞ (Einstein.potential (w i)) p := by
  simpa only [to_from] using potential_smooth_at (h.physical i p hp).1

theorem chart_field (i : Bool) (hp : (chart i).symm p ∈ U) :
    Gauge.SmoothAt (exterior (Einstein.potential (w i))) p := by
  have ha := contDiffAt_pi.mp (h.chart_potential i hp)
  intro k l
  exact (Rechart.local_pd (ha l) k).sub (Rechart.local_pd (ha k) l)

theorem chart_equations (i : Bool) (hp : (chart i).symm p ∈ U) :
    EinsteinMaxwellAt (Einstein.metric (w i)) (exterior (Einstein.potential (w i))) ν p := by
  simpa only [to_from] using (h.physical i p hp).2.equations

theorem chart_signature (i : Bool) (hp : (chart i).symm p ∈ U) :
    Lorentzian (Einstein.metric (w i) p) := by
  simpa only [to_from] using (h.physical i p hp).2.signature

theorem chart_regular (i : Bool) (hp : (chart i).symm p ∈ U) :
    Gauge.Regular (Einstein.metric (w i)) p :=
  Gauge.regular_at (h.chart_metric i hp) (Eventually.of_forall fun _ => metric_symm _)
    (h.chart_equations i hp).nonsingular

omit h in
theorem same_point (hp : p ∈ Stereo.Global.domain i j) :
    (chart j).symm (Φ i j p) = (chart i).symm p := by
  rw [← transition,(chart j).left_inv ((domain i j p).mpr hp)]

theorem chart_transition (hu : (chart i).symm p ∈ U) (hp : p ∈ Stereo.Global.domain i j) :
    Rechart.Change (Φ i j) (Einstein.metric (w i)) (Einstein.metric (w j)) p :=
  ⟨(Stereo.Global.smooth hp).of_le (by simp),h.chart_regular i hu,
    h.chart_regular j (by rwa [same_point hp]),(h.coherent.germs hp).1⟩

theorem exterior_transition (i j : Bool) (p : Coord)
    (hu : (chart i).symm p ∈ U) (hp : p ∈ Stereo.Global.domain i j) :
    exterior (Einstein.potential (w i)) p =
      pullMetric (Φ i j) (exterior (Einstein.potential (w j))) p :=
  ((h.chart_transition hu hp).form_germ (h.chart_potential i hu)
    (h.chart_potential j (by rwa [same_point hp])) (h.coherent.germs hp).2).self_of_nhds

def metric (w : Bool → Slice → Value) := assemble (fun i => Einstein.metric (w i))
def potential (w : Bool → Slice → Value) := assembleOne (fun i => Einstein.potential (w i))
def field (w : Bool → Slice → Value) := assemble (fun i => exterior (Einstein.potential (w i)))

theorem smooth_metric (hx : x ∈ U) : smoothTensor (metric w) x := by
  refine smooth_assembled hx (h.chart_metric _ ?_) fun _ _ _ _ hp => (h.coherent.pair hp).1
  rwa [(chart _).left_inv (at_index x)]

theorem smooth_potential (hx : x ∈ U) : smoothOne (potential w) x := by
  refine smooth_assembledOne hx (h.chart_potential _ ?_) fun _ _ _ _ hp => (h.coherent.pair hp).2
  rwa [(chart _).left_inv (at_index x)]

theorem smooth_field (hx : x ∈ U) : smoothTensor (field w) x := by
  refine smooth_assembled hx (h.chart_field _ ?_) h.exterior_transition
  rwa [(chart _).left_inv (at_index x)]

theorem metric_components (i : Bool) : matrix (metric w) i = Einstein.metric (w i) := by
  funext p
  exact matrix_at fun _ hp => (h.coherent.pair hp).1

theorem potential_components (i : Bool) :
    components (potential w) i = Einstein.potential (w i) := by
  funext p
  exact components_at fun _ hp => (h.coherent.pair hp).2

theorem field_components (i : Bool) (hp : (chart i).symm p ∈ U) :
    matrix (field w) i p = exterior (Einstein.potential (w i)) p :=
  matrix_at fun j => h.exterior_transition i j p hp

end Charts
end World
end NullPenrose.Characteristic.Goursat.Chart.Stereo
