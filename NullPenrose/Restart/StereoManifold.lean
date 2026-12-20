module

public import NullPenrose.Restart.CornerGlobalPhysical

/-!
# The spacetime manifold of a stereographic collar

The two full stereographic charts extend trivially in the affine and
transverse directions. Their overlap is the same transition used by
the characteristic evolution.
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

/-- A point in the product manifold consists of the two null parameters
and a single geometric direction. -/
def World := ℝ × ℝ × Sphere

instance : TopologicalSpace World := inferInstanceAs (TopologicalSpace (ℝ × ℝ × Sphere))
instance : T2Space World := inferInstanceAs (T2Space (ℝ × ℝ × Sphere))
instance : SecondCountableTopology World :=
  inferInstanceAs (SecondCountableTopology (ℝ × ℝ × Sphere))

namespace World

abbrev event (u v : ℝ) (x : Sphere) : World := (u,v,x)
abbrev time (x : World) : ℝ := x.1
abbrev radius (x : World) : ℝ := x.2.1
abbrev sky (x : World) : Sphere := x.2.2

theorem continuous_time : Continuous time := continuous_fst
theorem continuous_radius : Continuous radius := continuous_snd.fst
theorem continuous_sky : Continuous sky := continuous_snd.snd

def chart (i : Bool) : OpenPartialHomeomorph World Coord where
  toFun y := toChart (time y,radius y,angular i (sky y))
  invFun z := event (z 1) (z 0) (point i (fromChart z).2.2)
  source := sky ⁻¹' away i
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := point_away i _
  left_inv' y h := by
    rw [from_to,point_angular _ (show sky y ∈ away i from h)]
    rfl
  right_inv' z _ := by
    change toChart ((fromChart z).1,(fromChart z).2.1,
      angular i (point i (fromChart z).2.2)) = z
    rw [angular_point]
    exact to_from z
  open_source := (away_open i).preimage continuous_sky
  open_target := isOpen_univ
  continuousOn_toFun := toChart.continuous.comp_continuousOn
    (continuous_time.continuousOn.prodMk
      (continuous_radius.continuousOn.prodMk
        ((angular_cont i).comp continuous_sky.continuousOn (fun _ h => h))))
  continuousOn_invFun :=
    (continuous_apply 1).continuousOn.prodMk
      ((continuous_apply 0).continuousOn.prodMk
        ((point_cont i).comp fromChart.continuous.snd.snd).continuousOn)

def index (x : World) : Bool := Classical.choose (core_covers (sky x))

theorem at_index (x : World) : x ∈ (chart (index x)).source :=
  (core_inside _ (interior_subset (Classical.choose_spec (core_covers (sky x))))).1

instance productCharts : ChartedSpace Coord World where
  atlas := range chart
  chartAt x := chart (index x)
  mem_chart_source := at_index
  chart_mem_atlas x := ⟨index x,rfl⟩

theorem transition (i j : Bool) (p : Coord) : chart j ((chart i).symm p) = Φ i j p := rfl

theorem domain (i j : Bool) (p : Coord) :
    (chart i).symm p ∈ (chart j).source ↔ p ∈ Stereo.Global.domain i j := Iff.rfl

instance smoothManifold : IsManifold 𝓘(ℝ,Coord) ∞ World := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ p hp
  exact (Stereo.Global.smooth (show p ∈ Stereo.Global.domain i j from hp.1.2)).contDiffWithinAt

abbrev Model := 𝓘(ℝ,Coord)

theorem chart_mem (i : Bool) : chart i ∈ atlas Coord World := ⟨i,rfl⟩

theorem point_index (x : World) : chartAt Coord x = chart (index x) := rfl

theorem preimage (i : Bool) (p : Coord) :
    chart i ((chart i).symm p) = p := (chart i).right_inv (mem_univ _)

theorem chart_source (i : Bool) (p : Coord) : (chart i).symm p ∈ (chart i).source :=
  (chart i).map_target (mem_univ _)

/-- A common open spacetime region in all directions. -/
def box (s t : Set ℝ) (hs : IsOpen s) (ht : IsOpen t) : TopologicalSpace.Opens World :=
  ⟨time ⁻¹' s ∩ radius ⁻¹' t,(hs.preimage continuous_time).inter (ht.preimage continuous_radius)⟩

theorem box_coordinates {s t : Set ℝ} {hs : IsOpen s} {ht : IsOpen t}
    {p : Coord} {i : Bool} :
    (chart i).symm p ∈ box s t hs ht ↔ p 1 ∈ s ∧ p 0 ∈ t := Iff.rfl


theorem smooth_box (U : TopologicalSpace.Opens World) : IsManifold Model ∞ U := inferInstance

end World
end NullPenrose.Characteristic.Goursat.Chart.Stereo
