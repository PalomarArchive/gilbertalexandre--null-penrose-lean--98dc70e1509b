module

public import NullPenrose.Restart.CornerActualLegRealized
public import NullPenrose.Characteristic.QuasilinearUpperPhysicalData

/-!
# Product cylinder coordinates for the upper-collar transition
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

open Chart.Einstein

abbrev Site := ℝ × ℝ × Stereo.Sphere

def localData (i : Bool) (x : Site) : Slice := (x.1,x.2.1,Stereo.angular i x.2.2)

def coordinates (i : Bool) (x : Site) : Spacetime := toChart (localData i x)

def event (i : Bool) (p : Spacetime) : Site :=
  ((fromChart p).1,(fromChart p).2.1,Stereo.point i (fromChart p).2.2)

def valid (i : Bool) := {x : Site | x.2.2 ∈ Stereo.away i}

theorem valid_open (i : Bool) : IsOpen (valid i) :=
  (Stereo.away_open i).preimage continuous_snd.snd

theorem event_mem (i : Bool) (p : Spacetime) : event i p ∈ valid i := Stereo.point_away i _

theorem coordinates_event (i : Bool) (p : Spacetime) : coordinates i (event i p) = p := by
  simp only [coordinates,localData,event,Stereo.angular_point,Prod.mk.eta,to_from]

variable {i j : Bool} {x : Site} {p : Spacetime}

theorem event_coordinates (hx : x ∈ valid i) : event i (coordinates i x) = x := by
  simp only [event,coordinates,from_to,localData,Stereo.point_angular _ hx,Prod.mk.eta]

theorem coordinates_continuous (hx : x ∈ valid i) : ContinuousAt (coordinates i) x := by
  have ha := (Stereo.angular_cont i).continuousAt ((Stereo.away_open i).mem_nhds hx)
  exact toChart.continuous.continuousAt.comp
    (continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk (ha.comp (f := fun y : Site => y.2.2) continuousAt_snd.snd)))

theorem event_continuous (i : Bool) : Continuous (event i) := by
  unfold event
  have hi := Stereo.point_cont i
  fun_prop

def chart (i : Bool) : OpenPartialHomeomorph Site Spacetime where
  toFun := coordinates i
  invFun := event i
  source := valid i
  target := univ
  map_source' _ _ := mem_univ _
  map_target' p _ := event_mem i p
  left_inv' _ hx := event_coordinates hx
  right_inv' _ _ := coordinates_event i _
  open_source := valid_open i
  open_target := isOpen_univ
  continuousOn_toFun := fun _ hx => (coordinates_continuous hx).continuousWithinAt
  continuousOn_invFun := (event_continuous i).continuousOn

theorem change_coordinates (hx : x ∈ valid i) (j : Bool) :
    Stereo.Φ i j (coordinates i x) = coordinates j x := by
  rw [coordinates,Stereo.change_mk]
  change toChart (x.1,x.2.1,Stereo.angular j (Stereo.point i (Stereo.angular i x.2.2))) = _
  rw [Stereo.point_angular i hx]
  rfl

theorem in_domain (hx : x ∈ valid i) (hy : x ∈ valid j) :
    coordinates i x ∈ Stereo.Global.domain i j := by
  change (event i (coordinates i x)).2.2 ∈ Stereo.away j
  rw [event_coordinates hx]
  exact hy

theorem event_change (hp : p ∈ Stereo.Global.domain i j) :
    event j (Stereo.Φ i j p) = event i p := by
  rw [event,Stereo.Φ,from_to]
  change ((fromChart p).1,(fromChart p).2.1,
    Stereo.point j (Stereo.angular j (Stereo.point i (fromChart p).2.2))) = _
  rw [Stereo.point_angular j hp]
  rfl

/-- A choice of angular representative. Compatibility on each full
overlap below will make this choice invisible near the compact cut. -/
def selected (x : Stereo.Sphere) : Bool := (Stereo.core_covers x).choose

theorem chosen (x : Site) : x.2.2 ∈ Stereo.core (selected x.2.2) :=
  interior_subset (Stereo.core_covers x.2.2).choose_spec

theorem valid_of_core (hx : x.2.2 ∈ Stereo.core i) : x ∈ valid i :=
  (Stereo.core_inside i hx).1

theorem valid_selected (x : Site) : x ∈ valid (selected x.2.2) := valid_of_core (chosen x)

theorem selected_near (x : Site) :
    ∀ᶠ y in 𝓝 x, x.2.2 ∈ Stereo.core (selected y.2.2) := by
  have h (i : Bool) : ∀ᶠ y in 𝓝 x, selected y.2.2 = i → x.2.2 ∈ Stereo.core i := by
    by_cases hx : x.2.2 ∈ Stereo.core i
    · exact Eventually.of_forall fun _ _ => hx
    have ho := (Stereo.core_compact i).isClosed.isOpen_compl.preimage
      (show Continuous (fun y : Site => y.2.2) from continuous_snd.snd)
    filter_upwards [ho.eventually_mem hx] with y hy he
    exact (hy (he ▸ chosen y)).elim
  exact (eventually_all.mpr h).mono fun y hy => hy _ rfl

def cut (I : Set ℝ) : Set Site := {0} ×ˢ I ×ˢ univ

theorem cut_compact {I : Set ℝ} (hI : IsCompact I) : IsCompact (cut I) := by
  let _ : CompactSpace Stereo.Sphere :=
    isCompact_iff_compactSpace.mp NullPenrose.SphereCalculus.isCompact_S2
  exact isCompact_singleton.prod (hI.prod isCompact_univ)

def branch (χ : Bool → Spacetime → Spacetime) (i : Bool) : Site → Site :=
  event i ∘ χ i ∘ coordinates i

def transition (χ : Bool → Spacetime → Spacetime) (x : Site) : Site :=
  branch χ (selected x.2.2) x


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
