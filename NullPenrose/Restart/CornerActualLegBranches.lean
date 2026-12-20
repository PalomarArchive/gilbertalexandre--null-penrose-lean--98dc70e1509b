module

public import NullPenrose.Restart.CornerActualLegCharts

/-!
# Gluing the local upper coordinate changes near the cut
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

def legal (D : Set Plane) (i : Bool) (x : Site) :=
  x ∈ valid i ∧ Stereo.angular i x.2.2 ∈ D

def reversal (b : ℝ) (l u : Stereo.Sphere → ℝ) (x : Site) : Site :=
  (0,(b - x.2.1 * u x.2.2) / l x.2.2,x.2.2)

variable {ν a b : ℝ} {O J : Set ℝ} {D : Set Plane}
    {G : Stereo.MetricFamily} {A : Stereo.PotentialFamily}
    {χ : Bool → Spacetime → Spacetime} {w : Bool → Slice → Value}
    {l u : Stereo.Sphere → ℝ} {i j : Bool} {x : Site} {p : Spacetime}

variable (h : Normalized w (reversed w b l u) ν a O J D G A χ)
include h

theorem legal_of_core (hx : x.2.2 ∈ Stereo.core i) : legal D i x :=
  ⟨valid_of_core hx,h.long.covers i (subset_closure (Stereo.core_inside i hx).2)⟩

omit h in
theorem strip_coordinates (hx : x ∈ cut O) (hi : legal D i x) :
    coordinates i x ∈ Stereo.LegStrip 1 0 O D := by
  refine ⟨hx.1,hx.2.1,?_⟩
  rw [coordinates,from_to]
  exact hi.2

theorem branch_cut (hx : x ∈ cut O) (hi : legal D i x) :
    branch χ i x = reversal b l u x := by
  rcases x with ⟨s,t,y⟩
  have hs : s = 0 := hx.1
  subst s
  have hh : χ i (coordinates i (0,t,y)) =
      (reversed w b l u i).point (t,Stereo.angular i y) :=
    (h.represents i (t,Stereo.angular i y) hx.2.1 hi.2).trace.self_of_nhds
  have hy : y ∈ Stereo.away i := hi.1
  simp only [branch,Function.comp_apply,hh,reversed,leg,Graph.point,event,from_to,
    reversed_parameter,localFactor,Stereo.point_angular i hy,reversal]

theorem on_cut (hx : x ∈ cut O) : transition χ x = reversal b l u x :=
  branch_cut h hx (legal_of_core h (chosen x))

theorem branch_change (hx : x ∈ cut O) (hi : legal D i x) (hj : legal D j x) :
    branch χ i =ᶠ[𝓝 x] branch χ j := by
  have hp := strip_coordinates hx hi
  have hq := strip_coordinates hx hj
  rw [← change_coordinates hi.1 j] at hq
  have hc := h.changes i j (coordinates i x) hp (in_domain hi.1 hj.1) hq
  have he : branch χ i x ∈ valid j := by
    rw [branch_cut h hx hi]
    exact hj.1
  have ht := ((h.smooth i _ hp).continuousAt.comp (coordinates_continuous hi.1))
  have hu : ContinuousAt (branch χ i) x := (event_continuous i).continuousAt.comp ht
  filter_upwards [(coordinates_continuous hi.1).eventually hc,
    (valid_open i).eventually_mem hi.1,hu.eventually ((valid_open j).eventually_mem he)]
    with y hy hyi hyj
  have hd : χ i (coordinates i y) ∈ Stereo.Global.domain i j := hyj
  calc
    branch χ i y = event j (Stereo.Φ i j (χ i (coordinates i y))) := (event_change hd).symm
    _ = event j (χ j (Stereo.Φ i j (coordinates i y))) := congrArg (event j) hy
    _ = branch χ j y := by rw [change_coordinates hyi]; rfl

theorem transition_branch (hx : x ∈ cut O) (hi : legal D i x) :
    transition χ =ᶠ[𝓝 x] branch χ i := by
  have hm (j : Bool) : ∀ᶠ y in 𝓝 x, x.2.2 ∈ Stereo.core j → branch χ j y = branch χ i y := by
    by_cases hj : x.2.2 ∈ Stereo.core j
    · exact (branch_change h hx (legal_of_core h hj) hi).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hh => (hj hh).elim
  filter_upwards [selected_near x,eventually_all.mpr hm] with y hy hg
  exact hg _ hy

theorem transition_chart (hx : x ∈ cut O) (hi : legal D i x) :
    coordinates i ∘ transition χ ∘ event i =ᶠ[𝓝 (coordinates i x)] χ i := by
  have he : ContinuousAt (event i) (coordinates i x) := (event_continuous i).continuousAt
  have ht := he.tendsto
  rw [event_coordinates hi.1] at ht
  filter_upwards [ht.eventually (transition_branch h hx hi)] with q hq
  simp only [Function.comp_apply,hq,branch,coordinates_event]

theorem injective_cut (hl : Factor l) (hu : Factor u) : InjOn (transition χ) (cut O) := by
  intro x hx y hy he
  rw [on_cut h hx,on_cut h hy] at he
  have hxy := congrArg (fun z : Site => z.2.2) he
  change x.2.2 = y.2.2 at hxy
  have ht : (b - x.2.1 * u x.2.2) / l x.2.2 = (b - y.2.1 * u y.2.2) / l y.2.2 :=
    congrArg (fun z : Site => z.2.1) he
  rw [hxy,div_left_inj₀ (hl.positive y.2.2).ne',sub_right_inj,
    mul_left_inj' (hu.positive y.2.2).ne'] at ht
  exact Prod.ext ((show x.1 = 0 from hx.1).trans (show y.1 = 0 from hy.1).symm) (Prod.ext ht hxy)


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
