module

public import NullPenrose.Restart.CornerActualLegCoordinate

/-!
# Coherent pullback of the metric and potential through the collar diffeomorphism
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

open Stereo Quasilinear.Wave

def mapped (Y : OpenPartialHomeomorph Site Site) (w : Bool → Slice → Value)
    (i j : Bool) (p : Spacetime) : Value :=
  packed (jacMat (expression Y i j) p) (w j (fromChart (expression Y i j p)))

def selectedPull (Y : OpenPartialHomeomorph Site Site) (w : Bool → Slice → Value)
    (i : Bool) (p : Spacetime) : Value :=
  mapped Y w i (selected (Y (event i p)).2.2) p

/-- Select an angular representative at the source as well as the
target. This gives a coherent collection of fields on the full charts.
On the geometric domain every admissible pair gives the same pullback. -/
def pulled (Y : OpenPartialHomeomorph Site Site) (w : Bool → Slice → Value)
    (i : Bool) (q : Slice) : Value :=
  let k := selected (Stereo.point i q.2.2)
  action i k q (selectedPull Y w k (toChart (cover.change i k q)))

variable {Y : OpenPartialHomeomorph Site Site} {w : Bool → Slice → Value}
    {p : Spacetime} {i j k : Bool} {q : Slice}

theorem coherent (Y : OpenPartialHomeomorph Site Site) (w : Bool → Slice → Value) :
    Global.Coherent (pulled Y w) := by
  intro i j q hq
  have hk : q.2.2 ∈ Global.overlap i (selected (Stereo.point i q.2.2)) :=
    (Stereo.core_inside _ (interior_subset (Stereo.core_covers (Stereo.point i q.2.2)).choose_spec)).1
  simp only [pulled,transfer,Global.same hq,Global.compose hq,Global.action_compose hq hk]

theorem mapped_target (hY : Smooth Y) (hw : Global.Coherent w)
    (hx : event i p ∈ Y.source) (hj : Y (event i p) ∈ valid j)
    (hk : Y (event i p) ∈ valid k) :
    mapped Y w i j p = mapped Y w i k p := by
  have hh : expression Y i j p ∈ Global.domain j k := in_domain hj hk
  have hc := hw j k (fromChart (expression Y i j p)) hh
  have hjac := jacobian_comp ((expression_smooth hY hx hj).differentiableAt (by simp))
    ((Global.smooth hh).differentiableAt (by simp)) (expression_change hx hj k)
  rw [mapped,mapped,hc,transfer,action,to_from,packed_mul,hjac,
    (expression_change hx hj k).self_of_nhds,Function.comp_apply,Stereo.Φ,from_to]

theorem mapped_source (hY : Smooth Y) (hp : p ∈ Global.domain i j)
    (hx : event i p ∈ Y.source) (hk : Y (event i p) ∈ valid k) :
    mapped Y w i k p =
      packed (jacMat (Stereo.Φ i j) p) (mapped Y w j k (Stereo.Φ i j p)) := by
  have hD : ContDiffAt ℝ ∞ (expression Y j k) (Stereo.Φ i j p) := by
    apply expression_smooth hY
    · rwa [event_change hp]
    · rwa [event_change hp]
  have hjac := jacobian_comp ((Global.smooth hp).differentiableAt (by simp))
    (hD.differentiableAt (by simp)) (change_expression Y hp k)
  rw [mapped,mapped,packed_mul,hjac,(change_expression Y hp k).self_of_nhds]
  rfl

theorem selected_eq (hY : Smooth Y) (hw : Global.Coherent w)
    (hx : event i p ∈ Y.source) (hj : Y (event i p) ∈ valid j) :
    selectedPull Y w i p = mapped Y w i j p :=
  mapped_target hY hw hx (valid_selected _) hj

theorem pulled_eq (hY : Smooth Y) (hw : Global.Coherent w)
    (hx : event i p ∈ Y.source) (hj : Y (event i p) ∈ valid j) :
    pulled Y w i (fromChart p) = mapped Y w i j p := by
  let k := selected (event i p).2.2
  have hk : p ∈ Global.domain i k := valid_selected (event i p)
  have hh := selected_eq (w := w) (p := Stereo.Φ i k p) (i := k) (j := j) hY hw
    (by rwa [event_change hk]) (by rwa [event_change hk])
  rw [mapped_source hY hk hx hj,← hh,pulled,action,to_from]
  rfl

theorem pulled_pair (hY : Smooth Y) (hw : Global.Coherent w)
    (hx : event i p ∈ Y.source) (hj : Y (event i p) ∈ valid j) :
    metric (pulled Y w i) =ᶠ[𝓝 p] pullMetric (expression Y i j) (metric (w j)) ∧
    potential (pulled Y w i) =ᶠ[𝓝 p] Rechart.pullOne (expression Y i j) (potential (w j)) := by
  have hc := (event_continuous i).continuousAt (x := p)
  have ht := (Y.continuousAt hx).comp hc
  have he : ∀ᶠ z in 𝓝 p, pulled Y w i (fromChart z) = mapped Y w i j z := by
    filter_upwards [hc.eventually (Y.open_source.eventually_mem hx),
      ht.eventually ((valid_open j).eventually_mem hj)] with z hz hu
    exact pulled_eq hY hw hz hu
  constructor
  · filter_upwards [he] with z hz
    rw [metric,hz,mapped,metric_packed]
    rfl
  · filter_upwards [he] with z hz
    rw [potential,hz,mapped,potential_packed]
    rfl

theorem mapped_smooth (he : ContDiffAt ℝ ∞ (expression Y i j) p)
    (hw : ContDiffAt ℝ ∞ (w j) (fromChart (expression Y i j p))) :
    ContDiffAt ℝ ∞ (mapped Y w i j) p := by
  let J := jacMat (expression Y i j)
  let F := w j ∘ fromChart ∘ expression Y i j
  have hd (a b : Index) : ContDiffAt ℝ ∞ (fun r => J r a b) p :=
    contDiffAt_jacMat (m := ∞) he (by simp) a b
  have hs : ContDiffAt ℝ ∞ F p :=
    hw.comp p (fromChart.contDiff.contDiffAt.comp p he)
  refine ContDiffAt.prodMk ?_ ?_
  · refine contDiffAt_pi.mpr fun s => ?_
    induction s using Sym2.ind with
    | _ a b =>
      change ContDiffAt ℝ ∞ (fun z => metricL (packed (J z) (F z)) a b) p
      simp only [metric_packed,Rechart.pull_apply]
      exact ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ =>
        ((hd c a).mul (hd d b)).mul ((entry c d).contDiff.contDiffAt.comp p hs)
  · refine contDiffAt_pi.mpr fun b => ?_
    change ContDiffAt ℝ ∞ (fun z => ∑ a, J z a b * potentialL (F z) a) p
    exact ContDiffAt.sum fun a _ =>
      (hd a b).mul ((oneForm a).contDiff.contDiffAt.comp p hs)

theorem pulled_smooth (hY : Smooth Y) (hw : Global.Coherent w)
    (hx : event i (toChart q) ∈ Y.source) (hj : Y (event i (toChart q)) ∈ valid j)
    (hs : ContDiffAt ℝ ∞ (w j) (fromChart (expression Y i j (toChart q)))) :
    ContDiffAt ℝ ∞ (pulled Y w i) q := by
  have hc := (event_continuous i).continuousAt (x := toChart q)
  have ht := (Y.continuousAt hx).comp hc
  have he : (fun p => pulled Y w i (fromChart p)) =ᶠ[𝓝 (toChart q)] mapped Y w i j := by
    filter_upwards [hc.eventually (Y.open_source.eventually_mem hx),
      ht.eventually ((valid_open j).eventually_mem hj)] with z hz hu
    exact pulled_eq hY hw hz hu
  refine ((mapped_smooth (expression_smooth hY hx hj) hs).comp q
    toChart.contDiff.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(toChart.continuous.tendsto q).eventually he] with z hz
  simpa only [Function.comp_apply,from_to] using hz


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
