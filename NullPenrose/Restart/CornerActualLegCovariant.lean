module

public import NullPenrose.Restart.CornerActualLegPullback
public import NullPenrose.Restart.CornerCollar

/-!
# The electrovacuum equations on the physical affine cylinder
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

variable {Y : OpenPartialHomeomorph Site Site} {w : Bool → Slice → Value}
    {p : Spacetime} {i j : Bool} {q : Slice} {ν : ℝ}

theorem pulled_change (hY : Smooth Y) (hZ : Smooth Y.symm) (hw : Global.Coherent w)
    (hx : event i (toChart q) ∈ Y.source) (hj : Y (event i (toChart q)) ∈ valid j)
    (hs : ContDiffAt ℝ ∞ (w j) (fromChart (expression Y i j (toChart q))))
    (hu : IsUnit (metric (w j) (expression Y i j (toChart q)))) :
    Rechart.Change (expression Y i j) (metric (pulled Y w i)) (metric (w j)) (toChart q) := by
  have hs' := pulled_smooth hY hw hx hj hs
  have hm := (pulled_pair hY hw hx hj).1
  have hd := expression_unit hY hZ hx hj
  have hu' : IsUnit (metric (pulled Y w i) (toChart q)) := by
    rw [hm.self_of_nhds,pullMetric]
    exact (((isUnit_transpose _).mpr hd).mul hu).mul hd
  refine ⟨(expression_smooth hY hx hj).of_le (by simp),
    Gauge.regular_at (metric_smooth_at hs') (Eventually.of_forall fun _ => metric_symm _) hu',
    ?_,hm⟩
  have hg := metric_smooth_at hs
  rw [to_from] at hg
  exact Gauge.regular_at hg (Eventually.of_forall fun _ => metric_symm _) hu

theorem pulled_physical (hY : Smooth Y) (hZ : Smooth Y.symm) (hw : Global.Coherent w)
    (hx : event i (toChart q) ∈ Y.source) (hj : Y (event i (toChart q)) ∈ valid j)
    (hs : ContDiffAt ℝ ∞ (w j) (fromChart (expression Y i j (toChart q))))
    (hp : Global.Physical ν (w j) (fromChart (expression Y i j (toChart q)))) :
    Global.Physical ν (pulled Y w i) q := by
  have he := hp.equations
  have hl := hp.signature
  have hd := potential_smooth_at hs
  rw [to_from] at he hl hd
  have hc := pulled_change hY hZ hw hx hj hs he.nonsingular
  exact ⟨hc.lorentzian hl,hc.physical
    (potential_smooth_at (pulled_smooth hY hw hx hj hs)) hd (pulled_pair hY hw hx hj).2 he⟩

/-- The original affine coordinate and both angular charts carry a single
smooth electrovac field. The pullback includes the transverse potential. -/
structure Solved (ν ε : ℝ) (W : Set ℝ) (z : Bool → Slice → Value) : Prop where
  positive : 0 < ε
  opened : IsOpen W
  smooth : ∀ i q, q.1 ∈ Ioo (-ε) ε → q.2.1 ∈ W → ContDiffAt ℝ ∞ (z i) q
  coherent : Global.Coherent z
  physical : ∀ i q, q.1 ∈ Ioo (-ε) ε → q.2.1 ∈ W → Global.Physical ν (z i) q

variable {s₁ s₂ sTop b d V ε : ℝ} {W O : Set ℝ} {D : Set Plane}
    {u : Sphere → ℝ} {G : MetricFamily} {T : PotentialFamily}

theorem PhysicalCollar.solved {L : LegPatch 1 0 O D G T}
    (hc : PhysicalCollar Y s₁ s₂ sTop u b d V ε W) (hs : Collared L ν b d V w) :
    Solved ν ε W (pulled Y w) := by
  have both (i : Bool) (q : Slice) (h₁ : q.1 ∈ Ioo (-ε) ε) (h₂ : q.2.1 ∈ W) :
      ContDiffAt ℝ ∞ (pulled Y w i) q ∧ Global.Physical ν (pulled Y w i) q := by
    have hx : event i (toChart q) ∈ band ε W := by
      rw [event,from_to]
      exact ⟨h₁,h₂,mem_univ _⟩
    let j := selected (Y (event i (toChart q))).2.2
    have hj : Y (event i (toChart q)) ∈ valid j := valid_selected _
    have hq : fromChart (expression Y i j (toChart q)) ∈ collar b d V univ := by
      have hy := hc.lands hx
      rw [← event_expression hj] at hy
      exact ⟨hy.1,hy.2.1,mem_univ _⟩
    exact ⟨pulled_smooth hc.smooth hs.coherent (hc.domain hx) hj (hs.smooth j _ hq),
      pulled_physical hc.smooth hc.smooth_inv hs.coherent (hc.domain hx) hj
        (hs.smooth j _ hq) (hs.physical j _ hq)⟩
  exact ⟨hc.positive,hc.opened,fun _ _ h₁ h₂ => (both _ _ h₁ h₂).1,coherent Y w,
    fun _ _ h₁ h₂ => (both _ _ h₁ h₂).2⟩


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
