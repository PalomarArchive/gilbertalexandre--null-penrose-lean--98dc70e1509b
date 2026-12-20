module

public import NullPenrose.Restart.CornerGlobalFields
public import NullPenrose.Restart.GaugeNaturalPhysical
public import NullPenrose.Restart.CornerActualCongr

/-!
# Global Lorentzian Einstein–Maxwell extension of the stereographic charts
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Stereo

open Einstein

variable {u v : Index} {i j : Bool} {q : Slice}
    {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
    {Z : Set Slice} {ν U V V' : ℝ}

namespace Global

open NullPenrose.Curvature
open scoped Matrix.Norms.Operator

variable {k : Bool} {p : Spacetime} {x : Plane}
    {f g : Slice → Value} {w : Bool → Slice → Value}

def Coherent (w : Bool → Slice → Value) : Prop :=
  ∀ i j, ∀ q : Slice, q.2.2 ∈ overlap i j →
    w i q = transfer (cover.change i j) (action i j) (w j) q

theorem globalField_coherent (w : Bool → Slice → Value) : Coherent (globalField w) :=
  fun _ _ _ h => globalField_change _ h

theorem Coherent.pair (h : Coherent w) (hp : p ∈ domain i j) :
    metric (w i) p = pullMetric (Φ i j) (metric (w j)) p ∧
      potential (w i) p = Rechart.pullOne (Φ i j) (potential (w j)) p := by
  rw [← metric_transfer,← potential_transfer]
  simp only [metric,potential,h i j _ hp,and_self]

theorem Coherent.germs (h : Coherent w) (hp : p ∈ domain i j) :
    metric (w i) =ᶠ[𝓝 p] pullMetric (Φ i j) (metric (w j)) ∧
      potential (w i) =ᶠ[𝓝 p] Rechart.pullOne (Φ i j) (potential (w j)) :=
  ⟨((domain_open i j).eventually_mem hp).mono fun _ hz => (h.pair hz).1,
   ((domain_open i j).eventually_mem hp).mono fun _ hz => (h.pair hz).2⟩

theorem Coherent.change (h : Coherent w) (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hx : q.2.2 ∈ overlap i j)
    (hu : IsUnit (metric (w j) (toChart (cover.change i j q)))) :
    Rechart.Change (Φ i j) (metric (w i)) (metric (w j)) (toChart q) := by
  have hx' := (domain_mk _ _ _).mpr hx
  have hs (i : Bool) (z : Coord) : (metric (w i) z)ᵀ = metric (w i) z := metric_symm _
  refine ⟨(smooth hx').of_le (by simp),?_,?_,(h.germs hx').1⟩
  · have hi := transferred_unit hx hu
    rw [metric_transfer,← (h.pair hx').1] at hi
    exact Gauge.regular_at (metric_smooth_at (hw i).contDiffAt)
      (Eventually.of_forall (hs i)) hi
  rw [change_mk]
  exact Gauge.regular_at (metric_smooth_at (hw j).contDiffAt) (Eventually.of_forall (hs j)) hu

variable {B : Bool → GaugeData} {r : Bool → Slice → Value}

theorem actual_core (h : Development cover B ν r w action U V)
    (hU : 0 < U) (hV : 0 < V) (hu : q.1 ∈ Icc 0 U) (hv : q.2.1 ∈ Icc 0 V)
    (hx : point i q.2.2 ∈ interior (core i)) :
    Actual (B i) ν (globalField w i) q := by
  have hi : q.2.2 ∈ cover.common i i :=
    ⟨point i q.2.2,⟨interior_subset hx,interior_subset hx⟩,angular_point _ _⟩
  have hh := (h.physical i q ⟨hu,hv,hi⟩).1
  apply hh.congr (globalField_smooth h.reduced.smooth i).contDiffAt
    (h.reduced.smooth i).contDiffAt
  have he := globalField_jets h.overlap h.reduced.smooth hU hV hu hv hx
  rwa [show transfer (cover.change i i) (action i i) (w i) = w i
    from funext (transfer_self _ _)] at he

/-- Covariant geometric equations, independent of an auxiliary choice of
the stereographic reduced gauge. -/
structure Physical (ν : ℝ) (f : Slice → Value) (q : Slice) : Prop where
  signature : Lorentzian (metric f (toChart q))
  equations : EinsteinMaxwellAt (metric f) (exterior (potential f)) ν (toChart q)

theorem Coherent.physical (h : Coherent w) (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hx : q.2.2 ∈ overlap i j) (hp : Physical ν (w j) (cover.change i j q)) :
    Physical ν (w i) q := by
  have hc := h.change hw hx hp.equations.nonsingular
  constructor
  · exact hc.lorentzian (by rw [change_mk];exact hp.signature)
  apply hc.physical (a' := potential (w j)) (potential_smooth_at (hw i).contDiffAt) _
    (h.germs ((domain_mk i j q).mpr hx)).2
  · rw [change_mk];exact hp.equations
  exact (potential_smooth (hw j)).contDiffAt

theorem globalField_physical (h : Development cover B ν r w action U V)
    (hU : 0 < U) (hV : 0 < V) (i : Bool) (hu : q.1 ∈ Icc 0 U) (hv : q.2.1 ∈ Icc 0 V) :
    Physical ν (globalField w i) q := by
  obtain ⟨j,hj⟩ := core_covers (point i q.2.2)
  have hx : q.2.2 ∈ overlap i j := region_subset hj
  have ha := actual_core (i := j) (q := cover.change i j q) h hU hV hu hv
    (by rw [same hx]; exact hj)
  exact (globalField_coherent w).physical (globalField_smooth h.reduced.smooth) hx
    ⟨ha.signature,ha.physical⟩

theorem common_core (i : Bool) :
    cover.common i i = Metric.closedBall (0:Plane) (3/2) := by
  ext y
  constructor
  · rintro ⟨x,⟨⟨z,hz,rfl⟩,_⟩,rfl⟩
    rwa [cover_angle,angular_point]
  intro hy
  have hi : point i y ∈ core i := ⟨y,hy,rfl⟩
  exact ⟨point i y,⟨hi,hi⟩,angular_point i y⟩

theorem common_diff (i : Bool) : UniqueDiffOn ℝ (cover.common i i) := by
  rw [common_core]
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  exact ⟨0,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))⟩

theorem globalField_eq_core (hc : cover.Consistent w action U V) (i : Bool) :
    EqOn (globalField w i) (w i) (slab U V (cover.common i i)) := by
  intro p hp
  have hx := hp.2.2
  rw [common_core] at hx
  exact globalField_core hc hp.1 hp.2.1 ⟨_,hx,rfl⟩

theorem globalField_jets_on_core (h : Development cover B ν r w action U V)
    (hU : 0 < U) (hV : 0 < V)
    (hq : q ∈ slab U V (cover.common i i)) (n : ℕ) :
    iteratedFDeriv ℝ n (globalField w i) q = iteratedFDeriv ℝ n (w i) q := by
  have hd : UniqueDiffOn ℝ (slab U V (cover.common i i)) :=
    (uniqueDiffOn_Icc hU).prod ((uniqueDiffOn_Icc hV).prod (common_diff i))
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hd
    ((globalField_smooth h.reduced.smooth i).contDiffAt.of_le (by simp)) hq,
    ← iteratedFDerivWithin_eq_iteratedFDeriv hd
    ((h.reduced.smooth i).contDiffAt.of_le (by simp)) hq,
    iteratedFDerivWithin_congr (globalField_eq_core h.overlap i) hq]

theorem globalField_actual (h : Development cover B ν r w action U V)
    (hU : 0 < U) (hV : 0 < V) (hq : q ∈ slab U V (cover.common i i)) :
    Actual (B i) ν (globalField w i) q :=
  (h.physical i q hq).1.congr (globalField_smooth h.reduced.smooth i).contDiffAt
    (h.reduced.smooth i).contDiffAt (globalField_jets_on_core h hU hV hq)

theorem globalField_fixed {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {S : Sources} (h : Realized L R ν U V S r w) (hU : 0 < U) (hV : 0 < V)
    (hq : q ∈ slab U V (cover.common i i)) (s : Face) (hs : toChart q s.n = 0) :
    Fixed s (paired L R i s) (globalField w i) q := by
  have hx := h.physical.reduced.smooth
  apply (h.fixed _ _ hq s hs).fixed.transfer (hx i) (globalField_smooth hx i)
    (globalField_eq_core h.physical.overlap i hq)
  funext a
  have ht := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := globalField w i) (x := q)
    (fun _ => axis a)
  rw [globalField_jets_on_core h.physical hU hV hq,iteratedFDeriv_one_apply] at ht
  exact ht.symm

end Global

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
