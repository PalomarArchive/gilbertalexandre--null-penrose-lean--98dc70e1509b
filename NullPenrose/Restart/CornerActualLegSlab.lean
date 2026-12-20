module

public import NullPenrose.Restart.CornerActualLegWindow
public import NullPenrose.Restart.CornerGlobalHorizon

/-!
# Recovering the old slab from a solved optical pair
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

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

open Chart.Einstein Chart.Stereo Chart.Stereo.Global

variable {ν U V : ℝ} {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily}
    {A T : PotentialFamily} {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {S : Stereo.Sources} {r w : Bool → Slice → Value}

theorem old_slab (h : Realized L R ν U V S r w) (hU : 0 < U) (hV : 0 < V)
    (ho : Icc 0 V ⊆ O) (hp : ScreenPositive 1 0 O D G) (he : DataEquations 1 0 ν O D G A) :
    OldSlab ν U V (globalField w) := by
  have hh (i : Bool) (p : Spacetime) (ht : p 0 ∈ Ioo 0 V) (hs : p 1 = 0) :
      Horizon (globalField w i) (fromChart p) :=
    globalField_horizon h hU hV ho hp he i (q := fromChart p) hs (Ioo_subset_Icc_self ht)
  refine ⟨hU,hV,globalField_smooth h.physical.reduced.smooth,globalField_coherent w,
    fun i _ hu hv => globalField_physical h.physical hU hV i hu hv,?_,?_,?_⟩
  · intro i p ht hs
    simpa only [to_from] using (hh i p ht hs).block
  · intro i p ht hs
    simpa only [to_from] using (hh i p ht hs).affine
  · intro i p ht hs
    simpa only [to_from] using (hh i p ht hs).potential

theorem core_reading {a : ℝ} {l u : Stereo.Sphere → ℝ} {i : Bool} {x : Plane}
    {B : Mat} {ρ : Plane → ℝ} (h : Realized L R ν U V S r w)
    (hU : 0 < U) (hV : 0 < V) (hx : x ∈ cover.common i i)
    (hv : oldCut a (localFactor l i) x ∈ Icc 0 V)
    (hr : Reading (G i (toChart (0,oldCut a (localFactor l i) x,x)))
      (pdM (G i) (toChart (0,oldCut a (localFactor l i) x,x)))
      a (localFactor l i) (localFactor u i) x B ρ) :
    Reading (metric (globalField w i) ((reversed (globalField w) a l u i).point (0,x)))
      (pdM (metric (globalField w i)) ((reversed (globalField w) a l u i).point (0,x)))
      a (localFactor l i) (localFactor u i) x B ρ := by
  let q : Slice := (0,oldCut a (localFactor l i) x,x)
  have hq : q ∈ slab U V (cover.common i i) := ⟨left_mem_Icc.mpr hU.le,hv,hx⟩
  have hf := globalField_fixed h hU hV hq .u rfl
  have hm := hf.metric
  have hd := hf.tangent 0 (by decide)
  have hs (i : Index) (hi : i ≠ 1) := hf.shift i hi
  simp only [Face.t,Face.n,Face.opposite,paired,LegPatch.fields,metric_encode] at hm hd hs
  have hpt : (reversed (globalField w) a l u i).point (0,x) = toChart q := by
    simp only [reversed,leg,Graph.point,height,zero_mul,sub_zero,q]
  rw [hpt,hm]
  refine ⟨fun i hi j hj => ?_,fun y => ?_,hr.upper⟩
  · rw [hd]
    exact hr.firstForm i hi j hj
  · refine Eq.trans ?_ (hr.connection y)
    exact Finset.sum_congr rfl fun i hi => by rw [hs i (mem_screen.mp hi).1]


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
