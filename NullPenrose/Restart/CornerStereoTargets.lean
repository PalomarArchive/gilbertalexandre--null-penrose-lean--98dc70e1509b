module

public import NullPenrose.Restart.CornerStereoCross
public import NullPenrose.Restart.CornerLegTarget

/-!
# Initial data for the triangular Einstein–Maxwell equations

On one common open neighborhood the two chartwise targets use the same
covariant gauge sources. The only field equations on each input jet are
the unreduced characteristic constraints.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix

variable {i j k : Bool} {p : Spacetime}

open Pulse.Development
open RadialChart (Mat Index Event)


open GaugeData.Leg
open Finset

variable {u v : Index} {g g' : Spacetime → Mat} {a a' : Spacetime → Spacetime}

open Einstein

variable {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
variable {Z : Set Slice} {ν U V : ℝ}

def axisSection (u : Index) (Z : Set Slice) : Set Spacetime :=
  {p | p u = 0 ∧ fromChart p ∈ Z}

theorem axis_through (ho : IsOpen Z) (hp : p ∈ axisSection u Z) :
    GaugeData.Leg.Through u (axisSection u Z) p := by
  intro r hr
  apply uniqueDiffWithinAt_of_mem_nhds
  have hc := (hasDerivAt_update p r (p r)).continuousAt.tendsto
  rw [Function.update_eq_self] at hc
  filter_upwards [(fromChart.continuous.continuousAt.tendsto.comp hc).eventually
    (ho.eventually_mem hp.2)] with t ht
  exact ⟨by rw [Function.update_of_ne hr.symm,hp.1],ht⟩

def DataEquations (u v : Index) (ν : ℝ) (O : Set ℝ) (D : Set Plane)
    (G : MetricFamily) (A : PotentialFamily) : Prop :=
  ∀ i, ∀ p ∈ LegStrip u v O D, Constraints u v (G i) (A i) ν p ∧ A i p v = 0

def LegPatch.fields (L : LegPatch u v O D G A) (i : Bool) : Slice → Value :=
  encodeField (G i) (A i) (L.symmetric i)

theorem LegPatch.fields_smooth (L : LegPatch u v O D G A) (i : Bool) :
    ContDiff ℝ ∞ (L.fields i) := encode_smooth (L.metric i) (L.potential i) (L.symmetric i)

theorem LegPatch.target (L : LegPatch u v O D G A) (he : DataEquations u v ν O D G A)
    (ho : IsOpen Z) (hc : axisSection u Z ⊆ LegStrip u v O D)
    {B : GaugeData} (hp : ∀ q ∈ Z, toChart q u = 0 →
      Prescription u v B (G i) (A i) (toChart q)) :
    Hierarchy.Target u v B ν (L.fields i) (axisSection u Z) := by
  refine ⟨fun _ hq => axis_through ho hq,?_,?_,?_⟩
  · intro q hq
    have h := hp _ hq.2 (by rw [to_from]; exact hq.1)
    rw [to_from] at h
    rw [fields,metric_encode,potential_encode]
    exact h
  · rw [fields,metric_encode,potential_encode]
    exact fun _ hq => (he i _ (hc hq)).1
  · rw [fields,potential_encode]
    exact fun _ hq => (he i _ (hc hq)).2

theorem targets (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hL : Traces 1 0 O G A) (hR : Traces 0 1 P H T) (hm : Compatible D G H A T)
    (eL : DataEquations 1 0 ν O D G A) (eR : DataEquations 0 1 ν P D H T)
    (hV : 0 ≤ V) (hO : Icc 0 V ⊆ O) (hU : 0 ≤ U) (hP : Icc 0 U ⊆ P) :
    ∃ (S : Stereo.Sources) (Z : Set Slice), IsOpen Z ∧ Z ⊆ P ×ˢ O ×ˢ D ∧
      (∀ i, Icc 0 U ×ˢ Icc 0 V ×ˢ closure (cover.angle i).target ⊆ Z) ∧
      (∀ i, Hierarchy.Target 1 0 (S.data i) ν (L.fields i) (axisSection 1 Z)) ∧
      (∀ i, Hierarchy.Target 0 1 (S.data i) ν (R.fields i) (axisSection 0 Z)) := by
  obtain ⟨S,Z,hz,hzd,hcover,h₁,h₂⟩ := prescribe_around L R hL hR hm
    isClosed_Icc hO (left_mem_Icc.mpr hV) isClosed_Icc hP (left_mem_Icc.mpr hU)
  refine ⟨S,Z,hz,hzd,hcover,fun i => L.target eL hz ?_ (h₁ i),fun i => R.target eR hz ?_ (h₂ i)⟩
  · exact fun _ hq => ⟨hq.1,(hzd hq.2).2.1,(hzd hq.2).2.2⟩
  · exact fun _ hq => ⟨hq.1,(hzd hq.2).1,(hzd hq.2).2.2⟩

end NullPenrose.Characteristic.Goursat.Chart.Stereo
