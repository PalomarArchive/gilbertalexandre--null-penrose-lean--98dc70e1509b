module

public import NullPenrose.Restart.CornerStereoAtlas
public import NullPenrose.Restart.CornerLegPair

/-!
# From geometric data to a compatible pair of reduced targets

The inverse screen positivity and the corner matching identities give
all the conditions for solving the two transverse hierarchies together
in each stereographic chart.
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
open Transverse (slab)

variable {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
variable {Z : Set Slice} {ν U V : ℝ}

def ScreenPositive (u v : Index) (O : Set ℝ) (D : Set Plane) (M : MetricFamily) :=
  ∀ i, ∀ p ∈ LegStrip u v O D, AngularPositive (M i p)

def paired (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T) (i : Bool) :
    Face → Slice → Value
  | .u => L.fields i
  | .v => R.fields i

theorem targets_of_legs (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hL : ScreenPositive 1 0 O D G) (hR : ScreenPositive 0 1 P D H)
    (hm : Compatible D G H A T)
    (hO : 0 ∈ O) (hP : 0 ∈ P) (hz : Z ⊆ P ×ˢ O ×ˢ D)
    {B : GaugeData}
    (hl : Hierarchy.Target 1 0 B ν (L.fields i) (axisSection 1 Z))
    (hr : Hierarchy.Target 0 1 B ν (R.fields i) (axisSection 0 Z)) :
    Einstein.Targets B ν (paired L R i) Z := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro s
    cases s
    · exact L.fields_smooth i
    · exact R.fields_smooth i
  · intro s
    cases s
    · exact hl
    · exact hr
  · intro s z hq
    cases s
    · have hp : toChart (Face.u.includeLeg z) ∈ LegStrip 1 0 O D := by
        refine ⟨rfl,(hz hq).2.1,?_⟩
        rw [from_to]
        exact (hz hq).2.2
      have he := L.canonical hp (hL i _ hp)
      rw [from_to] at he
      exact he
    · have hp : toChart (Face.v.includeLeg z) ∈ LegStrip 0 1 P D := by
        refine ⟨rfl,(hz hq).1,?_⟩
        rw [from_to]
        exact (hz hq).2.2
      have he := R.canonical hp (hR i _ hp)
      rw [from_to] at he
      exact he
  · exact fun _ hx => hm.corner L R i (hz hx).2.2
  · intro s x hx
    have he := hm.initial L R hO hP i (x := x) (hz hx).2.2
    cases s
    · exact he.1
    · exact he.2

theorem stereo_pair (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hL : ScreenPositive 1 0 O D G) (hR : ScreenPositive 0 1 P D H)
    (tL : Traces 1 0 O G A) (tR : Traces 0 1 P H T) (hm : Compatible D G H A T)
    (eL : DataEquations 1 0 ν O D G A) (eR : DataEquations 0 1 ν P D H T)
    (hV : 0 ≤ V) (hO : Icc 0 V ⊆ O) (hU : 0 ≤ U) (hP : Icc 0 U ⊆ P) :
    ∃ (S : Stereo.Sources) (Z : Set Slice), IsOpen Z ∧ Z ⊆ P ×ˢ O ×ˢ D ∧
      (∀ i, slab U V (closure (cover.angle i).target) ⊆ Z) ∧
      (∀ i, Einstein.Targets (S.data i) ν (paired L R i) Z) := by
  obtain ⟨S,W,hw,hz,hk,hl,hr⟩ := targets L R tL tR hm eL eR hV hO hU hP
  exact ⟨S,W,hw,hz,hk,fun i => targets_of_legs L R hL hR hm
    (hO (left_mem_Icc.mpr hV)) (hP (left_mem_Icc.mpr hU)) hz (hl i) (hr i)⟩

end NullPenrose.Characteristic.Goursat.Chart.Stereo
