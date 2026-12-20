module

public import NullPenrose.Restart.CornerStereoTargets
public import NullPenrose.Restart.CornerLegInitial
public import NullPenrose.Restart.CornerFace

/-!
# Corner derivatives for two independent leg targets

The initial changes of normal derivative have no protected components.
Solving the two hierarchies with these initial values gives identical
full first jets on the corner without requiring that the target jets
already agree there.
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
open Hierarchy (CorrectionWith initialCorrection initialCorrection_low initialCorrection_smooth)
open Leg (Parameters)

variable {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
variable {Z : Set Slice} {ν U V : ℝ} {x : Plane}

theorem Compatible.initial (h : Compatible D G H A T)
    (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hO : 0 ∈ O) (hP : 0 ∈ P) (i : Bool) (hx : x ∈ D) :
    Hierarchy.Through 1 0 0 (initialCorrection 1 (L.fields i) (R.fields i) x) 0 ∧
      Hierarchy.Through 0 1 0 (initialCorrection 0 (R.fields i) (L.fields i) x) 0 := by
  let p := toChart (0,0,x)
  have hu : p 1 = 0 := rfl
  have hv : p 0 = 0 := rfl
  have hd : (fromChart p).2.2 ∈ D := by simpa only [p,from_to] using hx
  have hc := h i p hv hu hd
  have hl : p ∈ LegStrip 1 0 O D := ⟨hu,hO,hd⟩
  have hr : p ∈ LegStrip 0 1 P D := ⟨hv,hP,hd⟩
  constructor
  · refine initialCorrection_low (L.fields_smooth i) (R.fields_smooth i) ?_ ?_ ?_ ?_ <;>
      simp only [LegPatch.fields,metric_encode,potential_encode]
    · exact R.jet i hr
    · exact L.affine i p hl
    · exact fun r hs => (hc.torsion r hs).1
    · exact hc.corner_field
  · refine initialCorrection_low (R.fields_smooth i) (L.fields_smooth i) ?_ ?_ ?_ ?_ <;>
      simp only [LegPatch.fields,metric_encode,potential_encode]
    · exact L.jet i hl
    · exact R.affine i p hr
    · intro r hs
      rw [screen_swap 1 0] at hs
      exact (hc.torsion r hs).2
    · change pdA (T i) p 1 0 - pdA (A i) p 0 1 = electric 0 1 (pdA (T i) p)
      rw [← neg_sub,hc.corner_field,hc.opposite,neg_neg]

theorem Compatible.solve (h : Compatible D G H A T)
    (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hO : 0 ∈ O) (hP : 0 ∈ P) (hz : Z ⊆ P ×ˢ O ×ˢ D) {B : GaugeData}
    (hl : Hierarchy.Target 1 0 B ν (L.fields i) (axisSection 1 Z))
    (hr : Hierarchy.Target 0 1 B ν (R.fields i) (axisSection 0 Z))
    {K J : Set Parameters} (hk : IsCompact K) (hj : IsCompact J)
    (hi : ∀ z ∈ K, Face.u.includeLeg z ∈ Z) (hi' : ∀ z ∈ J, Face.v.includeLeg z ∈ Z) :
    ∃ Y W,
      CorrectionWith 1 0 B ν (L.fields i) Face.u.includeLeg Y K
        (initialCorrection 1 (L.fields i) (R.fields i)) ∧
      CorrectionWith 0 1 B ν (R.fields i) Face.v.includeLeg W J
        (initialCorrection 0 (R.fields i) (L.fields i)) := by
  have he (z) (hs : z ∈ K) : toChart (Face.u.includeLeg z) ∈ axisSection 1 Z :=
    ⟨rfl,by rw [from_to]; exact hi z hs⟩
  have he' (z) (hs : z ∈ J) : toChart (Face.v.includeLeg z) ∈ axisSection 0 Z :=
    ⟨rfl,by rw [from_to]; exact hi' z hs⟩
  have hf := L.fields_smooth i
  have hg := R.fields_smooth i
  obtain ⟨Y,hY⟩ := hl.solve_with_corner hf hk he (initialCorrection_smooth 1 hf hg)
    (fun x hx => (h.initial L R hO hP i (x := x) (hz (hi _ hx)).2.2).1)
  obtain ⟨W,hW⟩ := hr.solve_with_corner hg hj he' (initialCorrection_smooth 0 hg hf)
    (fun x hx => (h.initial L R hO hP i (x := x) (hz (hi' _ hx)).2.2).2)
  exact ⟨Y,W,hY,hW⟩

theorem Compatible.corner (h : Compatible D G H A T)
    (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (i : Bool) (hx : x ∈ D) :
    L.fields i (0,0,x) = R.fields i (0,0,x) := by
  have hc := h i (toChart (0,0,x)) rfl rfl (by rwa [from_to])
  have he := hc.section_eq.self_of_nhds rfl rfl
  apply value_ext
  · intro r s
    exact congrArg (fun M : Mat => M r s) he.1
  · intro r
    exact congrFun he.2 r

theorem Compatible.angular (h : Compatible D G H A T)
    (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (i : Bool) (hx : x ∈ D) {r : Index} (hr : r ∈ screen 1 0) :
    first (L.fields i) (0,0,x) r = first (R.fields i) (0,0,x) r := by
  have hc := (h i (toChart (0,0,x)) rfl rfl (by rwa [from_to])).toMatch rfl rfl
  have hm : pdM (metric (L.fields i)) (toChart (0,0,x)) r =
      pdM (metric (R.fields i)) (toChart (0,0,x)) r := by
    simp only [LegPatch.fields,metric_encode]
    exact hc.metric_angles r hr
  have ha (s) : pdA (potential (L.fields i)) (toChart (0,0,x)) r s =
      pdA (potential (R.fields i)) (toChart (0,0,x)) r s := by
    simp only [LegPatch.fields,potential_encode]
    exact hc.potential_angles r hr s
  rw [metric_first (L.fields_smooth i),metric_first (R.fields_smooth i)] at hm
  apply value_ext
  · intro a b
    exact congrArg (fun M : Mat => M a b) hm
  · intro s
    have he := ha s
    rw [potential_first (L.fields_smooth i),potential_first (R.fields_smooth i)] at he
    exact he

theorem Compatible.corrected_first (h : Compatible D G H A T)
    (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (i : Bool) (hx : x ∈ D) {Y W : Value}
    (hy : Y = initialCorrection 1 (L.fields i) (R.fields i) x)
    (hw : W = initialCorrection 0 (R.fields i) (L.fields i) x) :
    Hierarchy.corrected 1 (first (L.fields i) (0,0,x)) Y =
      Hierarchy.corrected 0 (first (R.fields i) (0,0,x)) W := by
  funext r
  by_cases hr : r = 1
  · rw [hr,Hierarchy.corrected_self,Hierarchy.corrected_other (by decide : (1 : Index) ≠ 0),
      hy,initialCorrection]
    abel
  by_cases hr' : r = 0
  · rw [hr',Hierarchy.corrected_self,Hierarchy.corrected_other (by decide : (0 : Index) ≠ 1),
      hw,initialCorrection]
    abel
  rw [Hierarchy.corrected_other hr,Hierarchy.corrected_other hr']
  exact h.angular L R i hx (mem_screen.mpr ⟨hr,hr'⟩)

theorem Compatible.corrected (h : Compatible D G H A T)
    (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (i : Bool) (hx : x ∈ D) {Y W : Parameters → Value}
    {K J : Set Parameters} {B : GaugeData} (hk : (0,x) ∈ K) (hj : (0,x) ∈ J)
    (hy : CorrectionWith 1 0 B ν (L.fields i) Face.u.includeLeg Y K
      (initialCorrection 1 (L.fields i) (R.fields i)))
    (hw : CorrectionWith 0 1 B ν (R.fields i) Face.v.includeLeg W J
      (initialCorrection 0 (R.fields i) (L.fields i))) :
    Hierarchy.corrected 1 (first (L.fields i) (0,0,x)) (Y (0,x)) =
      Hierarchy.corrected 0 (first (R.fields i) (0,0,x)) (W (0,x)) :=
  h.corrected_first L R i hx (hy.corner x hk) (hw.corner x hj)

end NullPenrose.Characteristic.Goursat.Chart.Stereo
