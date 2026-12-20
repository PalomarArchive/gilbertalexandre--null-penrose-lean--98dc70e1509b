module

public import NullPenrose.Restart.CornerStereoCanonical
public import NullPenrose.Restart.GaugeStereoCovariance
public import NullPenrose.Restart.CornerEinsteinAtlas
public import NullPenrose.Restart.CornerStereoInitial

/-!
# Geometric overlap data for the Einstein–Maxwell development

The prescribed field overlap on the two legs gives exactly the
compatibility needed for the atlas theorem, independently of the
choice of initial extensions away from the legs.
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

open Einstein Quasilinear.Wave
open Transverse (slab)
open RadialChart (Index)
variable {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
variable {q : Slice} {Z : Set Slice} {ν U V V' : ℝ}

theorem transfer_values {f g : Slice → Value}
    (hm : metric f (toChart q) = metric g (toChart q))
    (ha : potential f (toChart q) = potential g (toChart q)) : f q = g q := by
  rw [metric,metric,from_to] at hm
  rw [potential,potential,from_to] at ha
  exact value_ext (fun r s => congrArg (fun M : Mat => M r s) hm) (fun r => congrFun ha r)

theorem LegPatch.transfer (L : LegPatch u v O D G A) (h : Traces u v O G A)
    (hp : q.2.2 ∈ cover.overlap i j) (hu : toChart q u = 0) (ht : toChart q v ∈ O) :
    L.fields i q = transfer (cover.change i j) (action i j) (L.fields j) q := by
  have he := h i j _ ((domain_mk _ _ _).mpr hp) hu ht
  apply transfer_values
  · rw [metric_transfer,fields,fields,metric_encode,metric_encode]
    exact he.1
  · rw [potential_transfer,fields,fields,potential_encode,potential_encode]
    exact he.2.1

def InitialValues (f : Bool → Slice → Value) (U V : ℝ) (l r : Bool → Slice → Value) : Prop :=
  ∀ i, ∀ q ∈ slab U V (cover.angle i).target,
    (q.1 = 0 → f i q = l i q) ∧ (q.2.1 = 0 → f i q = r i q)

theorem axis_transfer {f : Bool → Slice → Value}
    (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hl : Traces 1 0 O G A) (hr : Traces 0 1 P H T)
    (hO : Icc 0 V ⊆ O) (hP : Icc 0 U ⊆ P)
    (he : InitialValues f U V L.fields R.fields)
    (i j : Bool) (q : Slice) (hq : q ∈ slab U V (cover.overlap i j)) (ha : q ∈ axes) :
    f i q = transfer (cover.change i j) (action i j) (f j) q := by
  have hi := he i q ⟨hq.1,hq.2.1,hq.2.2.1⟩
  have hj := he j (cover.change i j q) ⟨hq.1,hq.2.1,(cover.angle j).map_source hq.2.2.2⟩
  rcases ha with hu|hv
  · rw [hi.1 hu,L.transfer hl hq.2.2 hu (hO hq.2.1),transfer,transfer,hj.1 hu]
  · rw [hi.2 hv,R.transfer hr hq.2.2 hv (hP hq.1),transfer,transfer,hj.2 hv]

/-- Once the chartwise initial extensions have the indicated traces,
the geometric input supplies every overlap and compactness condition of
the global gluing theorem. -/
theorem atlas_of_values {f : Bool → Slice → Value} {Ω : Bool → Set Slice}
    (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hl : Traces 1 0 O G A) (hr : Traces 0 1 P H T)
    (hO : Icc 0 V ⊆ O) (hP : Icc 0 U ⊆ P)
    (he : InitialValues f U V L.fields R.fields)
    (hU : 0 < U) (hV : 0 < V') (ht : V' < V)
    (S : Stereo.Sources) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (ho : ∀ i, IsOpen (Ω i)) (hi : ∀ i, Initial (S.data i) ν (f i) (Ω i))
    (ha : ∀ i, longLeg V (closure (cover.angle i).target) ⊆ Ω i) :
    ∃ d ∈ Ioo 0 U, ∃ w, Einstein.Development cover S.data ν f w action d V' :=
  Einstein.atlas hU hV ht hf ho hi target_compact ha (S.equation_covariant ν U V)
    (axis_transfer L R hl hr hO hP he)

end NullPenrose.Characteristic.Goursat.Chart.Stereo
