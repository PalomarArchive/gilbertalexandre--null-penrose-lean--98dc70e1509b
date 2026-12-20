module

public import NullPenrose.Characteristic.QuasilinearUpperCollar
public import NullPenrose.Restart.CornerActualLegPositive

/-!
# The prescribed null block on each leg of the signed collar
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.TransverseFamily Chart.Einstein Chart.Stereo Matrix
open Leg (Parameters)
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat Event)
open scoped Matrix.Norms.Operator

variable {ν W H : ℝ} {I : Set ℝ} {w : Bool → Slice → Value}
    {L R : Bool → LegJet Spacetime} {i j : Bool} {x : Plane} {q : Slice}
    {z : Parameters} {p : Spacetime} {s t : ℝ}

open Quasilinear.Wave
variable {d : ℝ}
variable {K : Set ℝ} {f : Bool → Slice → Value}
variable {c : ℝ}
open GaugeData.Leg
variable {g g' : Spacetime → Mat} {a : Spacetime → Spacetime}
    {O : Set ℝ} {D : Set Plane} {u v : Index}

theorem constraints (hr : Gauge.Regular g p) (he : EinsteinMaxwellAt g (exterior a) ν p) :
    Constraints u v g a ν p := by
  have h := (GaugeWave.einstein_iff hr).mp he.einstein
  have hh (k l) : EinsteinResidual g a ν p k l = 0 := by
    rw [EinsteinResidual,h,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  exact ⟨hh _ _,fun _ _ => hh _ _,by simp [angularTrace,hh],congrFun he.electric _⟩

theorem pd_eq (he : g =ᶠ[𝓝 p] g') (k l m : Index) :
    pdM g p k l m = pdM g' p k l m := by
  have ht := (hasDerivAt_update p k (p k)).continuousAt.tendsto
  rw [Function.update_eq_self] at ht
  exact Filter.EventuallyEq.deriv_eq
    (show (fun t => g (Function.update p k t) l m) =ᶠ[𝓝 (p k)]
      fun t => g' (Function.update p k t) l m from
        (ht.eventually he).mono fun _ hz => congrArg (fun A : Mat => A l m) hz)

theorem leg_form {A : LegJet Spacetime} {U : Slice → Spacetime} {s : Face}
    (he : g' =ᶠ[𝓝 (toChart (s.includeLeg z))] pullMetric (change U) g)
    (hh : ∀ᶠ r in 𝓝 z, Represents U s A r ∧ A.Directed g r) :
    NullBlock s.n s.t (g' (toChart (s.includeLeg z))) ∧
      pdM g' (toChart (s.includeLeg z)) s.n s.t s.t = 0 := by
  obtain ⟨hr,hd⟩ := hh.self_of_nhds
  constructor
  · rw [he.eq_of_nhds,pullMetric,hr.eval]
    exact hr.block hd.adapted
  rw [pd_eq he]
  exact affine (hh.mono fun _ hy => hy.1) hd.metric hd.smooth
    (hh.mono fun _ hy => hy.2.adapted.normalized) hd.affine

theorem long_point (hp : p ∈ LegStrip 1 0 O D) :
    ∃ z : Parameters, z.1 ∈ O ∧ z.2 ∈ D ∧ p = toChart (0,z) := by
  refine ⟨(fromChart p).2,hp.2.1,hp.2.2,?_⟩
  have hh : (fromChart p).1 = 0 := hp.1
  rw [← hh,Prod.mk.eta,to_from]

theorem short_point (hp : p ∈ LegStrip 0 1 O D) :
    ∃ z : Parameters, z.1 ∈ O ∧ z.2 ∈ D ∧ p = toChart (z.1,0,z.2) := by
  refine ⟨((fromChart p).1,(fromChart p).2.2),hp.2.1,hp.2.2,?_⟩
  have hh : (fromChart p).2.1 = 0 := hp.1
  rw [← hh,Prod.mk.eta,to_from]

namespace Collar

variable (h : Collar ν W H d c I K w f L R)
include h

theorem long_ready (i : Bool) (hz : z.1 ∈ interior K) (hx : z.2 ∈ angularWindow) :
    Ready W H w f L R i (0,z) :=
  h.ready i _ ⟨h.middle,interior_subset hz,subset_closure hx⟩

theorem short_ready (i : Bool) (hz : z.1 ∈ Ioo (-c) c) (hx : z.2 ∈ angularWindow) :
    Ready W H w f L R i (z.1,0,z.2) :=
  h.ready i _ ⟨hz,interior_subset h.zero,subset_closure hx⟩

theorem long_form (i : Bool) (hp : p ∈ LegStrip 1 0 (interior K) angularWindow) :
    NullBlock 1 0 (adaptedMetric f i p) ∧ pdM (adaptedMetric f i) p 1 0 0 = 0 := by
  obtain ⟨z,hz,hx,rfl⟩ := long_point hp
  apply leg_form (s := .u) (z := z) (A := L i) (h.long_ready (z := z) i hz hx).metric
  filter_upwards [continuous_fst.continuousAt.eventually
      (h.old.opened.eventually_mem (h.subset (interior_subset hz))),
    continuous_snd.continuousAt.eventually (isOpen_ball.eventually_mem (window_disk
      (subset_closure hx)))] with r hr hx
  exact ⟨h.short.long h.old (z := r) i hr hx,h.old.directed i r hr⟩

theorem short_form (i : Bool) (hp : p ∈ LegStrip 0 1 (Ioo (-c) c) angularWindow) :
    NullBlock 0 1 (adaptedMetric f i p) ∧ pdM (adaptedMetric f i) p 0 1 1 = 0 := by
  obtain ⟨z,hz,hx,rfl⟩ := short_point hp
  apply leg_form (s := .v) (z := z) (A := R i) (h.short_ready (z := z) i hz hx).metric
  have hz' : z.1 ∈ Ioo (-d) d := Ioo_subset_Ioo (neg_le_neg h.size) h.size hz
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hz'),
    continuous_snd.continuousAt.eventually (isOpen_ball.eventually_mem
      (window_disk (subset_closure hx)))] with r hr hx
  exact ⟨h.short.represents (z := r) i hr hx,h.short.directed i _ _ hr hx⟩


theorem long_patch : LegPatch 1 0 (interior K) angularWindow
    (adaptedMetric f) (adaptedPotential f) :=
  ⟨axes10,isOpen_interior,isOpen_ball,covers_window,h.ext.metric_smooth,Extension.symmetric,
    h.ext.smooth_adapted,fun i _ hp => (h.long_form i hp).1,fun i _ hp => (h.long_form i hp).2⟩

theorem long_positive : ScreenPositive 1 0 (interior K) angularWindow (adaptedMetric f) := by
  intro i p hp
  apply Graph.angular_positive_of_lorentzian (h.long_form i hp).1
  obtain ⟨z,hz,hx,rfl⟩ := long_point hp
  exact (h.physical i (q := (0,z)) ⟨h.middle,interior_subset hz,subset_closure hx⟩ le_rfl).1

theorem incoming_point (i : Bool) (hp : p ∈ GaugeExtension.box (Ioo (-c) c ∩ Iic 0)
    K (closure angularWindow)) :
    Lorentzian (adaptedMetric f i p) ∧
    EinsteinMaxwellAt (adaptedMetric f i) (exterior (adaptedPotential f i)) ν p := by
  have he := h.physical i (q := fromChart p) ⟨hp.1.1,hp.2⟩ hp.1.2
  rwa [to_from] at he

theorem short_point_physical (i : Bool) (hp : p ∈ LegStrip 0 1 (Ioo (-c) c ∩ Iic 0)
    angularWindow) :
    Lorentzian (adaptedMetric f i p) ∧
    EinsteinMaxwellAt (adaptedMetric f i) (exterior (adaptedPotential f i)) ν p :=
  h.incoming_point i ⟨hp.2.1,by rw [hp.1]; exact interior_subset h.zero,subset_closure hp.2.2⟩

theorem upper : GaugeExtension.UpperFields ν (Ioo (-c) c) angularWindow
    (adaptedMetric f) (adaptedPotential f) := by
  have he : LegStrip 0 1 (Ioo (-c) c ∩ Iic 0) angularWindow ⊆
      LegStrip 0 1 (Ioo (-c) c) angularWindow :=
    strip_mono _ _ inter_subset_left (Subset.refl _)
  refine ⟨isOpen_Ioo,h.middle,isOpen_ball,covers_window,h.ext.metric_smooth,
    Extension.symmetric,h.ext.smooth_adapted,h.ext.natural _ _ _,
    fun i _ hp => (h.short_form i (he hp)).1,fun i _ hp => (h.short_form i (he hp)).2,?_,?_⟩
  · intro i p hp
    exact Graph.angular_positive_of_lorentzian (axes10.flip.block10 (h.short_form i (he hp)).1)
      (h.short_point_physical i hp).1
  intro i p hp
  have hh := (h.short_point_physical i hp).2
  exact ⟨constraints (regular_of_mem (h.ext.smooth i) hh.nonsingular) hh,h.ext.normal i p⟩

end Collar

end NullPenrose.Characteristic.Goursat.Crossing.Upper
