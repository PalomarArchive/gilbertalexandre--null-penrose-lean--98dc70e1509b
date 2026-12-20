module

public import NullPenrose.Characteristic.QuasilinearUpperWindow

/-!
# Uniform stereographic compatibility of the geodesic leg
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

theorem uniform {E : Type} [TopologicalSpace E] {K : Set E} {P : ℝ → E → Prop}
    (hk : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 ((0:ℝ),x), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, P t x := by
  have hi : ({0} : Set ℝ) ×ˢ K ⊆ interior {z : ℝ × E | P z.1 z.2} := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨U,V,hU,_,h₀,h₁,hw⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hi
  exact (hU.eventually_mem (h₀ rfl)).mono fun _ ht x hx =>
    interior_subset (hw (show (_,x) ∈ U ×ˢ V from ⟨ht,h₁ hx⟩))

theorem shrink {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ioo (-d) d, P t := by
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨d,hd,fun t ht => hu (by simpa only [mem_ball,Real.dist_eq,sub_zero] using abs_lt.mpr ht)⟩

def regularDomain (f : Slice → Value) := {p | IsUnit (metric f p)}

theorem regularDomain_open {f : Slice → Value} (hf : ContDiff ℝ ∞ f) :
    IsOpen (regularDomain f) := by
  have hh : Continuous (metric f) := metricL.continuous.comp (hf.continuous.comp fromChart.continuous)
  exact Units.isOpen.preimage hh

theorem regular_of_mem {f : Slice → Value} (hf : ContDiff ℝ ∞ f) (hp : p ∈ regularDomain f) :
    Gauge.Regular (metric f) p :=
  Gauge.regular_at (fun i j => (metric_smooth hf i j).contDiffAt)
    (Eventually.of_forall fun _ => metric_symm _) hp

theorem regular_image (hc : Global.Coherent w)
    (hx : p ∈ Global.domain i j) (hp : p ∈ regularDomain (w i)) :
    Φ i j p ∈ regularDomain (w j) := by
  change IsUnit (metric (w i) p) at hp
  rw [(hc.pair hx).1,pullMetric,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,
    Matrix.det_mul,isUnit_iff_ne_zero] at hp
  change IsUnit (metric (w j) _)
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact right_ne_zero_of_mul (left_ne_zero_of_mul hp)

theorem rechart (hc : Global.Coherent w) (hw : ∀ k, ContDiff ℝ ∞ (w k))
    (hx : p ∈ Global.domain i j) (hp : p ∈ regularDomain (w i)) :
    Rechart.Change (Φ i j) (metric (w i)) (metric (w j)) p :=
  ⟨(Global.smooth hx).of_le (by simp),regular_of_mem (hw i) hp,
    regular_of_mem (hw j) (regular_image hc hx hp),(hc.germs hx).1⟩

def disk : Set Plane := ball 0 4
def wide : Set Plane := closedBall 0 5
def wider : Set Plane := closedBall 0 6

theorem disk_subset : disk ⊆ interior wide :=
  (ball_subset_ball (by norm_num : (4:ℝ) ≤ 5)).trans
    (interior_maximal ball_subset_closedBall isOpen_ball)

theorem wide_subset : wide ⊆ interior wider :=
  (closedBall_subset_ball (by norm_num : (5:ℝ) < 6)).trans
    (interior_maximal ball_subset_closedBall isOpen_ball)

theorem disk_wide : disk ⊆ wide := disk_subset.trans interior_subset

theorem disk_wider : disk ⊆ wider := disk_wide.trans (wide_subset.trans interior_subset)

/-- A compact part of the full angular overlap, expressed using the
closed spherical images to avoid the poles of either chart. -/
def shared (i j : Bool) : Set Plane :=
  wide ∩ point i ⁻¹' (point j '' wide)

theorem shared_compact (i j : Bool) : IsCompact (shared i j) :=
  (isCompact_closedBall _ _).inter_right
    (((isCompact_closedBall _ _).image (point_cont j)).isClosed.preimage (point_cont i))

theorem shared_overlap (h : x ∈ shared i j) : x ∈ Global.overlap i j := by
  obtain ⟨y,_,he⟩ := h.2
  change point i x ∈ away j
  rw [← he]
  exact point_away j y

theorem shared_of_disk (h : x ∈ Global.overlap i j) (hx : x ∈ disk)
    (hy : angleChange i j x ∈ disk) : x ∈ shared i j :=
  ⟨disk_wide hx,angleChange i j x,disk_wide hy,point_angular j h⟩

def transforms (i j : Bool) (A : Bool → LegJet Spacetime) (t : ℝ) (x : Plane) : Prop :=
  (A j).point (t,angleChange i j x) = Φ i j ((A i).point (t,x)) ∧
  (A j).normal (t,angleChange i j x) =
    fderiv ℝ (Φ i j) ((A i).point (t,x)) ((A i).normal (t,x))

structure Short (w : Bool → Slice → Value) (L R : Bool → LegJet Spacetime) (d : ℝ) :
    Prop where
  positive : 0 < d
  compatible : ∀ i x, x ∈ disk → Compatible (L i) (R i) x
  directed : ∀ i t x, t ∈ Ioo (-d) d → x ∈ disk → (R i).Directed (metric (w i)) (t,x)
  domain : ∀ i j t x, t ∈ Ioo (-d) d → x ∈ disk → x ∈ Global.overlap i j →
    angleChange i j x ∈ disk → (R i).point (t,x) ∈ Global.domain i j
  changes : ∀ i j t x, t ∈ Ioo (-d) d → x ∈ disk → x ∈ Global.overlap i j →
    angleChange i j x ∈ disk → transforms i j R t x

namespace Window

variable (h : Window ν W H I w L)
include h

theorem domain (i : Bool) (hx : x ∈ Global.overlap i j) (t : ℝ) :
    (L i).point (t,x) ∈ Global.domain i j := by
  change (fromChart _).2.2 ∈ Global.overlap i j
  rw [h.angle]
  exact hx

theorem start (i : Bool) (x : Plane) : (L i).start x ∈ regularDomain (w i) :=
  (h.directed i (0,x) h.zero).adapted.unit

theorem transversal (i : Bool) :
    ∃ R ε δ V, (L i).Transversal R (metric (w i)) (regularDomain (w i)) wide wider ε δ V :=
  LegJet.transverse_exists (Ω := univ) (regularDomain_open (h.smooth i))
    (fun _ _ k l => (metric_smooth (h.smooth i) k l).contDiffAt)
    (fun _ _ => metric_symm _) (fun _ hp => hp) isOpen_univ
    (fun x _ => h.directed i (0,x) h.zero) (fun x _ => h.start i x)
    (isCompact_closedBall _ _) (subset_univ _) (isCompact_closedBall _ _) wide_subset

variable {ε δ : Bool → ℝ} {V : Bool → Parameters → Spacetime}
  (hR : ∀ i, (L i).Transversal (R i) (metric (w i)) (regularDomain (w i))
    wide wider (ε i) (δ i) (V i))
include hR

theorem eventually_domain (i j : Bool) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ shared i j, (R i).point (t,x) ∈ Global.domain i j := by
  refine uniform (shared_compact i j) ?_
  intro x hx
  have h₀ : (0:ℝ) ∈ Ioo (-(δ i)) (δ i) :=
    ⟨neg_lt_zero.mpr (hR i).positive,(hR i).positive⟩
  have hm : (R i).point (0,x) ∈ Global.domain i j := by
    rw [(hR i).initial hx.1]
    exact h.domain i (shared_overlap hx) 0
  exact ((hR i).directed 0 h₀ x hx.1).smooth.point.continuousAt.eventually
    ((Global.domain_open i j).eventually_mem hm)

theorem common : ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ioo (-d) d, ∀ i,
    t ∈ Ioo (-(δ i)) (δ i) ∧ ∀ j, ∀ x ∈ shared i j, (R i).point (t,x) ∈ Global.domain i j := by
  apply shrink
  rw [Filter.eventually_all]
  intro i
  exact (isOpen_Ioo.eventually_mem ⟨neg_lt_zero.mpr (hR i).positive,(hR i).positive⟩).and
    (Filter.eventually_all.mpr (h.eventually_domain hR i))

set_option maxHeartbeats 450000 in
theorem short_of_transversal : ∃ d, Short w L R d := by
  obtain ⟨d,hd,ht⟩ := h.common hR
  have hs (i : Bool) : Ioo (-d) d ⊆ Ioo (-(ε i)) (ε i) := fun t htd =>
    Ioo_subset_Ioo (neg_le_neg (hR i).size.le) (hR i).size.le (ht t htd i).1
  have hh (i j : Bool) (x : Plane) (hx : x ∈ disk) (ha : x ∈ Global.overlap i j)
      (hy : angleChange i j x ∈ disk) (s : ℝ) (hds : s ∈ Ioo (-d) d) :
      (R i).point (s,x) ∈ Global.domain i j :=
    (ht s hds i).2 _ _ (shared_of_disk ha hx hy)
  refine ⟨d,hd,?_,fun i t x htd hx =>
    (hR i).directed t (ht t htd i).1 x (disk_wide hx),fun i j t x htd hx ha hy =>
    hh i j x hx ha hy t htd,?_⟩
  · intro i x hx
    have he : ∀ᶠ z in 𝓝 ((0:ℝ),x), (L i).Directed (metric (w i)) z :=
      (continuous_fst.continuousAt.eventually (h.opened.eventually_mem h.zero)).mono
        fun _ hz => h.directed _ _ hz
    exact ((hR i).paired (disk_subset hx) he).compatible
      (h.directed i (0,x) h.zero).adapted.spans (h.torsion i x)
  intro i j t x htd hx ha hy
  have h₀ : (0:ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd,hd⟩
  have hm := (hR i).family.stereo (hR j).family (hR i).opposite (hR j).opposite
    isPreconnected_Ioo h₀ (hs i) (hs j) ha (disk_wide hx) (disk_wide hy)
    (h.coherent.pair (h.domain i ha 0)).1
  have he : ∀ᶠ z in 𝓝 x, z ∈ disk ∧ z ∈ Global.overlap i j ∧ angleChange i j z ∈ disk :=
    (isOpen_ball.eventually_mem hx).and (((Global.overlap_open i j).eventually_mem ha).and
      ((angleChange_smooth ha).continuousAt.eventually (isOpen_ball.eventually_mem hy)))
  have hv := hm (he.mono fun z hz => by
    have hφ := h.changes i j 0 z h.zero hz.2.1
    refine ⟨disk_wider hz.1,disk_wider hz.2.2,hφ.1,hφ.2,h.domain i hz.2.1 0,
      regular_of_mem (h.smooth j) (h.start j _),?_⟩
    intro s hds _
    exact rechart h.coherent h.smooth (hh i j z hz.1 hz.2.1 hz.2.2 s hds)
      ((hR i).family.mem s (hs i hds) z (disk_wider hz.1))) t htd
      (ht t htd i).1 (ht t htd j).1
  exact ⟨hv.1,hv.2.2⟩

omit hR in
theorem short : ∃ R d, Short w L R d := by
  choose R ε δ V hR using h.transversal
  exact ⟨R,h.short_of_transversal hR⟩

end Window

end NullPenrose.Characteristic.Goursat.Crossing.Upper
