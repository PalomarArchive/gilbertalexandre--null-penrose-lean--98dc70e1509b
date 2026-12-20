module

public import NullPenrose.Characteristic.QuasilinearUpperGauge

/-!
# A uniform signed collar in the adapted coordinates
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

structure Ready (W H : ℝ) (w f : Bool → Slice → Value)
    (L R : Bool → LegJet Spacetime) (i : Bool) (q : Slice) : Prop where
  agrees : f i =ᶠ[𝓝 q] raw w L R i
  smooth : ContDiffAt ℝ ∞ (coords L R i) q
  unit : IsUnit (metric (f i) (toChart q))
  height : coords L R i q 0 ∈ Ioo 0 H
  depth : coords L R i q 1 < W
  negative : fderiv ℝ (coords L R i) q (axis 1) 1 < 0

namespace Ready

theorem metric_germ (he : f i =ᶠ[𝓝 q] raw w L R i) :
    metric (f i) =ᶠ[𝓝 (toChart q)] pullMetric (chart L R i) (metric (w i)) := by
  rw [← metric_raw]
  have ht := fromChart.continuous.tendsto (toChart q)
  rw [from_to] at ht
  exact (ht.eventually he).mono fun _ hz => congrArg metricL hz

variable (h : Ready W H w f L R i q)
include h

theorem metric : Einstein.metric (f i) =ᶠ[𝓝 (toChart q)] pullMetric (chart L R i)
    (Einstein.metric (w i)) := metric_germ h.agrees

theorem potential : Einstein.potential (f i) =ᶠ[𝓝 (toChart q)]
    Rechart.pullOne (chart L R i) (Einstein.potential (w i)) := by
  rw [← potential_raw]
  have ht := fromChart.continuous.tendsto (toChart q)
  rw [from_to] at ht
  exact (ht.eventually h.agrees).mono fun _ hz => congrArg potentialL hz

theorem chart_smooth : ContDiffAt ℝ ∞ (chart L R i) (toChart q) := by
  apply ContDiffAt.comp _ _ fromChart.contDiff.contDiffAt
  rw [from_to]
  exact h.smooth

theorem chart_unit : IsUnit (jacMat (chart L R i) (toChart q)) := by
  have hm := h.unit
  rw [h.metric.eq_of_nhds,pullMetric,Matrix.isUnit_iff_isUnit_det,
    Matrix.det_mul,isUnit_iff_ne_zero] at hm
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact right_ne_zero_of_mul hm

theorem old_unit : IsUnit (Einstein.metric (w i) (chart L R i (toChart q))) := by
  have hm := h.unit
  rw [h.metric.eq_of_nhds,pullMetric,Matrix.isUnit_iff_isUnit_det,
    Matrix.det_mul,Matrix.det_mul,isUnit_iff_ne_zero] at hm
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact right_ne_zero_of_mul (left_ne_zero_of_mul hm)

variable (hw : Window ν W H I w L) (hf : Extension w f L R K)
include hw hf

theorem change : Rechart.Change (chart L R i) (Einstein.metric (f i)) (Einstein.metric (w i))
    (toChart q) :=
  ⟨h.chart_smooth.of_le (by simp),regular_of_mem (hf.smooth i) h.unit,
    regular_of_mem (hw.smooth i) h.old_unit,h.metric⟩

theorem maxwell : exterior (adaptedPotential f i) =ᶠ[𝓝 (toChart q)]
    pullMetric (chart L R i) (exterior (Einstein.potential (w i))) := by
  rw [hf.field]
  exact (h.change hw hf).form_germ (hf.smooth_a i).contDiffAt
    (potential_smooth (hw.smooth i)).contDiffAt h.potential

theorem equations (hh : 0 ≤ coords L R i q 1) :
    Lorentzian (adaptedMetric f i (toChart q)) ∧
    EinsteinMaxwellAt (adaptedMetric f i) (exterior (adaptedPotential f i)) ν (toChart q) := by
  have hp := hw.physical i (fromChart (coords L R i q)) ⟨hh,h.depth.le⟩
    (Ioo_subset_Icc_self h.height)
  have hc := h.change hw hf
  rw [hf.field]
  have ⟨hL,hE⟩ := hp
  rw [to_from,← eval_chart] at hL hE
  exact ⟨hc.lorentzian hL,hc.physical (hf.smooth_a i).contDiffAt
    (potential_smooth (hw.smooth i)).contDiffAt h.potential hE⟩

end Ready

namespace Extension

variable (hf : Extension w f L R K) (h : Short w L R d) (hw : Window ν W H I w L)
  (hK : K ⊆ I)
include hf h hw hK

theorem ready_near (i : Bool) (hv : z.1 ∈ K) (hx : z.2 ∈ closure angularWindow) :
    ∀ᶠ q in 𝓝 ((0:ℝ),z), Ready W H w f L R i q := by
  have hp : ((0:ℝ),z) ∈ surface K := ⟨rfl,hv,hx⟩
  have hr := h.long hw (z := z) i (hK hv) (window_disk hx)
  have hs : ContDiffAt ℝ ∞ (coords L R i) (0,z) := hr.smooth
  have he : coords L R i (0,z) = (L i).point z := hr.trace.eq_of_nhds
  have hu : toChart (0,z) ∈ regularDomain (f i) := by
    change IsUnit (metric (f i) (toChart (0,z)))
    rw [(Ready.metric_germ (hf.agrees i _ hp)).eq_of_nhds,pullMetric,eval_chart,he]
    exact (hr.block (hw.directed _ _ (hK hv)).adapted).unit
  have h₀ : coords L R i (0,z) 0 ∈ Ioo 0 H := by rw [he]; exact hw.height _ _ (hK hv)
  have h₁ : coords L R i (0,z) 1 < W := by rw [he,hw.base]; exact hw.positive
  have h₂ : fderiv ℝ (coords L R i) (0,z) (axis 1) 1 < 0 := by
    change fderiv ℝ (coords L R i) (Face.u.includeLeg z) (axis Face.u.n) 1 < 0
    rw [hr.normal]
    exact hw.negative _ _ (hK hv)
  have hd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (coords L R i) q (axis 1)) (0,z) :=
    (hs.fderiv_right (by simp)).clm_apply contDiffAt_const
  filter_upwards [(hf.agrees i _ hp).eventuallyEq_nhds,
    (h.patch_open hw i).eventually_mem (h.surface_patch hK _ hp),
    toChart.continuous.continuousAt.eventually ((regularDomain_open (hf.smooth i)).eventually_mem hu),
    (contDiffAt_pi.mp hs 0).continuousAt.eventually (isOpen_Ioo.eventually_mem h₀),
    (contDiffAt_pi.mp hs 1).continuousAt.eventually (gt_mem_nhds h₁),
    (contDiffAt_pi.mp hd 1).continuousAt.eventually (gt_mem_nhds h₂)]
    with r he' hr' hu' h₀' h₁' h₂'
  exact ⟨he',h.coords_smooth hw hr',hu',h₀',h₁',h₂'⟩

theorem collar (hk : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ c ≤ d ∧ ∀ i, ∀ q ∈ Ioo (-c) c ×ˢ K ×ˢ closure angularWindow,
      Ready W H w f L R i q := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, ∀ z ∈ K ×ˢ closure angularWindow,
      Ready W H w f L R i (t,z) :=
    Filter.eventually_all.mpr fun i => uniform (hk.prod compact_window)
      (fun _ hz => hf.ready_near h hw hK i hz.1 hz.2)
  obtain ⟨b,hb,hb'⟩ := shrink he
  exact ⟨min b d,lt_min hb h.positive,min_le_right _ _,
    fun i q hq => hb' q.1 (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
      (min_le_left _ _) hq.1) i q.2 hq.2⟩

end Extension


/-- A signed collar on which the extension equals the pullback and
the old transverse parameter is strictly decreasing. -/
structure Collar (ν W H d c : ℝ) (I K : Set ℝ) (w f : Bool → Slice → Value)
    (L R : Bool → LegJet Spacetime) : Prop where
  old : Window ν W H I w L
  short : Short w L R d
  ext : Extension w f L R K
  compact : IsCompact K
  subset : K ⊆ I
  zero : 0 ∈ interior K
  positive : 0 < c
  size : c ≤ d
  ready : ∀ i, ∀ q ∈ Ioo (-c) c ×ˢ K ×ˢ closure angularWindow, Ready W H w f L R i q

variable {c : ℝ}

theorem Window.collar (hw : Window ν W H I w L) (hk : IsCompact K)
    (hK : K ⊆ I) (hz : 0 ∈ interior K) :
    ∃ R d f c, Collar ν W H d c I K w f L R := by
  obtain ⟨R,d,h⟩ := hw.short
  obtain ⟨f,hf⟩ := h.extension hw hK hk
  obtain ⟨c,hc,hcd,hr⟩ := hf.collar h hw hK hk
  exact ⟨R,d,f,c,hw,h,hf,hk,hK,hz,hc,hcd,hr⟩

namespace Collar

variable (h : Collar ν W H d c I K w f L R)
include h

theorem middle : (0:ℝ) ∈ Ioo (-c) c := ⟨neg_lt_zero.mpr h.positive,h.positive⟩

theorem descending (i : Bool) (hz : z ∈ K ×ˢ closure angularWindow) :
    StrictAntiOn (fun u => coords L R i (u,z) 1) (Ioo (-c) c) := by
  have hd (t : ℝ) (ht : t ∈ Ioo (-c) c) : HasDerivAt (fun u => coords L R i (u,z) 1)
      (fderiv ℝ (coords L R i) (t,z) (axis 1) 1) t := by
    have hr := h.ready i (t,z) ⟨ht,hz⟩
    have hl : HasDerivAt (fun u => (u,z)) (axis 1) t :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact hasDerivAt_pi.mp ((hr.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t hl) 1
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact (h.ready i (t,z) ⟨interior_subset ht,hz⟩).negative

theorem known (i : Bool) (hq : q ∈ Ioo (-c) c ×ˢ K ×ˢ closure angularWindow) (hu : q.1 ≤ 0) :
    0 ≤ coords L R i q 1 := by
  have hh := (h.descending i hq.2).antitoneOn hq.1 h.middle hu
  have he : coords L R i (0,q.2) = (L i).point q.2 :=
    (h.short.long h.old (z := q.2) i (h.subset hq.2.1) (window_disk hq.2.2)).trace.eq_of_nhds
  rw [he,h.old.base] at hh
  exact hh

theorem physical (i : Bool) (hq : q ∈ Ioo (-c) c ×ˢ K ×ˢ closure angularWindow) (hu : q.1 ≤ 0) :
    Lorentzian (adaptedMetric f i (toChart q)) ∧
      EinsteinMaxwellAt (adaptedMetric f i) (exterior (adaptedPotential f i)) ν (toChart q) :=
  (h.ready i q hq).equations h.old h.ext (h.known i hq hu)

end Collar

end NullPenrose.Characteristic.Goursat.Crossing.Upper
