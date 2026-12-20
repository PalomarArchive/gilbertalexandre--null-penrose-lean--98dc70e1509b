module

public import NullPenrose.Characteristic.QuasilinearStereoGaugeExtension

/-!
# Extending the assigned incoming gauge through the reversed long leg
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix
open Pulse.Development
open RadialChart (Mat Index Event)

variable {p : Spacetime} {i j k : Bool}

namespace GaugeExtension

theorem same_event (h : p ∈ Global.domain i j) :
    RadialChart.chart (pole j) (Φ i j p) = RadialChart.chart (pole i) p := by
  rw [Stereo.transition]
  exact RadialChart.chart_coords (pole_sq j)
    (RadialChart.stereo_unit (pole_sq i) (p 2) (p 3)) h

theorem d_event (h : p ∈ Global.domain i j) (w : Spacetime) :
    fderiv ℝ (RadialChart.chart (pole j)) (Φ i j p) (fderiv ℝ (Φ i j) p w) =
      fderiv ℝ (RadialChart.chart (pole i)) p w := by
  have he : RadialChart.chart (pole j) ∘ Φ i j =ᶠ[𝓝 p] RadialChart.chart (pole i) :=
    ((Global.domain_open i j).eventually_mem h).mono fun _ hq => same_event hq
  rw [← he.fderiv_eq (𝕜 := ℝ),fderiv_comp _
    ((RadialChart.chart_smooth _).differentiable (by simp) _)
    ((Global.smooth h).differentiableAt (by simp)),ContinuousLinearMap.comp_apply]

theorem pull_background (h : p ∈ Global.domain i j) :
    background p = pullMetric (Φ i j) background p := by
  ext a b
  rw [← pair_single (background p) a b,← pair_single (pullMetric (Φ i j) background p) a b]
  have ht (v w : Spacetime) :
      RadialChart.pair (background p) v w =
        RadialChart.pair (background (Φ i j p))
          (jacMat (Φ i j) p *ᵥ v) (jacMat (Φ i j) p *ᵥ w) := by
    rw [pair_chart i,pair_chart j,Global.jacobian h,Global.jacobian h,d_event h,d_event h]
  rw [ht]
  simp only [pullMetric,RadialChart.pair,← Matrix.mulVec_mulVec]
  conv_rhs => rw [dotProduct_mulVec,vecMul_transpose]

theorem bare_covariant (h : p ∈ Global.domain i j) :
    Rechart.Sources (Φ i j) bare bare p := by
  have hh : Rechart.Change (Φ i j) background background p :=
    ⟨(Global.smooth h).of_le (by simp),background_regular _,background_regular _,
      ((Global.domain_open i j).eventually_mem h).mono fun _ hp => pull_background hp⟩
  refine ⟨⟨background,background,hh,rfl,rfl⟩,?_,rfl⟩
  simp [bare,Rechart.pullOne]

variable {G : MetricFamily} {A : PotentialFamily}

theorem assigned_natural (h : p ∈ Global.domain i j)
    (hc : Rechart.Change (Φ i j) (G i) (G j) p)
    (ha : ContDiffAt ℝ ∞ (A i) p) (ha' : ContDiffAt ℝ ∞ (A j) (Φ i j p))
    (he : A i =ᶠ[𝓝 p] Rechart.pullOne (Φ i j) (A j)) :
    (assigned (G i) (A i) p).1 =
      Rechart.pullOne (Φ i j) (fun q => (assigned (G j) (A j) q).1) p ∧
      (assigned (G i) (A i) p).2 = (assigned (G j) (A j) (Φ i j p)).2 :=
  ⟨hc.wave (bare_covariant h),hc.lorenz (bare_covariant h)
    (fun k => (contDiffAt_pi.mp ha k).differentiableAt (by simp))
    (fun k => (contDiffAt_pi.mp ha' k).differentiableAt (by simp)) he⟩


def box (I O : Set ℝ) (D : Set Plane) : Set Spacetime :=
  {p | p 1 ∈ I ∧ p 0 ∈ O ∧ (fromChart p).2.2 ∈ D}

variable {O : Set ℝ} {D : Set Plane} {a : ℝ}

/-- Local coordinate fields on the incoming strip. Covariance is needed
only on its open part, against the bounded target of the second chart. -/
structure Incoming (G : MetricFamily) (A : PotentialFamily)
    (a : ℝ) (O : Set ℝ) (D : Set Plane) : Prop where
  negative : a < 0
  opened : IsOpen O
  window : IsOpen D
  covers : ∀ i, closure (cover.angle i).target ⊆ D
  metric : ∀ i, matrixSmooth (G i)
  symmetric : ∀ i p, (G i p).IsSymm
  potential : ∀ i, ContDiff ℝ ∞ (A i)
  unit : ∀ i, ∀ p ∈ box (Icc a 0) (closure O) (closure D), IsUnit (G i p)
  natural : ∀ i j, ∀ p ∈ box (Ioo a 0) O D, angleAt i p ∈ (angle j).source →
    G i p = pullMetric (Φ i j) (G j) p ∧ A i p = Rechart.pullOne (Φ i j) (A j) p

namespace Incoming

variable (h : Incoming G A a O D)
include h

theorem open_box : IsOpen (box (Ioo a 0) O D) :=
  (isOpen_Ioo.preimage (continuous_apply 1)).inter
    ((h.opened.preimage (continuous_apply 0)).inter
      (h.window.preimage fromChart.continuous.snd.snd))

theorem regular (i : Bool) (hp : p ∈ box (Icc a 0) O D) :
    Gauge.Regular (G i) p :=
  Gauge.regular_at (fun k l => (h.metric i k l).contDiffAt)
    (Eventually.of_forall fun q => h.symmetric i q)
    (h.unit i p ⟨hp.1,subset_closure hp.2.1,subset_closure hp.2.2⟩)

theorem image (hp : p ∈ box (Icc a 0) O D) (hx : angleAt i p ∈ core j) :
    Φ i j p ∈ box (Icc a 0) O D := by
  refine ⟨hp.1,hp.2.1,?_⟩
  rw [Φ,from_to]
  exact h.covers j (subset_closure ((angle j).map_source (core_inside j hx)))

theorem changes (hp : p ∈ box (Ioo a 0) O D) (hx : angleAt i p ∈ core j) :
    (assigned (G i) (A i) p).1 =
      Rechart.pullOne (Φ i j) (fun q => (assigned (G j) (A j) q).1) p ∧
      (assigned (G i) (A i) p).2 = (assigned (G j) (A j) (Φ i j p)).2 := by
  have hd : p ∈ Global.domain i j := (core_inside j hx).1
  have hs : p ∈ box (Icc a 0) O D := ⟨Ioo_subset_Icc_self hp.1,hp.2⟩
  have he := ((h.open_box.eventually_mem hp).and
    ((angleAt_continuous i).continuousAt.eventually
      ((angle j).open_source.eventually_mem (core_inside j hx)))).mono
      (fun y hy => h.natural i j y hy.1 hy.2)
  exact assigned_natural hd
    ⟨(Global.smooth hd).of_le (by simp),h.regular i hs,
      h.regular j (h.image hs hx),he.mono fun _ hy => hy.1⟩
    (h.potential i).contDiffAt (h.potential j).contDiffAt (he.mono fun _ hy => hy.2)


theorem assignment : ∃ S : Sources, ∀ i, ∀ p ∈ box (Icc a 0) O D,
    (S.h i p,S.ψ i p) = assigned (G i) (A i) p := by
  have hc : IsClosed (box (Icc a 0) (closure O) (closure D)) :=
    (isClosed_Icc.preimage (continuous_apply 1)).inter
      ((isClosed_closure.preimage (continuous_apply 0)).inter
        (isClosed_closure.preimage fromChart.continuous.snd.snd))
  choose f hf he using fun i => GaugeData.Leg.source_extension bare (h.metric i)
    (h.potential i) hc (h.unit i)
  have hf' (i : Bool) (p) (hp : p ∈ box (Icc a 0) O D) :
      f i p = assigned (G i) (A i) p := by
    rw [assigned_values]
    exact he i ⟨hp.1,subset_closure hp.2.1,subset_closure hp.2.2⟩
  let S := extend f hf
  have hs (i) (p) (hp : p ∈ box (Ioo a 0) O D) : (S.h i p,S.ψ i p) = f i p := by
    apply preserves
    intro k hk
    have h' : p ∈ box (Icc a 0) O D := ⟨Ioo_subset_Icc_self hp.1,hp.2⟩
    rw [hf' _ _ h',Rechart.pullOne,hf' k _ (h.image h' hk)]
    exact h.changes hp hk
  refine ⟨S,?_⟩
  intro i p hp
  rw [← hf' i p hp]
  let curve := fun t : ℝ => Function.update p 1 t
  have ht : Continuous curve := by
    apply continuous_pi
    intro k
    by_cases hk : k = 1
    · simp only [curve,hk,Function.update_self]
      exact continuous_id
    simp only [curve,Function.update_of_ne hk]
    exact continuous_const
  have hsub : Icc a 0 ⊆ {t | (S.h i (curve t),S.ψ i (curve t)) = f i (curve t)} := by
    rw [← closure_Ioo h.negative.ne]
    refine closure_minimal (fun t hh => ?_)
      (isClosed_eq (((S.smooth_h i).continuous.comp ht).prodMk
        ((S.smooth_ψ i).continuous.comp ht)) ((hf i).continuous.comp ht))
    have hy : (fromChart (curve t)).2.2 = (fromChart p).2.2 := by
      ext k
      fin_cases k <;> rfl
    exact hs i (curve t) ⟨by simpa only [curve,Function.update_self] using hh,
      hp.2.1,hy.symm ▸ hp.2.2⟩
  simpa only [mem_ofPred_eq,curve,Function.update_eq_self] using hsub hp.1


theorem traces (ho : (0:ℝ) ∈ O) : ∃ S : Sources,
    (∀ i, ∀ p ∈ LegStrip 1 0 O D, (S.h i p,S.ψ i p) = assigned (G i) (A i) p) ∧
    (∀ i, ∀ p ∈ LegStrip 0 1 (Icc a 0) D, (S.h i p,S.ψ i p) = assigned (G i) (A i) p) ∧
    ∀ i, ∀ p ∈ box (Icc a 0) O D, (S.h i p,S.ψ i p) = assigned (G i) (A i) p := by
  obtain ⟨S,hs⟩ := h.assignment
  refine ⟨S,?_,?_,hs⟩
  · intro i p hp
    have hv : p 1 ∈ Icc a 0 := by rw [hp.1]; exact right_mem_Icc.mpr h.negative.le
    exact hs i p ⟨hv,hp.2⟩
  intro i p hp
  exact hs i p ⟨hp.2.1,by rw [hp.1]; exact ho,hp.2.2⟩

end Incoming

end GaugeExtension

end NullPenrose.Characteristic.Goursat.Chart.Stereo
