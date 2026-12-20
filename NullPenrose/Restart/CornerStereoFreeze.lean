module

public import NullPenrose.Restart.CornerStereoMatch

/-!
# Natural tangential derivatives from the leg alone

Constant transverse extension commutes with each stereographic transition.
Restricting its tensor transformation back to the leg proves naturality
of the angular traces and generator derivatives without prescribing
any extension away from the initial hypersurface.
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

/-- Extend a leg field constantly in the transverse coordinate. -/
def freeze {E : Type*} (u : Index) (f : Spacetime → E) (p : Spacetime) :=
  f (Function.update p u 0)

theorem freeze_base {E : Type*} (hu : p u = 0) (f : Spacetime → E) :
    freeze u f p = f p := by
  rw [freeze,← hu,Function.update_eq_self]

theorem frozen_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime → E} (hf : ContDiff ℝ ∞ f) (u : Index) :
    ContDiff ℝ ∞ (freeze u f) := by
  apply hf.comp
  apply contDiff_pi.mpr
  intro z
  by_cases he : z = u
  · simp [he]; exact contDiff_const
  · simp only [Function.update_of_ne he]
    fun_prop

theorem frozen_metric (hg : matrixSmooth g) (u : Index) :
    matrixSmooth (freeze u g) :=
  fun r s => frozen_smooth (hg r s) u

theorem freeze_update (hu : p u = 0) {r : Index} (hr : r ≠ u) (s : ℝ) :
    Function.update (Function.update p r s) u 0 = Function.update p r s := by
  have he : Function.update p r s u = 0 := by rw [Function.update_of_ne hr.symm,hu]
  rw [← he,Function.update_eq_self]

theorem freeze_metric_pd (hu : p u = 0) {r : Index} (hr : r ≠ u) (g : Spacetime → Mat) :
    pdM (freeze u g) p r = pdM g p r := by
  ext a b
  simp only [pdM,Matrix.of_apply,RadialChart.pd,freeze,freeze_update hu hr]

theorem freeze_potential_pd (hu : p u = 0) {r : Index} (hr : r ≠ u)
    (a : Spacetime → Spacetime) (s : Index) :
    pdA (freeze u a) p r s = pdA a p r s := by
  simp only [pdA,Matrix.of_apply,RadialChart.pd,freeze,freeze_update hu hr]

theorem freeze_gauge (B : GaugeData) (g : Spacetime → Mat)
    (hu : p u = 0) {r : Index} (hr : r ∈ screen u v) :
    angularGauge u v B p (freeze u g p) (pdM (freeze u g) p) r =
      angularGauge u v B p (g p) (pdM g p) r := by
  rw [angularGauge,angularGauge,freeze_base hu]
  apply trace_congr
  intro s hs t _
  simp only [GaugeData.Dg,freeze_metric_pd hu (mem_screen.mp hr).1,
    freeze_metric_pd hu (mem_screen.mp hs).1]

theorem freeze_divergence (B : GaugeData) (g : Spacetime → Mat) (a : Spacetime → Spacetime)
    (hu : p u = 0) (v : Index) :
    angularDivergence u v B p (freeze u g p) (freeze u a p) (pdA (freeze u a) p) =
      angularDivergence u v B p (g p) (a p) (pdA a p) := by
  rw [angularDivergence,angularDivergence,freeze_base hu,freeze_base hu]
  apply trace_congr
  intro s hs t _
  simp only [GaugeData.Da,freeze_potential_pd hu (mem_screen.mp hs).1]

def OnPlane (u : Index) (i j : Bool) (g g' : Spacetime → Mat)
    (a a' : Spacetime → Spacetime) (p : Spacetime) : Prop :=
  ∀ᶠ q in 𝓝 p, q u = 0 →
    g q = pullMetric (Φ i j) g' q ∧ a q = Rechart.pullOne (Φ i j) a' q

theorem OnPlane.frozen (he : OnPlane u i j g g' a a' p)
    (hx : Axes u v) (h : p ∈ domain i j) (hu : p u = 0) :
    freeze u g =ᶠ[𝓝 p] pullMetric (Φ i j) (freeze u g') ∧
    freeze u a =ᶠ[𝓝 p] Rechart.pullOne (Φ i j) (freeze u a') := by
  have hc : Continuous (fun q : Spacetime => Function.update q u 0) := by
    have hh := frozen_smooth (f := id) (contDiff_id (𝕜 := ℝ)) u
    exact hh.continuous
  have ht : Tendsto (fun q : Spacetime => Function.update q u 0) (𝓝 p) (𝓝 p) := by
    simpa only [← hu,Function.update_eq_self] using hc.continuousAt (x := p) |>.tendsto
  apply Filter.eventually_and.mp
  filter_upwards [ht.eventually he,(domain_open i j).eventually_mem h] with q hq hd
  obtain ⟨hm,ha⟩ := hq (Function.update_self ..)
  simp only [freeze,hm,ha,pullMetric,Rechart.pullOne,hx.update_Φ,hx.update_jac hd,and_self]

theorem OnPlane.generator_metric (he : OnPlane u i j g g' a a' p)
    (hx : Axes u v) (h : p ∈ domain i j) (hu : p u = 0)
    (hg : matrixSmooth g) (hg' : matrixSmooth g') :
    pdM g p v = Rechart.pull (jacMat (Φ i j) p) (pdM g' (Φ i j p) v) := by
  have h' := hx.flip.pdM_eq h (frozen_metric hg u) (frozen_metric hg' u) (he.frozen hx h hu).1
  rwa [freeze_metric_pd hu hx.ne.symm,
    freeze_metric_pd ((hx.param _ _ _).trans hu) hx.ne.symm] at h'

theorem OnPlane.generator_form (he : OnPlane u i j g g' a a' p)
    (hx : Axes u v) (h : p ∈ domain i j) (hu : p u = 0) :
    pdA a p v u = pdA a' (Φ i j p) v u := by
  have h' := hx.flip.pdA_eq h (he.frozen hx h hu).2
  rwa [freeze_potential_pd hu hx.ne.symm,
    freeze_potential_pd ((hx.param _ _ _).trans hu) hx.ne.symm] at h'

theorem Axes.jac_angular (hx : Axes u v) (i j : Bool) (p : Spacetime)
    {r s : Index} (hr : r ∈ screen u v) (hs : s ∉ screen u v) :
    jacMat (Φ i j) p s r = 0 := by
  by_cases hsu : s = u
  · rw [hsu,hx.jac_row,ite_eq_right (mem_screen.mp hr).1]
  have hsv : s = v := by_contradiction fun hv => hs (mem_screen.mpr ⟨hsu,hv⟩)
  rw [hsv,hx.flip.jac_row,ite_eq_right (mem_screen.mp hr).2]

theorem OnPlane.angular (he : OnPlane u i j g g' a a' p)
    (hx : Axes u v) (h : p ∈ domain i j) (hu : p u = 0)
    (hm : matrixSmooth g) (hm' : matrixSmooth g')
    (hg : NullBlock u v (g p)) (hg' : NullBlock u v (g' (Φ i j p)))
    {B B' : GaugeData} (hB : B.D p = RadialChart.christoffel background p)
    (hB' : B'.D (Φ i j p) = RadialChart.christoffel background (Φ i j p))
    {r : Index} (hr : r ∈ screen u v) :
    angularGauge u v B p (g p) (pdM g p) r =
      ∑ l, jacMat (Φ i j) p l r *
        angularGauge u v B' (Φ i j p) (g' (Φ i j p)) (pdM g' (Φ i j p)) l := by
  have hu' := (hx.param i j p).trans hu
  have hd := hx.angular_gauge h (g := freeze u g) (g' := freeze u g')
    (by rwa [freeze_base hu]) (by rwa [freeze_base hu'])
    (fun r s => (frozen_metric hm u r s).differentiable (by simp) _)
    (fun r s => (frozen_metric hm' u r s).differentiable (by simp) _)
    (he.frozen hx h hu).1 hB hB' r
  rw [freeze_gauge B g hu hr] at hd
  refine hd.trans (Finset.sum_congr rfl fun l _ => ?_)
  by_cases hl : l ∈ screen u v
  · rw [freeze_gauge B' g' hu' hl]
  · rw [hx.jac_angular _ _ _ hr hl,zero_mul,zero_mul]

theorem OnPlane.divergence (he : OnPlane u i j g g' a a' p)
    (hx : Axes u v) (h : p ∈ domain i j) (hu : p u = 0)
    (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a')
    (hg : NullBlock u v (g p)) (hg' : NullBlock u v (g' (Φ i j p)))
    {B B' : GaugeData} (hB : B.D p = RadialChart.christoffel background p)
    (hB' : B'.D (Φ i j p) = RadialChart.christoffel background (Φ i j p)) :
    angularDivergence u v B p (g p) (a p) (pdA a p) =
      angularDivergence u v B' (Φ i j p) (g' (Φ i j p)) (a' (Φ i j p)) (pdA a' (Φ i j p)) := by
  have hu' := (hx.param i j p).trans hu
  have hd := hx.angular_divergence h (G := freeze u g p) (G' := freeze u g' (Φ i j p))
    (a := freeze u a) (a' := freeze u a')
    (by rwa [freeze_base hu]) (by rwa [freeze_base hu'])
    (he.frozen hx h hu).1.self_of_nhds
    (fun r => (contDiff_pi.mp (frozen_smooth ha u) r).differentiable (by simp) _)
    (fun r => (contDiff_pi.mp (frozen_smooth ha' u) r).differentiable (by simp) _)
    (he.frozen hx h hu).2 hB hB'
  rwa [freeze_divergence B g a hu,freeze_divergence B' g' a' hu'] at hd

end NullPenrose.Characteristic.Goursat.Chart.Stereo
