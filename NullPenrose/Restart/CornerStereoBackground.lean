module

public import NullPenrose.Restart.CornerStereoChange
public import NullPenrose.Restart.GaugeTransition

/-!
# Background metric for the characteristic gauge

The two coordinate metrics are pullbacks of the same flat null plane
times the round angular sphere. Their transition law holds as a germ.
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


/-- Flat null coordinates times the unit round angular metric. -/
def background (q : Spacetime) : Mat :=
  RadialChart.metricTable 0 (RadialChart.σ (q 2) (q 3)^2)

def ambient (v w : Event) : ℝ :=
  -(v.1*w.2.1 + v.2.1*w.1) + v.2.2 ⬝ᵥ w.2.2

theorem pair_chart (i : Bool) (p v w : Spacetime) :
    RadialChart.pair (background p) v w =
      ambient (fderiv ℝ (RadialChart.chart (pole i)) p v)
        (fderiv ℝ (RadialChart.chart (pole i)) p w) := by
  rw [background,RadialChart.metric_pair,ambient,RadialChart.pushforward,
    RadialChart.pushforward,RadialChart.push_dot (pole_sq i)]
  simp [RadialChart.push]

theorem pair_change (h : p ∈ domain i j) (v w : Spacetime) :
    RadialChart.pair (background p) v w =
      RadialChart.pair (background (Φ i j p))
        (jacMat (Φ i j) p *ᵥ v) (jacMat (Φ i j) p *ᵥ w) := by
  rw [pair_chart i,pair_chart j,jacobian h,jacobian h,d_event h,d_event h]

theorem pair_single (g : Mat) (a b : Index) :
    RadialChart.pair g (Pi.single a 1) (Pi.single b 1) = g a b := by
  rw [RadialChart.pair,mulVec_single_one,single_dotProduct,one_mul]
  rfl

theorem background_eq (h : p ∈ domain i j) :
    background p = pullMetric (Φ i j) background p := by
  ext a b
  rw [← pair_single (background p) a b, pair_change h,
    ← pair_single (pullMetric (Φ i j) background p) a b]
  simp only [pullMetric, RadialChart.pair, ← mulVec_mulVec]
  conv_rhs => rw [dotProduct_mulVec,vecMul_transpose]

theorem background_germ (h : p ∈ domain i j) :
    background =ᶠ[𝓝 p] pullMetric (Φ i j) background :=
  ((domain_open i j).eventually_mem h).mono fun _ hq => background_eq hq

theorem background_det (q : Spacetime) :
    (background q).det = -(RadialChart.σ (q 2) (q 3))^4 := by
  rw [background, RadialChart.metricTable_det]
  ring

theorem background_unit (q : Spacetime) : IsUnit (background q) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, background_det]
  exact neg_ne_zero.mpr (pow_ne_zero _ (RadialChart.scale_pos _ _).ne')

theorem background_symmetric (q : Spacetime) : (background q)ᵀ = background q := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

theorem scale_smooth : ContDiff ℝ ∞ (fun q : Spacetime => RadialChart.σ (q 2) (q 3)) := by
  unfold RadialChart.σ
  exact contDiff_const.div (by fun_prop) (fun _ => by positivity)

theorem background_smooth (a b : Index) :
    ContDiff ℝ ∞ (fun q => background q a b) := by
  fin_cases a <;> fin_cases b <;> simp [background,RadialChart.metricTable] <;>
    first | exact contDiff_const | exact scale_smooth.pow 2

theorem background_regular (q : Spacetime) : Gauge.Regular background q :=
  Gauge.regular_at (fun a b => (background_smooth a b).contDiffAt)
    (Eventually.of_forall background_symmetric) (background_unit _)

theorem change (h : p ∈ domain i j) :
    Rechart.Change (Φ i j) background background p :=
  ⟨(smooth h).of_le (by simp),background_regular _,background_regular _,background_germ h⟩

theorem connection_smooth (k : Index) :
    matrixSmooth (fun p => RadialChart.christoffel background p k) := by
  intro a b
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  have hg : Gauge.SmoothAt background q := fun a b => (background_smooth a b).contDiffAt
  exact (Gauge.gamma_smooth hg (Gauge.inv_smooth hg (background_unit _)) k a b).congr_of_eventuallyEq
    (Gauge.gamma_local (background_regular q) k a b)

theorem background_inverse (q : Spacetime) :
    (background q)⁻¹ = RadialChart.dualTable 0 (RadialChart.σ (q 2) (q 3)^2) :=
  RadialChart.metricTable_inv (pow_ne_zero _ (RadialChart.scale_pos _ _).ne')

end NullPenrose.Characteristic.Goursat.Chart.Stereo
