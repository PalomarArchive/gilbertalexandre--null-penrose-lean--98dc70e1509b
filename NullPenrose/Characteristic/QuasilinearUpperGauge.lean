module

public import NullPenrose.Characteristic.QuasilinearUpperExtension
public import NullPenrose.Characteristic.QuasilinearCrossPotential
public import NullPenrose.Restart.CornerGlobalHorizon

/-!
# Axial gauge of a coherent extension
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

abbrev adaptedMetric (f : Bool → Slice → Value) : MetricFamily :=
  fun i => metric (f i)
abbrev adaptedPotential (f : Bool → Slice → Value) : PotentialFamily :=
  fun i => Axial.potential 1 (potential (f i))

theorem axes10 : Axes 1 0 := .inl ⟨rfl,rfl⟩

namespace Extension

variable (hf : Extension w f L R K)
include hf

theorem metric_smooth (i : Bool) : matrixSmooth (adaptedMetric f i) :=
  Einstein.metric_smooth (hf.smooth i)

omit hf in
theorem symmetric (i : Bool) (p : Spacetime) : (adaptedMetric f i p).IsSymm := metric_symm _

theorem smooth_a (i : Bool) : ContDiff ℝ ∞ (potential (f i)) :=
  potential_smooth (hf.smooth i)

theorem smooth_adapted (i : Bool) : ContDiff ℝ ∞ (adaptedPotential f i) :=
  Axial.smooth _ (hf.smooth_a i)

theorem normal (i : Bool) (p : Spacetime) : adaptedPotential f i p 1 = 0 :=
  Axial.normal _ (hf.smooth_a i) _

theorem field (i : Bool) : exterior (adaptedPotential f i) = exterior (potential (f i)) :=
  Axial.same_field _ (hf.smooth_a i)

theorem scalar (h : p ∈ Global.domain i j) :
    Axial.scalar 1 (potential (f i)) p = Axial.scalar 1 (potential (f j)) (Φ i j p) := by
  rw [Axial.scalar,Axial.scalar,axes10.param]
  apply intervalIntegral.integral_congr
  intro s _
  have hu : Function.update p 1 s ∈ Global.domain i j := by
    rw [axes10.update]
    exact Global.retimed h _ _
  rw [Axial.integrand,Axial.integrand,(hf.coherent.pair hu).2,Rechart.pullOne_apply]
  simp [Global.column axes10 hu,axes10.update_Φ]

theorem axial (h : p ∈ Global.domain i j) :
    adaptedPotential f i p = Rechart.pullOne (Φ i j) (adaptedPotential f j) p := by
  have hs : Axial.scalar 1 (potential (f i)) =ᶠ[𝓝 p] Axial.scalar 1 (potential (f j)) ∘ Φ i j :=
    ((Global.domain_open i j).eventually_mem h).mono fun _ hz => hf.scalar hz
  have hd (k : Index) : RadialChart.pd k (Axial.scalar 1 (potential (f i))) p =
      ∑ l, jacMat (Φ i j) p l k * RadialChart.pd l (Axial.scalar 1 (potential (f j))) (Φ i j p) := by
    have hc := NullPenrose.Curvature.pd_comp
      ((Axial.scalar_smooth 1 (hf.smooth_a j)).differentiable (by simp) _)
      ((Global.smooth h).differentiableAt (by simp)) k
    rw [pd_formula (Axial.scalar_smooth 1 (hf.smooth_a i)),hs.fderiv_eq]
    simpa only [Function.comp_def,NullPenrose.Curvature.pd,smul_eq_mul,
      pd_formula (Axial.scalar_smooth 1 (hf.smooth_a j))] using hc
  ext k
  rw [adaptedPotential,Axial.potential,(hf.coherent.pair h).2,Rechart.pullOne_apply,
    hd,Rechart.pullOne_apply]
  simp only [adaptedPotential,Axial.potential,mul_sub,Finset.sum_sub_distrib]

theorem natural (u v : Index) (O : Set ℝ) :
    Natural u v O (adaptedMetric f) (adaptedPotential f) := by
  intro i j p h _ _
  have hh : p ∈ Global.domain i j := h.2.1
  exact ⟨(hf.coherent.germs hh).1,
    ((Global.domain_open i j).eventually_mem hh).mono fun _ hz => hf.axial hz⟩

theorem incoming {a : ℝ} (ha : a < 0)
    (hu : ∀ i, ∀ p ∈ GaugeExtension.box (Icc a 0) (closure (interior K))
      (closure angularWindow), IsUnit (adaptedMetric f i p)) :
    GaugeExtension.Incoming (adaptedMetric f) (adaptedPotential f) a (interior K)
      angularWindow :=
  ⟨ha,isOpen_interior,isOpen_ball,covers_window,hf.metric_smooth,symmetric,
    hf.smooth_adapted,hu,fun _ _ _ _ ha => ⟨(hf.coherent.pair ha.1).1,hf.axial ha.1⟩⟩

end Extension

end NullPenrose.Characteristic.Goursat.Crossing.Upper
