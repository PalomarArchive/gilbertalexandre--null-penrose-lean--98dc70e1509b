module

public import NullPenrose.Restart.LongLegLaws
public import NullPenrose.Restart.CornerStereoTargets

/-!
# Covariance of the two radial targets
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData.Leg

open NullPenrose.Characteristic.Goursat.Chart
open Stereo

namespace LongLeg

open NullPenrose.Curvature (jacMat pullMetric)

variable {i j : Bool} {p : Coord}

lemma radial_axes : Axes 1 0 := Or.inl ⟨rfl,rfl⟩

lemma base_pull (i j : Bool) (p : Coord) :
    Rechart.pull (jacMat (Φ i j) p) (metricTable 0 0) = metricTable 0 0 := by
  ext a b
  simp only [Rechart.pull_apply,Fin.sum_univ_four,radial_axes.jac_row,
    radial_axes.flip.jac_row]
  fin_cases a <;> fin_cases b <;> simp [metricTable]

lemma metric_split (s : ℝ) (p : Coord) :
    metricTable 0 (s * σ (p 2) (p 3)^2) =
      s • Stereo.background p + (1 - s) • metricTable 0 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Stereo.background,metricTable] <;> ring

lemma metric_pull (h : p ∈ Stereo.domain i j) (s : ℝ) :
    metricTable 0 (s * σ (p 2) (p 3)^2) = Rechart.pull (jacMat (Φ i j) p)
      (metricTable 0 (s * σ (Φ i j p 2) (Φ i j p 3)^2)) := by
  rw [metric_split, metric_split,show Stereo.background p =
    Rechart.pull (jacMat (Φ i j) p) (Stereo.background (Φ i j p)) from background_eq h]
  have he := base_pull i j p
  unfold Rechart.pull at he ⊢
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,he]

namespace Angular

theorem derivatives (F : Angular) (h : p ∈ Stereo.domain i j) (k : Index) :
    pd k (F i) p = ∑ a, jacMat (Φ i j) p a k * pd a (F j) (Φ i j p) := by
  have he : F i =ᶠ[𝓝 p] fun z => F j (Φ i j z) :=
    ((Stereo.domain_open i j).eventually_mem h).mono fun _ hz => (F.overlap hz).symm
  have h₁ := (F.smooth i).differentiable (by simp) p
  have h₂ := (F.smooth j).differentiable (by simp) (Φ i j p)
  rw [Gauge.pd_identify h₁,NullPenrose.Curvature.pd_congr he,
    NullPenrose.Curvature.pd_comp h₂ ((Stereo.smooth h).differentiableAt (by simp))]
  simp only [Gauge.pd_identify h₂,smul_eq_mul]

theorem null_derivative (F : Angular) (i : Bool) (p : Coord) (k : Index)
    (hk : k = 0 ∨ k = 1) : pd k (F i) p = 0 :=
  Companion.Static.zero (F.fixed i) _ hk _

end Angular

namespace Data

variable (D : Data)

theorem metric_change (h : p ∈ Stereo.domain i j) :
    D.metric i p = pullMetric (Φ i j) (D.metric j) p := by
  change D.metric i p = Rechart.pull (jacMat (Φ i j) p) (D.metric j (Φ i j p))
  simp only [metric,height,transverse,radial_axes.flip.param,radial_axes.param,
    D.G.overlap h,D.M.overlap h]
  exact metric_pull h _

theorem normal_eq (i : Bool) (p : Coord) (k : Index) :
    D.normal i p k = (if k = 0 then -D.P i p else 0) + D.η i p k := by
  fin_cases k <;> simp [normal,η,D.G.null_derivative i p 0 (.inl rfl),
    D.G.null_derivative i p 1 (.inr rfl)]

theorem P_change (h : p ∈ Stereo.domain i j) :
    D.P j (Φ i j p) = D.P i p := by rw [P,P,D.G.overlap h,radial_axes.flip.param]

theorem trace_change (h : p ∈ Stereo.domain i j) :
    D.trace j (Φ i j p) = D.trace i p := by
  rw [trace,trace,A,A,D.G.overlap h,D.M.overlap h,radial_axes.flip.param]

theorem eta_change (h : p ∈ Stereo.domain i j) (k : Index) :
    D.η i p k = ∑ a, jacMat (Φ i j) p a k * D.η j (Φ i j p) a := by
  simp only [η,D.G.derivatives h,radial_axes.flip.param,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem normal_change (h : p ∈ Stereo.domain i j) (k : Index) :
    D.normal i p k = ∑ a, jacMat (Φ i j) p a k * D.normal j (Φ i j p) a := by
  simp only [D.normal_eq,D.eta_change h,mul_add,Finset.sum_add_distrib,D.P_change h]
  congr 1
  simp [mul_ite,radial_axes.flip.jac_row]
  split <;> simp

theorem potential_change (h : p ∈ Stereo.domain i j) :
    D.potential i p = Rechart.pullOne (Φ i j) (D.potential j) p := by
  funext k
  rw [potential,Rechart.pullOne_apply]
  simp only [potential,Pi.smul_apply,smul_eq_mul,D.normal_change h,
    radial_axes.param,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem natural : Natural 1 0 D.interval D.metric D.potential := by
  intro i j p h _ _
  have he := (Stereo.domain_open i j).eventually_mem h
  exact ⟨he.mono fun _ hz => D.metric_change hz, he.mono fun _ hz => D.potential_change hz⟩

theorem patch {W : Set Plane} (hw : IsOpen W)
    (hc : ∀ i, closure (cover.angle i).target ⊆ W) :
    LegPatch 1 0 D.interval W D.metric D.potential := by
  exact ⟨radial_axes,isOpen_Ioi,hw,hc,D.metric_smooth,D.symmetric,D.potential_smooth,
    fun i _ hp => D.block i hp.1,fun i p _ => D.mixed i p 0⟩

theorem traces : Traces 1 0 D.interval D.metric D.potential :=
  (D.patch isOpen_univ (fun _ => subset_univ _)).traces D.natural

theorem equations (W : Set Plane) :
    DataEquations 1 0 D.ν D.interval W D.metric D.potential :=
  fun i _ hp => ⟨D.constraints i hp.1 hp.2.1, by rw [D.potential_zero i hp.1]; rfl⟩

end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
