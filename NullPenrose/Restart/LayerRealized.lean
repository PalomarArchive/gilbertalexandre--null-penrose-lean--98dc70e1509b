module

public import NullPenrose.Restart.SharpWitness

/-!
# Compatibility of the smooth sheet witnesses with the four-dimensional metric
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Layer

namespace Parameters

open RadialChart

variable (L : Parameters) (Q ν : ℝ) {T : ℝ}

/-- The negative metric dual of the null stress covector. -/
def currentVector (g K : RadialChart.Mat) :=
  - (g⁻¹ *ᵥ (Kᵀ *ᵥ RadialChart.generator))

lemma current_calc (K : RadialChart.Mat) (p : RadialChart.Point) :
    currentVector (L.g Q ν p) K =
      ![K 0 1 - L.lapse Q ν (p 0) * K 0 0,K 0 0,
        -((L.profile Q ν).height p)⁻¹ * K 0 2,-((L.profile Q ν).height p)⁻¹ * K 0 3] := by
  rw [currentVector,g,(L.profile Q ν).dual]
  ext i
  simp only [Pi.neg_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_four,transpose_apply]
  fin_cases i <;> simp [dualTable,RadialChart.generator,profile]
  ring

theorem residual_current {p : RadialChart.Point} (hs : 0 ≤ p 0) :
    currentVector (L.g Q ν p) (L.matter Q ν p) =
      (2 * L.density (p 0)) • (L.profile Q ν).inward p := by
  rw [L.current_calc,matter,g,F,(L.profile Q ν).einstein_eq,(L.profile Q ν).maxwell_stress,
    L.tidal Q ν hs,L.mixed Q ν hs]
  ext i
  fin_cases i <;>
    simp [RadialChart.Profile.inward,RadialChart.transverse,profile,coulomb]
  ring

theorem total_current {p : RadialChart.Point} (hs : 0 ≤ p 0) :
    currentVector (L.g Q ν p) (RadialChart.einstein (L.g Q ν) ν p) =
      (2 * L.density (p 0)) • (L.profile Q ν).inward p +
        (L.coulomb Q (p 0))^2 • RadialChart.generator := by
  rw [L.current_calc,g,(L.profile Q ν).einstein_eq,L.tidal Q ν hs,L.mixed Q ν hs]
  ext i
  fin_cases i <;>
    simp [RadialChart.Profile.inward,RadialChart.transverse,RadialChart.generator,profile]
  ring

lemma current_future (p : RadialChart.Point) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Future (L.g Q ν p) (L.lapse Q ν (p 0))
      (r • (L.profile Q ν).inward p + t • RadialChart.generator) := by
  simp [Future,g,RadialChart.Profile.metric,metric_pair,RadialChart.observer,
    RadialChart.generator,RadialChart.Profile.inward,RadialChart.transverse,profile]
  constructor
  · nlinarith only [mul_nonneg hr ht]
  · linarith only [hr,ht]

theorem energy_condition {p : RadialChart.Point} (hs : 0 ≤ p 0) :
    Future (L.g Q ν p) (L.lapse Q ν (p 0))
      (currentVector (L.g Q ν p) (L.matter Q ν p)) ∧
    Future (L.g Q ν p) (L.lapse Q ν (p 0))
      (currentVector (L.g Q ν p) (RadialChart.einstein (L.g Q ν) ν p)) := by
  have hr := mul_nonneg zero_le_two (L.density_nonneg hs)
  rw [L.residual_current Q ν hs,L.total_current Q ν hs]
  exact ⟨by simpa using L.current_future Q ν p hr (t:=0) le_rfl,
    L.current_future Q ν p hr (sq_nonneg _)⟩


variable (ht : L.δ ≤ T)

/-- The metric supplied to the finite inequality is induced by the
four-dimensional metric, in the very same sky coordinates. -/
theorem induced_metric (s : ℝ) (x u v : V3) :
    (L.screen ht).q (s,x) u ⬝ᵥ v =
      (L.profile Q ν).globalMetric (s,0,x) (0,0,u) (0,0,v) := by
  simp [screen,roundTensor,size,RadialChart.Profile.globalMetric,profile,smul_dotProduct]

theorem area_density (s : ℝ) (η : Angle) :
    (L.screen ht).rawVolume (s,sky η) = L.areaRatio Q ν s (sky η) := by
  rw [L.screen_volume,L.area_ratio]
  rfl

theorem measured_flux (s : ℝ) (x : V3) :
    (L.field Q).p (s,x) =
      RadialChart.pair (L.F Q ν (point s x)) RadialChart.generator
        ((L.profile Q ν).inward (point s x)) := (L.normal_electric Q ν (point s x)).symm

theorem measured_pressure {s : ℝ} (hs : 0 ≤ s) (x : V3) :
    L.trace Q ν (s,x) = RadialChart.expansion (L.g Q ν) (L.profile Q ν).inward (point s x) := by
  rw [L.transverse_expansion Q ν (by rw [point_level]; exact hs)]
  simp [point_level,trace,size,L.positive_eq hs]

theorem measured_focus (η : Angle) {s : ℝ} (hs : 0 ≤ s) :
    2 * (L.screen ht).j η s =
      RadialChart.pair (L.matter Q ν (point s (sky η)))
        RadialChart.generator RadialChart.generator := by
  rw [L.screen_j ht η hs,L.matter_row Q ν (by rw [point_level]; exact hs)]
  simp [point_level,RadialChart.radialPart,RadialChart.generator]

theorem measured_gauss (θ φ : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    (L.screen ht).intrinsicGauss s θ φ =
      RadialChart.gauss (L.g Q ν) (point s (nVec θ φ)) := by
  rw [L.screen_gauss ht s θ φ hs,g,(L.profile Q ν).gauss_eq]
  rfl

end Parameters

end Layer

end RN


end

end NullPenrose.ShearedFit
