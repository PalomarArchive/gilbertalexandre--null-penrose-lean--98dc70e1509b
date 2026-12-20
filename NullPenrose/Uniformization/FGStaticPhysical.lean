module

public import NullPenrose.Uniformization.FGStaticStrip

/-!
# The spherical strip solves cross-focusing and realizes equality

Start with the marginal value on the initial screen. Uniqueness of the
metric cross equation and the exact radial pressure computation yield the
Schwarzschild–AdS formula at every affine level. Terminal connection and
area are computed from the screen itself.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone



open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar

open NullPenrose.ShearedFit.Tensor
open Screen (Base)
open NullPenrose.ShearedFit (radial)

namespace Static.Strip

variable {a R : ℝ} (ha : 0 < a) (hR : a < R) (ν : ℝ)

/-- The initial marginal condition is transported by the metric cross-focusing
equation. The resulting pressure will be identified explicitly below. -/
def pressure : Base → ℝ := (metric ha hR).prescribed 0 0 0 ν

lemma pressure_cont : Continuous (pressure ha hR ν) :=
  (metric ha hR).prescribed_cont 0 0 0 contDiff_const continuous_const continuous_const ν

lemma pressure_initial (x : V3) : pressure ha hR ν (0,x) = 0 :=
  (metric ha hR).prescribed_initial 0 0 0 ν x

lemma pressure_nonneg : ∀ x ∈ S2, 0 ≤ pressure ha hR ν (0,x) := by
  intro x _
  exact (pressure_initial ha hR ν x).ge

lemma cross : (metric ha hR).Cross (metric ha hR).intrinsicGauss 0 0 (pressure ha hR ν) ν :=
  (metric ha hR).prescribed_cross 0 0 0 contDiff_const continuous_const ν

def physical : Physical :=
  (metric ha hR).induced 0 0 (pressure ha hR ν) contDiff_const continuous_const
    (pressure_cont ha hR ν) (dominant ha hR) (pressure_nonneg ha hR ν)

lemma physical_area : (physical ha hR ν).aC = a :=
  ((metric ha hR).induced_area _ _ _ _ _ _ _ _).trans (area ha hR)

lemma delay : (physical ha hR ν).u = fun _ => a := by
  funext x
  change R - (R-a) = a
  ring

lemma time : (physical ha hR ν).T = fun _ => R - a := rfl

lemma ray_radius (w : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (R-a)) :
    ((physical ha hR ν).X w).r s = s + a := by
  have he := (metric ha hR).radius_of_round ((metric ha hR).convergence (dominant ha hR)) w hs
  rw [area] at he
  exact he (block_metric a w s)

lemma saturated : (physical ha hR ν).Saturated := by
  intro x hx
  obtain ⟨θ,φ,rfl⟩ := exists_nVec_eq hx
  have hs : 0 ∈ Icc (0:ℝ) (R-a) := ⟨le_rfl,sub_nonneg.mpr hR.le⟩
  have hq := (physical ha hR ν).q_eq (θ,φ) hs
  rw [ray_radius ha hR ν _ hs, zero_add] at hq
  rw [delay]
  exact hq

lemma branch : Rest.Branch (physical ha hR ν) := by
  refine ⟨saturated ha hR ν,fun x => pressure_initial ha hR ν _,fun _ _ _ => rfl,?_⟩
  intro x s _
  rw [delay,tgrad_const]
  change tproj (pt x) 0 = _ • (0 : V3 → V3) (pt x)
  simp [tproj]

/-- Pressure is derived from the prescribed initial value and the metric
cross equation. It is valid on every level, including both ends. -/
theorem pressure_formula (w : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (R-a)) :
    pressure ha hR ν (s,nVec w.1 w.2) =
      -(1 - 2 * mν ν a / (s+a) + ν * (s+a)^2) / (s+a) := by
  have h := (branch ha hR ν).pressure w ν hs
  simp [Rest.intercept, Rest.angularCost, Rest.tilt, delay, tgrad_const] at h
  have he := (metric ha hR).intrinsic_pressure 0 0 (pressure ha hR ν) contDiff_const
    continuous_const (pressure_cont ha hR ν) (dominant ha hR) (pressure_nonneg ha hR ν)
    ν (cross ha hR ν) w hs
  rw [← he]
  change (physical ha hR ν).fitted.levelP ν s w.1 w.2 = _
  rw [h,mν]
  have hr := add_pos_of_nonneg_of_pos hs.1 ha
  field_simp
  ring

lemma graph_radius (x : Sph) : (physical ha hR ν).fitted.R (pt x) = R := by
  obtain ⟨θ,φ,hx⟩ := exists_nVec_eq (pt_dot_self x)
  rw [← hx]
  exact (metric ha hR).induced_size 0 0 (pressure ha hR ν) contDiff_const continuous_const
    (pressure_cont ha hR ν) (dominant ha hR) (pressure_nonneg ha hR ν) θ φ

lemma graph_connection (x : Sph) : (physical ha hR ν).fitted.Z (pt x) = 0 := by
  obtain ⟨w,hw⟩ := Rest.represents x
  rw [← hw]
  apply ((metric ha hR).graph_connection 0 0 (pressure ha hR ν) contDiff_const
    continuous_const (pressure_cont ha hR ν) (dominant ha hR) (pressure_nonneg ha hR ν) w).trans
  have ht (A : Endo) : Screen.trans A 0 = 0 := by ext i; simp [Screen.trans]
  simp [ht,ScreenMetric.rawZ,show (metric ha hR).T = fun _ => R-a from rfl,
    show (metric ha hR).R = fun _ => R from rfl,tgrad_const,tproj,dual]

theorem graph_pressure (θ φ : ℝ) : (physical ha hR ν).fitted.pg ν θ φ =
    -(1 - 2 * mν ν a / R + ν * R^2) / R := by
  obtain hs := (metric ha hR).graph_pressure 0 0 (pressure ha hR ν) contDiff_const
    continuous_const (pressure_cont ha hR ν) (dominant ha hR) (pressure_nonneg ha hR ν)
    _ ν ((metric ha hR).intrinsicGauss_eq _) (cross ha hR ν) θ φ
  apply hs.trans
  have hp := pressure_formula ha hR ν (θ,φ) (s := R-a) ⟨sub_nonneg.mpr hR.le,le_rfl⟩
  rw [sub_add_cancel] at hp
  have hl : lapS (fun _ => R-a) θ φ = 0 := by
    rw [lapS_div contDiff_const,tgrad_const]
    simp [divS]
  simp [ScreenMetric.rawPg,show (metric ha hR).T = fun _ => R-a from rfl,tgrad_const,hl]
  simpa using hp

lemma expansion (w : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Matrix.trace ((metric ha hR).B w s) = 2 / (s+a) := by
  have hr := add_pos_of_nonneg_of_pos hs ha
  rw [ScreenMetric.B,show (metric ha hR).q = metricField a from rfl,
    block_metric,block_velocity,metricShape,inverse_scalar _ (pow_ne_zero 2 hr.ne'),
    smul_mul_assoc,one_mul,smul_smul,smul_smul,Matrix.trace_smul, Matrix.trace_one]
  norm_num
  field_simp

theorem radial_fields : (metric ha hR).RadialFields 0 0 (pressure ha hR ν) ν := by
  intro w s hs
  dsimp only
  rw [area]
  exact ⟨block_metric a w s,expansion ha hR w hs.1,by simp [tproj],pressure_formula ha hR ν w hs,
    focus_zero ha hR w hs.1,current_zero ha hR w s,rfl⟩

theorem equality_data : (physical ha hR ν).SchwarzschildData ν :=
  ((metric ha hR).radial_iff _ _ _ contDiff_const continuous_const
    (pressure_cont ha hR ν) (dominant ha hR) (pressure_nonneg ha hR ν)
    (cross ha hR ν)).mpr (radial_fields ha hR ν)

end Static.Strip

end NullPenrose.Uniformization.FG
end
