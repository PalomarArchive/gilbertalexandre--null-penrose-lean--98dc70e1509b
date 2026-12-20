module

public import NullPenrose.Uniformization.GlobalCoordinate

/-!
# The leading term of the developing map at infinity

An exterior bound on the differential controls growth along radial
segments, uniformly in the direction. The discarded end of each
segment lies on a single compact circle.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Bornology

lemma radial_segment {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    ∃ w : ℂ, ‖w‖ = R ∧ ‖z - w‖ ≤ ‖z‖ ∧ ∀ y ∈ segment ℝ w z, R ≤ ‖y‖ := by
  have hp := hR.trans_le hz
  let t := R / ‖z‖
  have ht : 0 ≤ t := div_nonneg hR.le hp.le
  have ht' : t ≤ 1 := (div_le_one hp).mpr hz
  refine ⟨t • z,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg ht]
    exact div_mul_cancel₀ _ hp.ne'
  · rw [show z - t • z = (1-t) • z by rw [sub_smul,one_smul],
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht')]
    exact mul_le_of_le_one_left hp.le (by linarith)
  intro y hy
  rw [segment_eq_image] at hy
  obtain ⟨r,⟨hr,hr'⟩,rfl⟩ := hy
  have h : t ≤ (1-r)*t + r := by nlinarith
  dsimp only
  rw [smul_smul,← add_smul,norm_smul,Real.norm_of_nonneg (ht.trans h)]
  exact (div_le_iff₀ hp).mp h


theorem sublinear {g : ℂ → ℂ} (hg : Differentiable ℝ g)
    (h : ∀ ε > (0:ℝ), ∀ᶠ z in cobounded ℂ, ‖fderiv ℝ g z‖ ≤ ε) :
    Tendsto (fun z => g z / z) (cobounded ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε/2 := half_pos hε
  obtain ⟨r,_,hr⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp (h _ hp)
  let R := max r 1
  have hR : 0 < R := (by norm_num : (0:ℝ) < 1).trans_le (le_max_right _ _)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  filter_upwards [eventually_cobounded_le_norm R,
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (C/(ε/2)))] with z hz hz'
  obtain ⟨w,hw,hb,ha⟩ := radial_segment hR hz
  have he := (convex_segment w z).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hg y) (fun y hy => hr (show r ≤ ‖y‖ from (le_max_left _ _).trans (ha y hy)))
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  rw [dist_zero_right,norm_div,div_lt_iff₀ (hR.trans_le hz)]
  have hc := hC w (by rw [Metric.mem_closedBall,dist_zero_right,hw])
  have h₀ := (div_lt_iff₀ hp).mp hz'
  exact (norm_le_norm_sub_add (g z) (g w)).trans_lt
    ((add_le_add (he.trans (mul_le_mul_of_nonneg_left hb hp.le)) hc).trans_lt (by linarith))

namespace Coordinate

variable {m k : ℕ} {D : Plane m} (P : Coordinate D k)

theorem asymptotic : Tendsto (fun z => P.f z / z) (cobounded ℂ) (𝓝 P.a) := by
  let L := ContinuousLinearMap.mul ℝ ℂ P.a
  let g (z : ℂ) := P.f z - L z
  have hd : Differentiable ℝ P.f := fun z => (P.derivative z).differentiableAt
  have hg : Differentiable ℝ g := hd.sub L.differentiable
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ z in cobounded ℂ, ‖fderiv ℝ g z‖ ≤ ε := by
    filter_upwards [P.exterior, P.limit.eventually (Metric.ball_mem_nhds _ hε)] with z hz ha
    have h : ‖P.A z - P.a‖ ≤ ε := by rw [← dist_eq_norm]; exact le_of_lt ha
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le (fun u => ?_)
    rw [show g = P.f - L from rfl,fderiv_sub (hd z) L.differentiableAt,L.fderiv,sub_apply,hz]
    change ‖P.A z * u - P.a * u‖ ≤ _
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hm := (sublinear hg he).add_const P.a
  rw [zero_add] at hm
  refine hm.congr' (not_zero.mono fun z hz => ?_)
  change (P.f z - P.a*z)/z + P.a = P.f z / z
  field_simp
  ring

lemma far : Tendsto P.f (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine (P.asymptotic.norm.pos_mul_atTop (norm_pos_iff.mpr P.regular)
    tendsto_norm_cobounded_atTop).congr' ?_
  filter_upwards [not_zero] with z hz
  change ‖P.f z / z‖ * ‖z‖ = _
  rw [← norm_mul,div_mul_cancel₀ _ hz]

theorem proper : IsProperMap P.f := by
  rw [isProperMap_iff_tendsto_cocompact,← Metric.cobounded_eq_cocompact]
  exact ⟨P.smooth.continuous,P.far⟩

end Coordinate

end

end NullPenrose.Uniformization.Global
