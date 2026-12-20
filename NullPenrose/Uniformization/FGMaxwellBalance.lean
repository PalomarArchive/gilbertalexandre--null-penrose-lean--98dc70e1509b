module

public import NullPenrose.Uniformization.FGMaxwellRemainder

/-!
After optical saturation the integral of the pointwise nonnegative Coulomb remainder splits
into the charged energy and three explicit moments of the initial radius. At equality this
forces the area radius above the extremal threshold, and the remainder tends to zero along
a common subsequence almost everywhere on the fixed boundary sphere.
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

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace BoundaryMaxwell

open NullPenrose.ChargedPenrose
open RN RN.Maxwell RN.Maxwell.Field
open NullPenrose.ShearedSkyTransport (divZS)
open Polar

namespace Coulomb

variable {S : Physical} {D : Maxwell.Field} (h : S.Saturated) (m : D.Equations S)

lemma integral_first : (∫ x, first S D x ∂skyMeasure) = D.Q S := by
  rw [integral_skyMeasure first_cont.aestronglyMeasurable]
  simp only [first,pt_skyPt]
  rfl

lemma integral_second : (∫ x, second S D x ∂skyMeasure) = D.magneticCharge S := by
  rw [integral_skyMeasure second_cont.aestronglyMeasurable]
  simp only [second,pt_skyPt]
  rfl

lemma integral_paired : (∫ x, paired S D x ∂skyMeasure) = D.totalCharge S^2 := by
  unfold paired
  rw [integral_add ((compact_integrable first_cont).const_mul _)
    ((compact_integrable second_cont).const_mul _),integral_const_mul,integral_const_mul,
    integral_first,integral_second,norm_identity,pow_two,pow_two]

include h in
lemma volume_exact (x : Sph) : volumePrice S x = intercept S x ^ 3 := by
  let F (t : ℝ) := (t+intercept S x)^3/3
  have hd (t : ℝ) (ht : t ∈ uIcc 0 (time S x)) : HasDerivAt F (S.q (t,pt x)) t := by
    rw [uIcc_of_le (time_pos _ _).le] at ht
    rw [area h x ht]
    refine ((((hasDerivAt_id' t).add_const _).pow 3).div_const 3).congr_deriv ?_
    ring
  have hc : Continuous (fun t => S.q (t,pt x)) :=
    S.q_C2.continuous.comp (continuous_id.prodMk continuous_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  change (time S x + intercept S x)^3 - 3 * (∫ t in (0:ℝ)..time S x, S.q (t,pt x)) = _
  rw [hi]
  unfold F
  ring

include h m

lemma integral_tail :
    (∫ x, tail S D x ∂skyMeasure) =
      ∫ w, D.H S (sky w) / ((S.X w).T + (S.X w).u) ∂skyProb := by
  rw [integral_skyMeasure tail_cont.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change tail S D (skyPt w) = D.H S (sky w) / ((S.X w).T + (S.X w).u)
  rw [tail,← flux_eq h m,time,intercept,pt_skyPt,S.graph,S.radius]
  rfl

lemma balance (a ν : ℝ) :
    (∫ x, remainder S D a x ∂skyMeasure) =
      2 * Maxwell.Gauge.cost S D ν - ν * (∫ x, intercept S x ^ 3 ∂skyMeasure)
      - (∫ x, intercept S x ∂skyMeasure) - 2/a * D.totalCharge S ^ 2 +
      (D.totalCharge S / a)^2 * (∫ x, intercept S x ∂skyMeasure) := by
  have hp := compact_integrable (price_cont S)
  have hu := compact_integrable (intercept_cont S)
  have ht := compact_integrable (tail_cont (S := S) (D := D))
  have hq := (compact_integrable (paired_cont (S := S) (D := D))).const_mul (2 / a)
  have he := integral_total S ν
  simp_rw [volume_exact h] at he
  have h₁ : Integrable (fun x => excess S x + tail S D x) skyMeasure :=
    (compact_integrable (excess_cont S)).add ht
  unfold remainder
  rw [integral_add (h₁.sub' hq) (hu.const_mul _),
    integral_sub h₁ hq,integral_add (compact_integrable (excess_cont S)) ht,
    integral_const_mul,integral_const_mul,integral_paired,
    integral_tail h m,Maxwell.Gauge.cost]
  unfold excess
  rw [integral_sub hp hu]
  linarith

end Coulomb

namespace Series

open Coulomb
variable {Y : ℕ → Physical} {a ν Q : ℝ} {C : Clock Y} (G : Gauge C)
    (h : C.Affine a) (ha : 0 < a) (L : Series Y a ν Q)

include h in
lemma intercept_limit (x : Sph) :
    Tendsto (fun n => intercept (Y n) x) atTop (𝓝 a) := by
  simp only [h.intercept_affine]
  simpa using (C.measure_limit x).mul_const a

include G h ha in
lemma moment_limit (j : ℕ) :
    Tendsto (fun n => ∫ x, intercept (Y n) x ^ j ∂skyMeasure) atTop (𝓝 (a^j)) := by
  apply integral_limit_const (M := (2*a)^j) (fun n => (intercept_cont _).pow _)
  · filter_upwards [G.bounded] with n hn x
    change ‖intercept (Y n) x ^ j‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg (Rest.intercept_pos _ _).le _)]
    apply pow_le_pow_left₀ (Rest.intercept_pos _ _).le
    rw [h.intercept_affine]
    exact mul_le_mul_of_nonneg_right (hn x).2.1 ha.le
  · exact fun x => (intercept_limit h x).pow _

include G h ha

lemma price_limit (hl : Tendsto L.costAt atTop (𝓝 (mCharged ν Q a))) :
    Tendsto (fun n => ∫ x, remainder (Y n) (L.field n) a x ∂skyMeasure) atTop
      (𝓝 (2 * mCharged ν Q a - phiQ ν Q a)) := by
  have hu : Tendsto (fun n => ∫ x, intercept (Y n) x ∂skyMeasure) atTop (𝓝 a) := by
    simpa only [pow_one] using moment_limit G h ha 1
  have hv := moment_limit G h ha 3
  have hc := (((((hl.const_mul 2).sub (hv.const_mul ν)).sub hu).sub_const (2/a * Q^2)).add
    (hu.const_mul ((Q/a)^2)))
  have he : 2 * mCharged ν Q a - ν * a^3 - a - 2/a * Q^2 + (Q/a)^2 * a =
      2 * mCharged ν Q a - phiQ ν Q a := by
    unfold phiQ
    field_simp
    ring
  rw [he] at hc
  refine hc.congr fun n => ?_
  rw [balance (h.saturated n) (L.equations n) a ν,L.charge]
  rfl

theorem extremal (hν : 0 ≤ ν) (hl : Tendsto L.costAt atTop (𝓝 (mCharged ν Q a))) :
    ChargedPenrose.ae ν Q ≤ a ∧
      Tendsto (fun n => ∫ x, remainder (Y n) (L.field n) a x ∂skyMeasure) atTop (𝓝 0) := by
  have ht := price_limit G h ha L hl
  have hp : 0 ≤ 2 * mCharged ν Q a - phiQ ν Q a :=
    ge_of_tendsto ht (Eventually.of_forall fun n => integral_nonneg
      (remainder_nonnegative (h.saturated n) (L.equations n) ha))
  obtain ⟨hmin,hunique⟩ := mCharged_isLeast (Q := Q) ha hν
  have he : phiQ ν Q a = 2 * mCharged ν Q a :=
    le_antisymm (sub_nonneg.mp hp) (hmin.2 ⟨a,le_rfl,rfl⟩)
  have hb := hunique a le_rfl he
  rw [he,sub_self] at ht
  exact ⟨(le_max_right _ _).trans_eq hb.symm,ht⟩

theorem subsequence (hν : 0 ≤ ν) (hl : Tendsto L.costAt atTop (𝓝 (mCharged ν Q a))) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂skyMeasure, Tendsto (fun i => remainder (Y (k i)) (L.field (k i)) a x)
        atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal (extremal G h ha L hν hl).2
  rw [ENNReal.ofReal_zero] at ht
  have hm : TendstoInMeasure skyMeasure (fun n => remainder (Y n) (L.field n) a) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    refine ht.congr (fun n => ?_)
    have hi := compact_integrable (remainder_cont (S := Y n) (D := L.field n) a)
    have hp := remainder_nonnegative (h.saturated n) (L.equations n) ha
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp)]
    exact lintegral_congr fun x => by
      rw [← ofReal_norm,Real.norm_of_nonneg (hp x)]
  exact hm.exists_seq_tendsto_ae

end Series
end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
