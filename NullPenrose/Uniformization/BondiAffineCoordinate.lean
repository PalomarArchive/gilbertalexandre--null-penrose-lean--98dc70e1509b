module

public import NullPenrose.Uniformization.BondiAffineTail

/-!
# Affine parameter normalized at infinity

The lapse is determined by the nonaffinity and its terminal
normalization. Integrating it from the first cut yields a global
monotone coordinate with a well-defined intercept.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

open Asymptotics

namespace Affine

structure Ray where
  origin : ℝ
  positive : 0 < origin
  κ : ℝ → ℝ
  continuous : ContinuousOn κ (Ici origin)
  order : Decays 3 κ

namespace Ray
variable (S : Ray)

lemma κ_tail : IntegrableOn S.κ (Ioi S.origin) ∧ Decays 2 (tail S.κ) :=
  Power.primitive (by decide : 0 < 2) S.continuous S.order

def lapse (r : ℝ) := exp (-tail S.κ (max S.origin r))

lemma lapse_positive (r : ℝ) : 0 < S.lapse r := exp_pos _

lemma lapse_continuous : Continuous S.lapse :=
  Real.continuous_exp.comp (extend_continuous (tail_continuous S.κ_tail.1 S.continuous)).neg

lemma lapse_eq {r : ℝ} (hr : S.origin ≤ r) :
    S.lapse r = exp (-tail S.κ r) := by rw [lapse, max_eq_right hr]

lemma lapse_derivative {r : ℝ} (hr : S.origin < r) :
    HasDerivAt S.lapse (S.lapse r * S.κ r) r := by
  have hd := (tail_derivative S.κ_tail.1 S.continuous hr).neg.exp
  rw [neg_neg, Pi.neg_apply, ← S.lapse_eq hr.le] at hd
  exact hd.congr_of_eventuallyEq ((eventually_gt_nhds hr).mono fun _ hx =>
    S.lapse_eq (le_of_lt hx))

lemma lapse_tendsto : Tendsto S.lapse atTop (𝓝 1) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp (tail_zero S.κ_tail.1).neg
  rw [neg_zero, Real.exp_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop S.origin] with r hr
  exact (S.lapse_eq hr).symm

def deficit (r : ℝ) := 1 - S.lapse r

lemma deficit_continuous : Continuous S.deficit := continuous_const.sub S.lapse_continuous

lemma deficit_order : Decays 2 S.deficit := by
  have h := S.κ_tail.2
  refine IsBigO.trans (IsBigO.of_bound 2 ?_) h
  filter_upwards [eventually_ge_atTop S.origin,
    (tail_zero S.κ_tail.1).abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))]
    with r hr ht
  rw [norm_mul, norm_mul, deficit, S.lapse_eq hr, norm_sub_rev, mul_left_comm]
  simp only [Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa only [abs_neg] using Real.abs_exp_sub_one_le (x := -tail S.κ r) (by
    rw [abs_neg]; exact le_of_lt ht)

lemma deficit_tail :
    IntegrableOn S.deficit (Ioi S.origin) ∧ Decays 1 (tail S.deficit) :=
  Power.primitive (by decide : 0 < 1) S.deficit_continuous.continuousOn S.deficit_order

def intercept := S.origin + tail S.deficit S.origin

def coordinate (r : ℝ) := ∫ t in S.origin..r, S.lapse t

lemma coordinate_deriv (r : ℝ) : HasDerivAt S.coordinate (S.lapse r) r :=
  intervalIntegral.integral_hasDerivAt_right (S.lapse_continuous.intervalIntegrable _ _)
    (S.lapse_continuous.stronglyMeasurableAtFilter _ _) S.lapse_continuous.continuousAt

lemma coordinate_continuous : Continuous S.coordinate :=
  continuous_iff_continuousAt.mpr fun r => (S.coordinate_deriv r).continuousAt

lemma coordinate_strict : StrictMono S.coordinate :=
  strictMono_of_hasDerivAt_pos S.coordinate_deriv S.lapse_positive

lemma coordinate_zero : S.coordinate S.origin = 0 :=
  intervalIntegral.integral_same

lemma coordinate_left {r : ℝ} (hr : r ≤ S.origin) :
    S.coordinate r = S.lapse S.origin * (r - S.origin) := by
  have he : S.coordinate r = ∫ _ in S.origin..r, S.lapse S.origin := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_ge hr] at ht
    rw [lapse, lapse, max_eq_left ht.2, max_self]
  rw [he, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

lemma coordinate_right {r : ℝ} (hr : S.origin ≤ r) :
    S.coordinate r = r - S.intercept + tail S.deficit r := by
  have ht : (∫ t in S.origin..r, S.deficit t) = r - S.origin - S.coordinate r := by
    unfold deficit coordinate
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (S.lapse_continuous.intervalIntegrable _ _), intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
  rw [tail_difference S.deficit_tail.1 hr, ht, intercept]
  ring

lemma coordinate_tendsto : Tendsto S.coordinate atTop atTop := by
  have h := (tendsto_id.atTop_add (tendsto_const_nhds (x := -S.intercept))).atTop_add
    (tail_zero S.deficit_tail.1)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop S.origin] with r hr
  exact (S.coordinate_right hr).symm

lemma coordinate_bot : Tendsto S.coordinate atBot atBot := by
  have h := (tendsto_id.atBot_add (tendsto_const_nhds (x := -S.origin))).const_mul_atBot
    (S.lapse_positive S.origin)
  refine h.congr' ?_
  filter_upwards [eventually_le_atBot S.origin] with r hr
  exact (S.coordinate_left hr).symm

/-- The portion below the first cut is extended linearly, only to
use an ordinary inverse derivative also at the initial endpoint. -/
def equiv : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ S.coordinate_strict
    (S.coordinate_continuous.surjective S.coordinate_tendsto S.coordinate_bot)

def radius := S.equiv.symm

lemma coord_radius (t : ℝ) : S.coordinate (S.radius t) = t := S.equiv.apply_symm_apply t

lemma radius_coord (r : ℝ) : S.radius (S.coordinate r) = r := S.equiv.symm_apply_apply r

lemma radius_zero : S.radius 0 = S.origin := by rw [← S.coordinate_zero, radius_coord]

lemma radius_ge {t : ℝ} (ht : 0 ≤ t) : S.origin ≤ S.radius t := by
  rw [← S.radius_zero]
  exact S.radius.monotone ht

lemma radius_gt {t : ℝ} (ht : 0 < t) : S.origin < S.radius t := by
  rw [← S.radius_zero]
  exact S.radius.strictMono ht

lemma radius_tendsto : Tendsto S.radius atTop atTop := S.radius.tendsto_atTop

lemma radius_derivative (t : ℝ) :
    HasDerivAt S.radius (S.lapse (S.radius t))⁻¹ t :=
  HasDerivAt.of_local_left_inverse S.radius.continuous.continuousAt (S.coordinate_deriv _)
    (S.lapse_positive _).ne' (Eventually.of_forall S.coord_radius)

lemma radius_error {t : ℝ} (ht : 0 ≤ t) :
    S.radius t - t - S.intercept = -tail S.deficit (S.radius t) := by
  have hh := S.coordinate_right (S.radius_ge ht)
  rw [S.coord_radius] at hh
  linarith

theorem radius_shift : Tendsto (fun t => S.radius t - t) atTop (𝓝 S.intercept) := by
  have h := ((tail_zero S.deficit_tail.1).comp S.radius_tendsto).neg.add_const S.intercept
  rw [neg_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (eq_sub_iff_add_eq.mp (S.radius_error ht).symm)

lemma affine_ratio : Tendsto (fun t => t / S.radius t) atTop (𝓝 1) := by
  have h := (S.radius_shift.mul S.radius_tendsto.inv_tendsto_atTop).const_sub 1
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hp := S.positive.trans_le (S.radius_ge ht)
  rw [Pi.inv_apply]
  field_simp
  ring

lemma radial_ratio : Tendsto (fun t => S.radius t / t) atTop (𝓝 1) := by
  have h := S.affine_ratio.inv₀ one_ne_zero
  simpa only [inv_div, inv_one] using h

theorem compose_order {n : ℕ} {f : ℝ → ℝ} (hf : Decays n f) :
    Decays n (f ∘ S.radius) := by
  have h := IsBigO.mul ((S.affine_ratio.pow n).isBigO_one ℝ)
    (IsBigO.comp_tendsto hf S.radius_tendsto)
  simp only [one_mul, Function.comp_apply] at h
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hp := S.positive.trans_le (S.radius_ge ht)
  rw [div_pow, Function.comp_apply]
  field_simp

theorem shift_order : Decays 1 (fun t => S.radius t - t - S.intercept) := by
  have h := IsBigO.neg_left (S.compose_order S.deficit_tail.2)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [S.radius_error ht, mul_neg]
  rfl

def speed (t : ℝ) := (S.lapse (S.radius t))⁻¹

lemma speed_pos (t : ℝ) : 0 < S.speed t := inv_pos.mpr (S.lapse_positive _)

lemma speed_limit : Tendsto S.speed atTop (𝓝 1) := by
  have h := (S.lapse_tendsto.comp S.radius_tendsto).inv₀ one_ne_zero
  rw [inv_one] at h
  exact h

theorem speed_order : Decays 2 (fun t => S.speed t - 1) := by
  have h := IsBigO.mul (S.compose_order S.deficit_order) (S.speed_limit.isBigO_one ℝ)
  simp only [one_mul] at h
  refine h.congr (fun t => ?_) (fun _ => rfl)
  simp only [Function.comp_apply, deficit, speed]
  field_simp [(S.lapse_positive _).ne']

theorem acceleration {t : ℝ} (ht : 0 < t) :
    HasDerivAt S.speed (- S.κ (S.radius t) * S.speed t^2) t := by
  have hd := ((S.lapse_derivative (S.radius_gt ht)).comp t (S.radius_derivative t)).inv
    (S.lapse_positive _).ne'
  refine hd.congr_deriv ?_
  rw [speed]
  simp only [Function.comp_apply]
  field_simp [(S.lapse_positive _).ne']

end Ray

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
