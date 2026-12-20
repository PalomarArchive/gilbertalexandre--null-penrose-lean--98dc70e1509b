module

public import NullPenrose.Uniformization.BondiRadialDecay

/-!
# First radial moments for signed sources

Weighted absolute integrability controls both the outgoing solution
of the projected connection equation and tails of the lapse source.
A finite second moment controls the shift after multiplication by
the square of the radius.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


variable {a x : ℝ} {G : ℝ → ℝ}

lemma first_abs (ha : 0 < a) (hi : IntegrableOn (fun t => t * G t) (Ioi a)) :
    IntegrableOn (fun t => t * |G t|) (Ioi a) := by
  refine IntegrableOn.congr_fun (Integrable.abs hi) ?_ measurableSet_Ioi
  intro t ht
  exact (abs_mul t (G t)).trans (by rw [abs_of_pos (ha.trans ht)])

lemma outgoing_measurable (ha : 0 < a) (hi : IntegrableOn (fun t => t * G t) (Ioi a)) :
    AEStronglyMeasurable (outgoing a G) (volume.restrict (Ioi a)) := by
  let μ := volume.restrict (Ioi a)
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => headKernel z.1 z.2 * (z.2 * G z.2))
      (μ.prod μ) :=
    head_measurable.aestronglyMeasurable.mul (Integrable.aestronglyMeasurable hi).comp_snd
  refine hm.integral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (head_kernel_identity ha (integrable_of_first_moment ha hi) hx).2

lemma outgoing_abs (ha : 0 < a) (hi : IntegrableOn G (Ioi a)) (hx : a < x) :
    |outgoing a G x| ≤ outgoing a (fun t => |G t|) x := by
  rw [outgoing_apply (ha.trans hx), outgoing_apply (ha.trans hx), abs_div,
    abs_of_nonneg (sq_nonneg x)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h := integral_mono_ae (Integrable.norm (outgoing_integrable ha hi x))
    (outgoing_integrable ha (Integrable.abs hi) x) (Eventually.of_forall fun t => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t), le_refl])
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans h

theorem outgoing_signed (ha : 0 < a)
    (hi : IntegrableOn (fun t => t * G t) (Ioi a)) :
    IntegrableOn (outgoing a G) (Ioi a) ∧
    (∫ r in Ioi a, |outgoing a G r|) ≤ (∫ t in Ioi a, t * |G t|) ∧
    Tendsto (fun r => r * outgoing a G r) atTop (𝓝 0) := by
  have hn : ∀ t ∈ Ioi a, 0 ≤ |G t| := fun _ _ => abs_nonneg _
  obtain ⟨h,H⟩ := outgoing_one ha hn (first_abs ha hi)
  have hb := fun {x : ℝ} (hx : a < x) =>
    outgoing_abs ha (integrable_of_first_moment ha hi) hx
  have hm : IntegrableOn (outgoing a G) (Ioi a) := by
    refine Integrable.mono' h (outgoing_measurable ha hi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (Real.norm_eq_abs _).trans_le (hb hr)
  refine ⟨hm, (setIntegral_mono_on (Integrable.abs hm) h measurableSet_Ioi
    (fun _ hr => hb hr)).trans H, ?_⟩
  refine squeeze_zero_norm' ?_ (outgoing_one_decay ha hn (first_abs ha hi))
  filter_upwards [eventually_gt_atTop a] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ha.trans hr)]
  exact mul_le_mul_of_nonneg_left (hb hr) (ha.trans hr).le

lemma tail_column_one (ha : 0 < a) (hx : a < x) :
    IntegrableOn (fun t => tailKernel t x) (Ioi a) ∧
    (∫ t in Ioi a, tailKernel t x) ≤ 1 := by
  obtain ⟨hi,he⟩ := head_indicator (a := a) (x := x) (f := fun _ => x⁻¹)
    (integrableOn_const (by simp [Real.volume_Ioc]))
  refine ⟨hi, he.trans_le ?_⟩
  rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hx.le),
    smul_eq_mul, ← div_eq_mul_inv, div_le_one (ha.trans hx)]
  exact sub_le_self _ ha.le

theorem tail_one (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t * G t) (Ioi a)) :
    IntegrableOn (tail G) (Ioi a) ∧
    (∫ r in Ioi a, tail G r) ≤ ∫ t in Ioi a, t * G t := by
  have hs := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := a))
  obtain ⟨_,hout,hb⟩ := kernel_one tail_measurable (C := 1)
    (hs.mono fun t ht => ⟨Eventually.of_forall (tail_nonneg (ha.trans ht)), tail_column_one ha ht⟩)
    hi (hs.mono fun t ht => mul_nonneg (ha.trans ht).le (hn t ht))
  have he : EqOn (fun r => ∫ t in Ioi a, tailKernel r t * (t * G t)) (tail G) (Ioi a) :=
    fun _ hr => (tail_kernel_identity ha (integrable_of_first_moment ha hi) hr).2
  refine ⟨IntegrableOn.congr_fun hout he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he]
  rwa [one_mul] at hb

theorem tail_one_decay (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t * G t) (Ioi a)) :
    Tendsto (fun r => r * tail G r) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tail_limit hi)
  · filter_upwards [eventually_gt_atTop a] with r hr
    exact mul_nonneg (ha.trans hr).le (tail_nonnegative hn hr.le)
  filter_upwards [eventually_gt_atTop a] with r hr
  rw [tail, tail, ← integral_const_mul]
  exact setIntegral_mono_on
    (((integrable_of_first_moment ha hi).mono_set (Ioi_subset_Ioi hr.le)).const_mul _)
    (hi.mono_set (Ioi_subset_Ioi hr.le)) measurableSet_Ioi fun t ht =>
      mul_le_mul_of_nonneg_right (le_of_lt ht) (hn t (hr.trans ht))

theorem tail_second_decay (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t ^ 2 * G t) (Ioi a)) :
    Tendsto (fun r => r ^ 2 * tail G r) atTop (𝓝 0) := by
  have h₁ : IntegrableOn (fun t => t * G t) (Ioi a) :=
    integrable_of_first_moment ha (by simpa only [sq, mul_assoc] using hi)
  refine squeeze_zero' ?_ ?_ (tail_limit hi)
  · filter_upwards [eventually_gt_atTop a] with r hr
    exact mul_nonneg (sq_nonneg _) (tail_nonnegative hn hr.le)
  filter_upwards [eventually_gt_atTop a] with r hr
  rw [tail, tail, ← integral_const_mul]
  exact setIntegral_mono_on
    (((integrable_of_first_moment ha h₁).mono_set (Ioi_subset_Ioi hr.le)).const_mul _)
    (hi.mono_set (Ioi_subset_Ioi hr.le)) measurableSet_Ioi fun t ht =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.trans hr).le (le_of_lt ht) _)
        (hn t (hr.trans ht))

end NullPenrose.Uniformization.Bondi
