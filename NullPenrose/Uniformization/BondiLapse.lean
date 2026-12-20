module

public import NullPenrose.Uniformization.BondiEvolution

/-!
# The Bondi lapse

Radial absorption for the lapse equation first gives a uniform bound
in the full angular algebra. Its derivative has a finite first
moment. The inertial normalization in angular L¹ identifies the
integration constant, so the lapse defect is integrable and o(1/r).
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

variable {α : Exponent} [S : FunctionScale α]

open scoped ContDiff

variable {a : ℝ} {Q κ : ℝ → Scalar}

lemma lapse_weak (hq : Tendsto (fun r => ∫ x, ‖Q r x - 1‖ ∂skyMeasure) atTop (𝓝 0)) :
    WeakZero (fun r => Q r - 1) := by
  let T : Set Dual := {L | ∃ (φ : Fit.E3 → ℝ) (hφ : ContDiff ℝ ∞ φ),
    L = density (smooth_test_integrable hφ)}
  refine ⟨T, ?_, ?_⟩
  · intro u hu
    ext x
    exact smooth_separates u.sf.continuous
      (fun φ hφ => hu (density (smooth_test_integrable hφ)) ⟨φ, hφ, rfl⟩) x
  rintro L ⟨φ, hφ, rfl⟩
  have hc : Continuous (fun x : Sph => φ (x:Fit.E3)) :=
    hφ.continuous.comp continuous_subtype_val
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have ht := hq.mul_const C
  rw [zero_mul] at ht
  refine squeeze_zero_norm (fun r => ?_) ht
  have hi : Integrable (fun x => ‖Q r x - 1‖) skyMeasure :=
    ((scalar_integrable (Q r)).sub (integrable_const (1:ℝ))).norm
  rw [density_apply, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Scalar.sub_apply, Scalar.one_apply]
  exact mul_le_mul_of_nonneg_left (hC x (mem_univ _)) (norm_nonneg _)

lemma lapse_bounded (ha : 0 < a) (hc : ContinuousOn Q (Ici a))
    (hd : ∀ r ∈ Ioi a, HasDerivAt Q (κ r * Q r) r)
    (hk : IntegrableOn (fun r => r * ‖κ r‖) (Ioi a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioi a, ‖Q r‖ ≤ C := by
  obtain ⟨R,hR,hb⟩ := absorb_tail (F := fun _ => 0) hc hd (derivative_measurable hd)
    (fun _ _ => norm_nonneg _) (integrable_of_first_moment ha hk)
    (fun _ _ => le_rfl) (fun _ _ => integrable_zero _ _ _) fun _ _ => by
      rw [zero_add]
      exact norm_mul_le _ _
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := R)).exists_bound_of_continuousOn
    (hc.mono Icc_subset_Ici_self)
  refine ⟨max C (2 * ‖Q R‖), le_max_of_le_right (by positivity), fun r hr => ?_⟩
  rcases le_total r R with hl|hl
  · exact le_max_of_le_left (hC r ⟨(le_of_lt hr),hl⟩)
  exact le_max_of_le_right (by simpa using hb r hl)

theorem lapse_estimates (ha : 0 < a) (hc : ContinuousOn Q (Ici a))
    (hd : ∀ r ∈ Ioi a, HasDerivAt Q (κ r * Q r) r)
    (hk : IntegrableOn (fun r => r * ‖κ r‖) (Ioi a))
    (hq : Tendsto (fun r => ∫ x, ‖Q r x - 1‖ ∂skyMeasure) atTop (𝓝 0)) :
    Tendsto Q atTop (𝓝 1) ∧ IntegrableOn (fun r => ‖Q r - 1‖) (Ioi a) ∧
    Tendsto (fun r => r * ‖Q r - 1‖) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := lapse_bounded ha hc hd hk
  let g (r : ℝ) := κ r * Q r
  have hm := derivative_measurable hd
  have hi : IntegrableOn (fun r => r * ‖g r‖) (Ioi a) := by
    refine Integrable.mono' (hk.mul_const C)
      (measurable_id.aestronglyMeasurable.mul hm.norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := (ha.trans ht).le
    rw [Real.norm_of_nonneg (mul_nonneg ht' (norm_nonneg _)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _))) ht'
  have hdi : IntegrableOn g (Ioi a) :=
    (integrable_norm_iff hm).mp (integrable_of_first_moment ha hi)
  have hder (t : ℝ) (ht : t ∈ Ioi a) := (hd t ht).sub_const (1:Scalar)
  have hlim := (lapse_weak hq).strong hder hdi
  have hbound (r : ℝ) (hr : r ∈ Ioi a) := norm_tail_bound hder hdi hlim hr
  have hn : ∀ t ∈ Ioi a, 0 ≤ ‖g t‖ := fun _ _ => norm_nonneg _
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hlim.norm), ?_, ?_⟩
  · refine Integrable.mono' (tail_one ha hn hi).1
      (((hc.sub continuousOn_const).norm.mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (norm_norm _).trans_le (hbound t ht)
  refine squeeze_zero' ?_ ?_ (tail_one_decay ha hn hi)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with _ ht
    exact mul_nonneg ht (norm_nonneg _)
  filter_upwards [eventually_gt_atTop a] with t ht
  exact mul_le_mul_of_nonneg_left (hbound t ht) (ha.trans ht).le

end NullPenrose.Uniformization.Bondi
