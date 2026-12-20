module

public import NullPenrose.Uniformization.BondiODE

/-!
# Absorption of the luminosity coefficient at infinity

Choose the inner end of a tail so that the integral of the coefficient
is less than one half. The maximum of the dual norm on each compact
interval then obeys a linear estimate by the accumulated sources.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


variable {a x : ℝ} {G : ℝ → ℝ}


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {u du : ℝ → V}

variable {K F : ℝ → ℝ}

/-- A radial variation with an integrable multiplicative coefficient
is bounded by the primitive of the additive source. -/
theorem absorb_tail (hc : ContinuousOn u (Ici a))
    (hd : ∀ t ∈ Ioi a, HasDerivAt u (du t) t)
    (hm : AEStronglyMeasurable du (volume.restrict (Ioi a)))
    (hK : ∀ t ∈ Ioi a, 0 ≤ K t) (hKi : IntegrableOn K (Ioi a))
    (hF : ∀ t ∈ Ioi a, 0 ≤ F t) (hFi : ∀ r ∈ Ioi a, IntegrableOn F (Ioc a r))
    (hb : ∀ t ∈ Ioi a, ‖du t‖ ≤ F t + K t * ‖u t‖) :
    ∃ R ∈ Ioi a, ∀ r ∈ Ici R, ‖u r‖ ≤ 2 * (‖u R‖ + ∫ t in Ioc a r, F t) := by
  obtain ⟨R,hR,hsmall⟩ := ((eventually_gt_atTop a).and
    ((tail_limit hKi).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))).exists
  refine ⟨R,hR,fun r hr => ?_⟩
  have hr' : R ≤ r := hr
  obtain ⟨s,hs,hmax⟩ := (isCompact_Icc (a := R) (b := r)).exists_isMaxOn
    (nonempty_Icc.mpr hr') (hc.norm.mono fun _ ht => hR.le.trans ht.1)
  have hsr : Ioc R s ⊆ Ioc a r := fun _ ht => ⟨hR.trans ht.1, ht.2.trans hs.2⟩
  have hF' := hFi r (hR.trans_le hr')
  have hK' := hKi.mono_set (Ioi_subset_Ioi hR.le)
  have hK'' := hK'.mono_set (Ioc_subset_Ioi_self (a := s) (b := R))
  have h₁ : (∫ t in Ioc R s, F t) ≤ ∫ t in Ioc a r, F t :=
    setIntegral_mono_set hF' ((ae_restrict_mem measurableSet_Ioc).mono
      fun _ ht => hF _ ht.1) (Eventually.of_forall fun _ ht => hsr ht)
  have h₂ : (∫ t in Ioc R s, K t) ≤ 1/2 :=
    (setIntegral_mono_set (s := Ioc R s) hK' ((ae_restrict_mem measurableSet_Ioi).mono
      fun _ ht => hK _ (hR.trans ht)) (Eventually.of_forall fun _ ht => ht.1)).trans hsmall.le
  have h₃ : ‖u s‖ ≤ ‖u R‖ + ∫ t in Ioc R s, F t + K t * ‖u s‖ := by
    refine derivative_increment hR.le hs.1 hc hd hm
      ((hF'.mono_set hsr).add (hK''.mul_const _)) ?_
    intro t ht
    have hat : t ∈ Ioi a := hR.trans ht.1
    exact (hb t hat).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hmax ⟨ht.1.le,ht.2.trans hs.2⟩) (hK t hat)) _)
  rw [integral_add (hF'.mono_set hsr) (hK''.mul_const _), integral_mul_const] at h₃
  exact (hmax ⟨hr',le_rfl⟩).trans (by
    linarith [mul_le_mul_of_nonneg_right h₂ (norm_nonneg (u s))])

/-- Additive integrable and square-integrable source terms give the
sub-square-root estimate for the dual norm of the luminosity density. -/
theorem derivative_growth (ha : 0 < a) (hc : ContinuousOn u (Ici a))
    (hd : ∀ t ∈ Ioi a, HasDerivAt u (du t) t)
    (hm : AEStronglyMeasurable du (volume.restrict (Ioi a)))
    (hK : ∀ t ∈ Ioi a, 0 ≤ K t) (hKi : IntegrableOn K (Ioi a))
    (hF : ∀ t ∈ Ioi a, 0 ≤ F t) (hFi : IntegrableOn F (Ioi a))
    (hG : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hGm : AEStronglyMeasurable G (volume.restrict (Ioi a)))
    (hGi : IntegrableOn (fun t => G t ^ 2) (Ioi a))
    (hb : ∀ t ∈ Ioi a, ‖du t‖ ≤ F t + G t + K t * ‖u t‖) :
    Tendsto (fun r => ‖u r‖ / Real.sqrt r) atTop (𝓝 0) := by
  have hGi' (r : ℝ) (hr : r ∈ Ioi a) := (primitive_bound ha hr hGm hGi).1
  obtain ⟨R,_,h⟩ := absorb_tail hc hd hm hK hKi
    (fun t ht => add_nonneg (hF t ht) (hG t ht))
    (fun t ht => (hFi.mono_set Ioc_subset_Ioi_self).add (hGi' t ht)) hb
  refine growth_of_primitive (C := 2 * (‖u R‖ + ∫ t in Ioi a, F t)) (D := 2) ha hGm hGi ?_
  filter_upwards [eventually_gt_atTop a, eventually_ge_atTop R] with r hr hr'
  have h₁ := h r hr'
  rw [integral_add (hFi.mono_set Ioc_subset_Ioi_self) (hGi' r hr)] at h₁
  rw [abs_of_nonneg (norm_nonneg _)]
  have h₂ : (∫ t in Ioc a r, F t) ≤ ∫ t in Ioi a, F t :=
    setIntegral_mono_set hFi ((ae_restrict_mem measurableSet_Ioi).mono hF)
      (Eventually.of_forall fun _ ht => ht.1)
  linarith

omit [NormedSpace ℝ V] [CompleteSpace V] in
lemma linear_bound_of_growth (ha : 0 < a) (hc : ContinuousOn u (Ici a))
    (h : Tendsto (fun r => ‖u r‖ / Real.sqrt r) atTop (𝓝 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioi a, ‖u r‖ ≤ B * r := by
  have hlim : Tendsto (fun r => ‖u r‖ / r) atTop (𝓝 0) := by
    refine (h.div_atTop Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [div_div, Real.mul_self_sqrt hr]
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := R)).exists_bound_of_continuousOn
    (hc.mono Icc_subset_Ici_self)
  refine ⟨max 1 (C / a), zero_le_one.trans (le_max_left _ _), fun r hr => ?_⟩
  have hr' := ha.trans hr
  rcases le_total R r with h₁|h₁
  · exact ((div_lt_iff₀ hr').mp (hR r h₁)).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr'.le)
  · have hb := (div_le_iff₀ ha).mp (le_max_right 1 (C/a))
    exact (hC r ⟨(le_of_lt hr),h₁⟩).trans (hb.trans
      (mul_le_mul_of_nonneg_left (le_of_lt hr) (zero_le_one.trans (le_max_left _ _))))

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem integrable_coefficient_product (ha : 0 < a) (hc : ContinuousOn u (Ici a))
    (h : Tendsto (fun r => ‖u r‖ / Real.sqrt r) atTop (𝓝 0))
    (hK : ∀ t ∈ Ioi a, 0 ≤ K t) (hKi : IntegrableOn (fun r => r * K r) (Ioi a)) :
    IntegrableOn (fun r => K r * ‖u r‖) (Ioi a) := by
  obtain ⟨B,_,hB⟩ := linear_bound_of_growth ha hc h
  have hm := Integrable.aestronglyMeasurable (integrable_of_first_moment ha hKi)
  refine Integrable.mono' (hKi.const_mul B)
    (hm.mul ((hc.norm.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (hK t ht) (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (hB t ht) (hK t ht)).trans_eq (by ring)

end NullPenrose.Uniformization.Bondi
