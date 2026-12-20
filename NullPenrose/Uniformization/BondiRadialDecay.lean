module

public import NullPenrose.Uniformization.BondiHardy

/-!
# Radial decay for the luminosity integrals

The Cauchy–Schwarz estimate controls the metric tail. The outgoing
solution with nonnegative source obeys a lower bound on every dyadic
interval. Its finite integral or finite square integral then gives
the corresponding pointwise little-oh estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


variable {a x : ℝ} {G : ℝ → ℝ}

/-- Vanishing of the tails of an integrable density, proved by dominated
convergence on the given half-line. -/
lemma tail_limit (hi : IntegrableOn G (Ioi a)) : Tendsto (tail G) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => ∫ t in Ioi a, (Ioi r).indicator G t) atTop
      (𝓝 (∫ _t in Ioi a, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun r => (Ioi r).indicator G) (f := fun _ => 0) (fun t => ‖G t‖)
      (Eventually.of_forall fun _ =>
        (Integrable.aestronglyMeasurable hi).indicator measurableSet_Ioi)
      (Eventually.of_forall fun _ => Eventually.of_forall (norm_indicator_le_norm_self G))
      (Integrable.norm hi) ?_
    refine Eventually.of_forall fun t => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t] with r hr
    exact (indicator_of_notMem (not_lt.mpr hr : t ∉ Ioi r) G).symm
  rw [integral_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop a] with r hr
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hr, tail]

lemma tendsto_zero_of_square {f : ℝ → ℝ}
    (h : Tendsto (fun r => f r ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, Real.sqrt_zero] using h.sqrt

theorem tail_decay (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a)) :
    Tendsto (fun r => Real.sqrt r * tail G r) atTop (𝓝 0) := by
  refine tendsto_zero_of_square (squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
    ?_ (tail_limit hi))
  filter_upwards [eventually_gt_atTop a] with r hr
  have hri := hi.mono_set (Ioi_subset_Ioi hr.le)
  have hnn := fun t ht => hn t (Ioi_subset_Ioi hr.le ht)
  have hr' := ha.trans hr
  have h := (tail_cauchy hr' (energy_measurable hr' hnn hri) hri).2
  rw [mul_pow, Real.sq_sqrt hr'.le]
  exact (mul_le_mul_of_nonneg_left h hr'.le).trans_eq (by rw [← mul_assoc,
    mul_one_div_cancel hr'.ne', one_mul, tail])

/-- A positive function comparable from below on its right dyadic intervals
has the expected pointwise decay when its integral is finite. -/
lemma dyadic_decay {f : ℝ → ℝ} {C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hn : ∀ t ∈ Ioi a, 0 ≤ f t) (hi : IntegrableOn f (Ioi a))
    (hd : ∀ r ∈ Ioi a, ∀ t ∈ Ioc r (2 * r), f r ≤ C * f t) :
    Tendsto (fun r => r * f r) atTop (𝓝 0) := by
  have h := (tail_limit hi).const_mul C
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop a] with r hr
    exact mul_nonneg (ha.trans hr).le (hn r hr)
  filter_upwards [eventually_gt_atTop a] with r hr
  have hr' := ha.trans hr
  have hri := hi.mono_set (Ioi_subset_Ioi hr.le)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi r)] f :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hn t (hr.trans ht)
  have hsub : Ioc r (2*r) ≤ᵐ[volume] Ioi r :=
    Eventually.of_forall fun _ ht => ht.1
  calc
    r * f r = ∫ _t in Ioc r (2*r), f r := by
      rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (by linarith),
        smul_eq_mul, show 2*r-r = r by ring]
    _ ≤ ∫ t in Ioc r (2*r), C * f t :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
        ((hri.mono_set Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc (hd r hr)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hri hnn hsub) hC

lemma outgoing_comparison (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn G (Ioi a)) (r : ℝ) (hr : r ∈ Ioi a) (t : ℝ) (ht : t ∈ Ioc r (2*r)) :
    outgoing a G r ≤ 4 * outgoing a G t := by
  have hr' := ha.trans hr
  have ht' := hr'.trans ht.1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a t)] (fun s => s ^ 2 * G s) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      mul_nonneg (sq_nonneg _) (hn s hs.1)
  have hsub : Ioc a r ≤ᵐ[volume] Ioc a t :=
    Eventually.of_forall fun _ hs => ⟨hs.1, hs.2.trans ht.1.le⟩
  have h := setIntegral_mono_set (outgoing_integrable ha hi t) hnn hsub
  rw [outgoing_apply hr', outgoing_apply ht']
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hle := pow_le_pow_left₀ ht'.le ht.2 2
  exact (mul_le_mul_of_nonneg_left hle (integral_nonneg_of_ae hnn)).trans_eq (by ring)

theorem outgoing_decay (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a)) :
    Tendsto (fun r => Real.sqrt r * outgoing a G r) atTop (𝓝 0) := by
  have hm := energy_integrable ha hn hi
  have h : Tendsto (fun r => r * outgoing a G r ^ 2) atTop (𝓝 0) := by
    refine dyadic_decay ha (C := 4 ^ 2) (by norm_num) (fun _ _ => sq_nonneg _)
      (outgoing_energy ha hn hi).1 ?_
    intro r hr t ht
    rw [← mul_pow]
    exact pow_le_pow_left₀ (outgoing_nonnegative hn _) (outgoing_comparison ha hn hm r hr t ht) _
  refine tendsto_zero_of_square (h.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [mul_pow, Real.sq_sqrt hr]

theorem outgoing_one_decay (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t * G t) (Ioi a)) :
    Tendsto (fun r => r * outgoing a G r) atTop (𝓝 0) :=
  dyadic_decay ha (C := 4) (by norm_num) (fun r _ => outgoing_nonnegative hn r)
    (outgoing_one ha hn hi).1 (outgoing_comparison ha hn (integrable_of_first_moment ha hi))

end NullPenrose.Uniformization.Bondi
