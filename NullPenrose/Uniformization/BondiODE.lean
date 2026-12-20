module

public import NullPenrose.Uniformization.BondiPrimitive

/-!
# Banach-valued radial estimates

A separating collection of tests identifies the limit of the metric
in its normed function space. A derivative majorant then yields the
tail estimate. The increment inequality on compact intervals will be
used for both connection and luminosity equations.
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

/-- A weak zero limit detected by a separating family of continuous
linear functionals. For the metric deviation these can be the smooth
distributional tests on the round sphere. -/
def WeakZero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (u : ℝ → X) : Prop :=
  ∃ T : Set (X →L[ℝ] ℝ),
    (∀ v, (∀ L ∈ T, L v = 0) → v = 0) ∧
    ∀ L ∈ T, Tendsto (fun r => L (u r)) atTop (𝓝 0)

theorem WeakZero.strong (hw : WeakZero u) (hd : ∀ r ∈ Ioi a, HasDerivAt u (du r) r)
    (hi : IntegrableOn du (Ioi a)) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨T,hsep,hT⟩ := hw
  have h := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hd hi
  have he : limUnder atTop u = 0 := hsep _ fun L hL =>
    tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp h) (hT L hL)
  rwa [he] at h

/-- Integrating the first derivative from infinity gives the metric tail
majorant, including its norm estimate. -/
theorem norm_tail_bound (hd : ∀ r ∈ Ioi a, HasDerivAt u (du r) r)
    (hi : IntegrableOn du (Ioi a)) (hlim : Tendsto u atTop (𝓝 0)) {r : ℝ} (hr : a < r) :
    ‖u r‖ ≤ tail (fun t => ‖du t‖) r := by
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (hd r hr).continuousAt.continuousWithinAt
    (fun t ht => hd t (hr.trans ht)) (hi.mono_set (Ioi_subset_Ioi hr.le)) hlim
  rw [zero_sub] at he
  have h := norm_integral_le_integral_norm (μ := volume.restrict (Ioi r)) du
  rw [he, norm_neg] at h
  exact h

theorem derivative_increment {R r : ℝ} (hR : a ≤ R) (hr : R ≤ r)
    (hc : ContinuousOn u (Ici a)) (hd : ∀ t ∈ Ioi a, HasDerivAt u (du t) t)
    (hm : AEStronglyMeasurable du (volume.restrict (Ioi a)))
    {F : ℝ → ℝ} (hi : IntegrableOn F (Ioc R r))
    (hb : ∀ t ∈ Ioc R r, ‖du t‖ ≤ F t) :
    ‖u r‖ ≤ ‖u R‖ + ∫ t in Ioc R r, F t := by
  have hsub : Ioc R r ⊆ Ioi a := fun _ ht => hR.trans_lt ht.1
  have hdi : IntegrableOn du (Ioc R r) :=
    Integrable.mono' hi (hm.mono_measure (Measure.restrict_mono hsub le_rfl))
      ((ae_restrict_mem measurableSet_Ioc).mono hb)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
    (hc.mono (fun _ ht => hR.trans ht.1))
    (fun t ht => hd t (hR.trans_lt ht.1))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr hdi)
  rw [intervalIntegral.integral_of_le hr] at he
  calc
    ‖u r‖ = ‖u R + ∫ t in Ioc R r, du t‖ := by rw [he, add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right
      ((norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (Integrable.norm hdi) hi measurableSet_Ioc hb)) _)

/-- The three metric estimates used in the luminosity equations, obtained
from the distributional limit and weighted radial derivative energy. -/
theorem metric_tail (ha : 0 < a) (hw : WeakZero u)
    (hd : ∀ r ∈ Ioi a, HasDerivAt u (du r) r)
    (hm : AEStronglyMeasurable du (volume.restrict (Ioi a)))
    (hi : IntegrableOn (fun t => t ^ 2 * ‖du t‖ ^ 2) (Ioi a)) :
    IntegrableOn du (Ioi a) ∧ Tendsto u atTop (𝓝 0) ∧
    (∀ r ∈ Ioi a, ‖u r‖ ≤ tail (fun t => ‖du t‖) r) ∧
    IntegrableOn (fun r => ‖u r‖ ^ 2) (Ioi a) ∧
    (∫ r in Ioi a, ‖u r‖ ^ 2) ≤ 4 * (∫ t in Ioi a, t ^ 2 * ‖du t‖ ^ 2) ∧
    Tendsto (fun r => Real.sqrt r * ‖u r‖) atTop (𝓝 0) := by
  have hn : ∀ t ∈ Ioi a, 0 ≤ ‖du t‖ := fun _ _ => norm_nonneg _
  have hu : IntegrableOn du (Ioi a) := (integrable_norm_iff hm).mp (energy_integrable ha hn hi)
  have hlim := hw.strong hd hu
  have hb : ∀ r ∈ Ioi a, ‖u r‖ ≤ tail (fun t => ‖du t‖) r :=
    fun _ hr => norm_tail_bound hd hu hlim hr
  obtain ⟨hti,hbound⟩ := tail_energy ha hn hi
  have hcmp (r : ℝ) (hr : r ∈ Ioi a) := pow_le_pow_left₀ (norm_nonneg _) (hb r hr) 2
  have hc : ContinuousOn u (Ioi a) :=
    fun r hr => (hd r hr).continuousAt.continuousWithinAt
  have hsq : IntegrableOn (fun r => ‖u r‖ ^ 2) (Ioi a) := by
    refine Integrable.mono' hti ((hc.norm.pow 2).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hcmp r hr)
  refine ⟨hu,hlim,hb,hsq,(setIntegral_mono_on hsq hti measurableSet_Ioi hcmp).trans hbound,
    squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (tail_decay ha hn hi)⟩
  filter_upwards [eventually_gt_atTop a] with r hr
  exact mul_le_mul_of_nonneg_left (hb r hr) (Real.sqrt_nonneg _)

end NullPenrose.Uniformization.Bondi
