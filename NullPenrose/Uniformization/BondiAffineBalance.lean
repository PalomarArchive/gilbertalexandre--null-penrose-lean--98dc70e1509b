module

public import NullPenrose.Uniformization.BondiGaussBonnet

/-!
# An integrated affine balance law

Positive source terms and a finite terminal charge imply integrability
on the full half-cylinder. Fubini then recovers the integrated flux
on almost every complete ray.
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

namespace Affine
namespace Balance

variable {F G C : ℝ → Sph → ℝ}

def cylinder := Ici (0:ℝ) ×ˢ (univ : Set Sph)

def Regular (F : ℝ → Sph → ℝ) := ContinuousOn (Function.uncurry F) cylinder

open NullPenrose.Potential.Schauder

lemma Regular.slice (h : Regular F) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (F t) :=
  ContinuousOn.comp_continuous (g := Function.uncurry F) (f := fun x => (t,x)) h (continuous_const.prodMk continuous_id)
    (fun x => ⟨ht,mem_univ x⟩)

lemma Regular.integrable (h : Regular F) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (F t) skyMeasure := integrable_of_cont (h.slice ht)

lemma Regular.line (h : Regular F) (x : Sph) :
    ContinuousOn (fun t => F t x) (Ici 0) :=
  ContinuousOn.comp h (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht,mem_univ x⟩)

lemma Regular.finite (h : Regular F) (t : ℝ) :
    Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 t)).prod skyMeasure) := by
  rw [← Measure.restrict_univ (μ := skyMeasure), Measure.prod_restrict]
  refine IntegrableOn.mono_set (t := Icc 0 t ×ˢ univ)
    (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ) ?_)
    (prod_mono Ioc_subset_Icc_self Subset.rfl)
  exact ContinuousOn.mono h (prod_mono Icc_subset_Ici_self Subset.rfl)

lemma Regular.measurable (h : Regular F) :
    AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod skyMeasure) := by
  rw [← Measure.restrict_univ (μ := skyMeasure), Measure.prod_restrict]
  exact (ContinuousOn.mono h (prod_mono Ioi_subset_Ici_self Subset.rfl)).aestronglyMeasurable
    (measurableSet_Ioi.prod MeasurableSet.univ)

def mean (F : ℝ → Sph → ℝ) (t : ℝ) := ∫ x, F t x ∂skyMeasure

def Accumulates (F G : ℝ → Sph → ℝ) :=
  ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun s => F s x) (G t x) t

lemma increment (hF : Regular F) (hG : Regular G) (h : Accumulates F G)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0:ℝ)..t, mean G r) = mean F t - mean F 0 := by
  rw [intervalIntegral.integral_of_le ht]
  unfold mean
  rw [integral_integral_swap (hG.finite t),
    ← integral_sub (hF.integrable ht) (hF.integrable le_rfl)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le ht]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((hF.line x).mono Icc_subset_Ici_self) (fun s hs => h s hs.1 x) ?_
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  exact (hG.line x).mono Icc_subset_Ici_self

variable {L : ℝ}

theorem integrated (hF : Regular F) (hG : Regular G) (hC : Regular C)
    (h : Accumulates F G) (hm : ∀ t, 0 < t → mean G t = mean C t)
    (hn : ∀ t, 0 < t → ∀ x, 0 ≤ C t x)
    (hL : Tendsto (mean F) atTop (𝓝 L)) :
    IntegrableOn (mean C) (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), mean C r) = L - mean F 0 := by
  have hl : Tendsto (fun t => ∫ r in (0:ℝ)..t, mean C r) atTop (𝓝 (L - mean F 0)) := by
    refine (hL.sub_const _).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← increment hF hG h ht, intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr => hm r hr.1
  suffices hi : IntegrableOn (mean C) (Ioi 0) from
    ⟨hi,tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id) hl⟩
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (L - mean F 0) 0
    (fun t => (hC.finite t).integral_prod_left) tendsto_id (hl.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  exact (Real.norm_of_nonneg (integral_nonneg (hn _ hr.1))).symm

def accumulated (C : ℝ → Sph → ℝ) (x : Sph) := ∫ r in Ioi (0:ℝ), C r x

theorem complete (hF : Regular F) (hG : Regular G) (hC : Regular C)
    (h : Accumulates F G) (hm : ∀ t, 0 < t → mean G t = mean C t)
    (hn : ∀ t, 0 < t → ∀ x, 0 ≤ C t x)
    (hL : Tendsto (mean F) atTop (𝓝 L)) :
    (∀ᵐ x ∂skyMeasure, IntegrableOn (fun r => C r x) (Ioi 0)) ∧
      Avg (accumulated C) (L - mean F 0) := by
  obtain ⟨hi,he⟩ := integrated hF hG hC h hm hn hL
  have hc : Integrable (Function.uncurry C) ((volume.restrict (Ioi 0)).prod skyMeasure) := by
    refine (integrable_prod_iff hC.measurable).mpr ⟨?_,Integrable.congr hi ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hC.integrable ht.le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integral_congr_ae (Eventually.of_forall fun x => (Real.norm_of_nonneg (hn t ht x)).symm)
  refine ⟨hc.prod_left_ae,hc.integral_prod_right,?_⟩
  rw [← he]
  exact (integral_integral_swap hc).symm

end Balance

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
