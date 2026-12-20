module

public import NullPenrose.Uniformization.BondiConnection
public import NullPenrose.Uniformization.BondiAbsorption

/-!
# Radial estimates for the connection sources

The matter cone gives a first moment for the mixed current. For the
translation modes of the shear divergence, the first moment follows
from the two square estimates on the angular metric.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


variable {a C : ℝ} {G H j e K J : ℝ → ℝ}

/-- Estimates on a single cross-section, to be used together with the
weighted energy hypothesis of the luminosity theorem. -/
structure SourceBounds (a C : ℝ) (G j e K J : ℝ → ℝ) : Prop where
  positive : 0 < C
  flux : ∀ t ∈ Ioi a, 0 ≤ j t
  incoming : ∀ t ∈ Ioi a, 0 ≤ e t
  nonaffinity : ∀ t ∈ Ioi a, 0 ≤ K t
  mixed : ∀ t ∈ Ioi a, 0 ≤ J t
  measurableK : AEStronglyMeasurable K (volume.restrict (Ioi a))
  measurableJ : AEStronglyMeasurable J (volume.restrict (Ioi a))
  kappa : ∀ t ∈ Ioi a, K t ≤ C * t * (G t ^ 2 + j t)
  current : ∀ t ∈ Ioi a, J t ≤ C * t * (Real.sqrt (j t) * Real.sqrt (e t))

theorem SourceBounds.first (h : SourceBounds a C G j e K J) (ha : 0 < a)
    (hG : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a))
    (hj : IntegrableOn (fun t => t ^ 2 * j t) (Ioi a))
    (he : IntegrableOn (fun t => t ^ 2 * e t) (Ioi a)) :
    IntegrableOn (fun t => t * K t) (Ioi a) ∧
    IntegrableOn (fun t => t * J t) (Ioi a) := by
  have hm : Measurable (fun t : ℝ => t) := measurable_id
  constructor
  · refine Integrable.mono' ((hG.add hj).const_mul C)
      (hm.aestronglyMeasurable.mul h.measurableK) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := (ha.trans ht).le
    rw [Real.norm_of_nonneg (mul_nonneg ht' (h.nonaffinity t ht)), Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (h.kappa t ht) ht').trans_eq (by ring)
  refine Integrable.mono' ((hj.add he).const_mul C)
    (hm.aestronglyMeasurable.mul h.measurableJ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := (ha.trans ht).le
  have hs : Real.sqrt (j t) * Real.sqrt (e t) ≤ j t + e t := by
    nlinarith [Real.sq_sqrt (h.flux t ht), Real.sq_sqrt (h.incoming t ht),
      sq_nonneg (Real.sqrt (j t) - Real.sqrt (e t))]
  rw [Real.norm_of_nonneg (mul_nonneg ht' (h.mixed t ht)), Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left ((h.current t ht).trans
    (mul_le_mul_of_nonneg_left hs (mul_nonneg h.positive.le ht'))) ht').trans_eq ?_
  ring

lemma metric_first (hm : AEStronglyMeasurable H (volume.restrict (Ioi a)))
    (hg : AEStronglyMeasurable G (volume.restrict (Ioi a)))
    (hH : IntegrableOn (fun t => H t ^ 2) (Ioi a))
    (hG : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a)) :
    IntegrableOn (fun t => t * (H t * G t)) (Ioi a) := by
  have hG' : IntegrableOn (fun t => (t * G t) ^ 2) (Ioi a) := by
    simpa only [mul_pow] using hG
  have h := integrable_mul_sq hm (measurable_id.aestronglyMeasurable.mul hg) hH hG'
  exact h.congr_fun (fun _ _ => by dsimp; ring) measurableSet_Ioi

variable {Y V : Type*}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {w dS dk Jm : ℝ → Y} {P : Y →L[ℝ] V}

/-- Angular estimates for the two derivative terms in the connection
equation. The projection of the shear divergence gains one metric
factor by cancellation of the leading Hessian. -/
structure ConnectionBounds (a C : ℝ) (G H K : ℝ → ℝ) (P : Y →L[ℝ] V)
    (dS dk : ℝ → Y) : Prop where
  divergence : ∀ t ∈ Ioi a, ‖dS t‖ ≤ C * G t
  gradient : ∀ t ∈ Ioi a, ‖dk t‖ ≤ C * K t
  projected : ∀ t ∈ Ioi a, ‖P (dS t)‖ ≤ C * (H t * G t)

/-- The unweighted source in the second luminosity equation. -/
def connectionRhs (dS dk Jm : ℝ → Y) (r : ℝ) := -dS r + (dk r + Jm r)

omit [CompleteSpace Y] [CompleteSpace V] in
lemma ConnectionBounds.rhs (h : ConnectionBounds a C G H K P dS dk)
    (Jm : ℝ → Y) {t : ℝ} (ht : t ∈ Ioi a) :
    ‖connectionRhs dS dk Jm t‖ ≤ C * G t + (C * K t + ‖Jm t‖) ∧
    ‖P (connectionRhs dS dk Jm t)‖ ≤
      C * (H t * G t) + ‖P‖ * (C * K t + ‖Jm t‖) := by
  have h₀ := (norm_add_le (dk t) (Jm t)).trans (add_le_add_left (h.gradient t ht) _)
  unfold connectionRhs
  constructor
  · exact (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le (h.divergence t ht)) h₀)
  rw [map_add, map_neg]
  exact (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le (h.projected t ht))
    ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))))

/-- Both connection estimates from the same evolving one-form and
its actual linear projection. -/
theorem connection_rates (ha : 0 < a) (hC : 0 < C)
    (hc : ContinuousOn w (Ici a))
    (hd : ∀ r ∈ Ioi a, HasDerivAt (fun t => t ^ 2 • w t)
      (r ^ 2 • connectionRhs dS dk Jm r) r)
    (hm : AEStronglyMeasurable (connectionRhs dS dk Jm) (volume.restrict (Ioi a)))
    (hG : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hg : AEStronglyMeasurable G (volume.restrict (Ioi a)))
    (hh : AEStronglyMeasurable H (volume.restrict (Ioi a)))
    (hGi : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a))
    (hHi : IntegrableOn (fun t => H t ^ 2) (Ioi a))
    (hK : ∀ t ∈ Ioi a, 0 ≤ K t)
    (hKi : IntegrableOn (fun t => t * K t) (Ioi a))
    (hJi : IntegrableOn (fun t => t * ‖Jm t‖) (Ioi a))
    (hb : ConnectionBounds a C G H K P dS dk) :
    IntegrableOn (fun r => ‖w r‖ ^ 2) (Ioi a) ∧
    Tendsto (fun r => Real.sqrt r * ‖w r‖) atTop (𝓝 0) ∧
    IntegrableOn (fun r => ‖P (w r)‖) (Ioi a) ∧
    Tendsto (fun r => r * ‖P (w r)‖) atTop (𝓝 0) := by
  let L (t : ℝ) := C * K t + ‖Jm t‖
  have hLi : IntegrableOn (fun t => t * L t) (Ioi a) := by
    refine IntegrableOn.congr_fun ((hKi.const_mul C).add hJi) ?_ measurableSet_Ioi
    intro t _
    simp only [L, Pi.add_apply]
    ring
  have hGi' : IntegrableOn (fun t => t ^ 2 * (C * G t) ^ 2) (Ioi a) := by
    exact IntegrableOn.congr_fun (hGi.const_mul (C ^ 2)) (fun _ _ => by ring) measurableSet_Ioi
  have hf := full_connection ha hc hd hm (fun t ht => mul_nonneg hC.le (hG t ht)) hGi'
    (fun t ht => add_nonneg (mul_nonneg hC.le (hK t ht)) (norm_nonneg _)) hLi
    (fun _ ht => (hb.rhs Jm ht).1)
  have hp : IntegrableOn (fun t => t * (C * (H t * G t) + ‖P‖ * L t)) (Ioi a) := by
    refine IntegrableOn.congr_fun (((metric_first hh hg hHi hGi).const_mul C).add
      (hLi.const_mul ‖P‖)) ?_ measurableSet_Ioi
    intro t _
    simp only [Pi.add_apply]
    ring
  have hpd : ∀ r ∈ Ioi a, HasDerivAt (fun t => t ^ 2 • P (w t))
      (r ^ 2 • P (connectionRhs dS dk Jm r)) r := by
    intro r hr
    simpa only [Function.comp_def, map_smul] using P.hasFDerivAt.comp_hasDerivAt r (hd r hr)
  exact ⟨hf.1, hf.2, projected_connection (u := fun t => P (w t))
    (du := fun t => P (connectionRhs dS dk Jm t)) ha (P.continuous.comp_continuousOn hc)
    hpd (P.continuous.comp_aestronglyMeasurable hm) hp (fun _ ht => (hb.rhs Jm ht).2)⟩

end NullPenrose.Uniformization.Bondi
