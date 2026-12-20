module

public import NullPenrose.Uniformization.BondiEnergy

/-!
# Hardy inequalities for the luminosity equations

The metric tail and the zero-initial-data outgoing solution have
squared operator bounds four and four ninths. A finite first moment
instead gives absolute integrability of the outgoing solution.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


variable {a x : ℝ} {G : ℝ → ℝ}

private theorem radial_square {K : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {C : ℝ}
    (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a))
    (hC : 0 < C) (hk : Measurable (Function.uncurry K))
    (hpos : ∀ t : ℝ, 0 < t → ∀ r, 0 ≤ K r t)
    (hrow : ∀ r : ℝ, a < r → IntegrableOn (fun t => K r t * schurWeight t) (Ioi a) ∧
      (∫ t in Ioi a, K r t * schurWeight t) ≤ C * schurWeight r)
    (hcol : ∀ t : ℝ, a < t → IntegrableOn (fun r => K r t * schurWeight r) (Ioi a) ∧
      (∫ r in Ioi a, K r t * schurWeight r) ≤ C * schurWeight t)
    (he : ∀ r : ℝ, a < r → (∫ t in Ioi a, K r t * (t * G t)) = T r) :
    IntegrableOn (fun r => T r ^ 2) (Ioi a) ∧
    (∫ r in Ioi a, T r ^ 2) ≤ C ^ 2 * ∫ t in Ioi a, t ^ 2 * G t ^ 2 := by
  have hs := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := a))
  have hw := hs.mono fun _ ht => weight_pos (ha.trans ht)
  obtain ⟨_,ht,hb⟩ := kernel_two hC hk weight_measurable hw
    (hs.mono fun r hr => ⟨hs.mono fun t ht => hpos t (ha.trans ht) r, hrow r hr⟩)
    (hs.mono fun t ht => ⟨Eventually.of_forall (hpos t (ha.trans ht)), hcol t ht⟩)
    (weighted_measurable ha hn hi) (by simpa only [mul_pow, IntegrableOn] using hi)
  have he' : EqOn (fun r => (∫ t in Ioi a, K r t * (t * G t)) ^ 2)
      (fun r => T r ^ 2) (Ioi a) := fun r hr => congrArg (· ^ 2) (he r hr)
  refine ⟨IntegrableOn.congr_fun ht he' measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he']
  simpa only [mul_pow] using hb

/-- The integrated metric error obeys the sharp tail estimate. -/
theorem tail_energy (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a)) :
    IntegrableOn (fun r => tail G r ^ 2) (Ioi a) ∧
    (∫ r in Ioi a, tail G r ^ 2) ≤ 4 * ∫ t in Ioi a, t ^ 2 * G t ^ 2 := by
  have h := radial_square (T := tail G) ha hn hi two_pos tail_measurable
    (fun _ => tail_nonneg) (fun _ => tail_row ha) (fun _ => tail_column ha)
    (fun _ hr => (tail_kernel_identity ha (energy_integrable ha hn hi) hr).2)
  norm_num at h
  exact h

/-- The source controlled in weighted square norm has outgoing solution
with squared bound four ninths. -/
theorem outgoing_energy (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a)) :
    IntegrableOn (fun r => outgoing a G r ^ 2) (Ioi a) ∧
    (∫ r in Ioi a, outgoing a G r ^ 2) ≤ 4/9 * ∫ t in Ioi a, t ^ 2 * G t ^ 2 := by
  have h := radial_square (T := outgoing a G) ha hn hi (by norm_num : (0:ℝ) < 2/3)
    head_measurable (fun _ => head_nonneg) (fun _ => head_row ha) (fun _ => head_column ha)
    (fun _ hr => (head_kernel_identity ha (energy_integrable ha hn hi) hr).2)
  norm_num at h
  exact h

/-- The projected source controlled in weighted first moment has outgoing
solution integrable in the radial parameter. -/
theorem outgoing_one (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t * G t) (Ioi a)) :
    IntegrableOn (outgoing a G) (Ioi a) ∧
    (∫ r in Ioi a, outgoing a G r) ≤ ∫ t in Ioi a, t * G t := by
  have hs := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := a))
  obtain ⟨_,hout,hb⟩ := kernel_one head_measurable (C := 1)
    (hs.mono fun t ht => ⟨Eventually.of_forall (head_nonneg (ha.trans ht)),
      (head_column_one ha ht).1, (head_column_one ha ht).2.le⟩)
    hi (hs.mono fun t ht => mul_nonneg (ha.trans ht).le (hn t ht))
  have he : EqOn (fun r => ∫ t in Ioi a, headKernel r t * (t * G t)) (outgoing a G) (Ioi a) :=
    fun _ hr => (head_kernel_identity ha (integrable_of_first_moment ha hi) hr).2
  refine ⟨IntegrableOn.congr_fun hout he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he]
  rwa [one_mul] at hb

end NullPenrose.Uniformization.Bondi
