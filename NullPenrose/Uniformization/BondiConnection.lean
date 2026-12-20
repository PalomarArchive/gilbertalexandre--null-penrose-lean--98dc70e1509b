module

public import NullPenrose.Uniformization.BondiODE

/-!
# The nonaffine connection equation

The initial value contributes a multiple of the inverse square radius.
Weighted first moments control the projected source. Combining the
first and second weighted estimates controls the full connection.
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

/-- A source majorant for the derivative of `r²u`. -/
theorem connection_estimate (ha : 0 < a)
    (hc : ContinuousOn u (Ici a))
    (hd : ∀ r ∈ Ioi a, HasDerivAt (fun t => t ^ 2 • u t) (r ^ 2 • du r) r)
    (hm : AEStronglyMeasurable du (volume.restrict (Ioi a)))
    (hi : IntegrableOn G (Ioi a)) (hb : ∀ t ∈ Ioi a, ‖du t‖ ≤ G t)
    {r : ℝ} (hr : a < r) :
    ‖u r‖ ≤ ‖a ^ 2 • u a‖ / r ^ 2 + outgoing a G r := by
  have h : ‖r ^ 2 • u r‖ ≤ ‖a ^ 2 • u a‖ + ∫ t in Ioc a r, t ^ 2 * G t := by
    exact derivative_increment (a := a) (R := a) (r := r) le_rfl hr.le
      ((continuousOn_id.pow 2).smul hc) hd
      ((measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable.smul hm)
      (outgoing_integrable ha hi r) (fun t ht => by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hb t ht.1) (sq_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r)] at h
  rw [outgoing_apply (ha.trans hr), ← add_div, le_div_iff₀' (sq_pos_of_pos (ha.trans hr))]
  exact h

lemma outgoing_add {F : ℝ → ℝ} (ha : 0 < a) (hi : IntegrableOn G (Ioi a))
    (hF : IntegrableOn F (Ioi a)) {r : ℝ} (hr : a < r) :
    outgoing a (fun t => G t + F t) r = outgoing a G r + outgoing a F r := by
  simp only [outgoing_apply (ha.trans hr), mul_add]
  rw [integral_add (outgoing_integrable ha hi r) (outgoing_integrable ha hF r), add_div]

lemma outgoing_first_bound (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t * G t) (Ioi a)) {r : ℝ} (hr : a < r) :
    outgoing a G r ≤ (∫ t in Ioi a, t * G t) / r := by
  have hr' := ha.trans hr
  have h₁ : (∫ t in Ioc a r, t ^ 2 * G t) ≤ ∫ t in Ioc a r, r * (t * G t) := by
    apply setIntegral_mono_on (outgoing_integrable ha (integrable_of_first_moment ha hi) r)
      ((hi.mono_set Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc
    intro t ht
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (ha.trans ht.1).le (hn t ht.1))
  have h₂ : (∫ t in Ioc a r, t * G t) ≤ ∫ t in Ioi a, t * G t :=
    setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht => mul_nonneg (ha.trans ht).le (hn t ht)) (Eventually.of_forall fun _ ht => ht.1)
  rw [integral_const_mul] at h₁
  rw [outgoing_apply hr']
  exact (div_le_div_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left h₂ hr'.le))
    (sq_nonneg r)).trans_eq (by field_simp)

/-- The first three connection moments are integrable with `r v → 0`
when the projected right hand side has a weighted first moment. -/
theorem projected_connection (ha : 0 < a)
    (hc : ContinuousOn u (Ici a))
    (hd : ∀ r ∈ Ioi a, HasDerivAt (fun t => t ^ 2 • u t) (r ^ 2 • du r) r)
    (hm : AEStronglyMeasurable du (volume.restrict (Ioi a)))
    (hi : IntegrableOn (fun t => t * G t) (Ioi a))
    (hb : ∀ t ∈ Ioi a, ‖du t‖ ≤ G t) :
    IntegrableOn (fun r => ‖u r‖) (Ioi a) ∧
    Tendsto (fun r => r * ‖u r‖) atTop (𝓝 0) := by
  let C := ‖a ^ 2 • u a‖
  have hn : ∀ t ∈ Ioi a, 0 ≤ G t := fun t ht => (norm_nonneg _).trans (hb t ht)
  have h := fun {r : ℝ} (hr : a < r) =>
    connection_estimate ha hc hd hm (integrable_of_first_moment ha hi) hb hr
  have hC : IntegrableOn (fun r => C / r ^ 2) (Ioi a) := by
    simpa only [mul_one_div, Nat.zero_add, IntegrableOn] using
      (NullPenrose.Schwarzschild.integral_Ioi_inv_pow 0 ha).1.const_mul C
  constructor
  · refine Integrable.mono' (hC.add (outgoing_one ha hn hi).1)
      ((hc.norm.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (norm_norm _).trans_le (h hr)
  have hlim : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim' := hlim.add (outgoing_one_decay ha hn hi)
  rw [add_zero] at hlim'
  refine squeeze_zero' ?_ ?_ hlim'
  · filter_upwards [eventually_gt_atTop a] with r hr
    exact mul_nonneg (ha.trans hr).le (norm_nonneg _)
  filter_upwards [eventually_gt_atTop a] with r hr
  have hr' := ha.trans hr
  refine (mul_le_mul_of_nonneg_left (h hr) hr'.le).trans_eq ?_
  change r * (C / r ^ 2 + _) = _
  rw [mul_add, show r * (C / r ^ 2) = C / r by field_simp]

/-- The entire connection has square-integrable norm and decays faster
than the inverse square root of the radius. -/
theorem full_connection {L : ℝ → ℝ} (ha : 0 < a)
    (hc : ContinuousOn u (Ici a))
    (hd : ∀ r ∈ Ioi a, HasDerivAt (fun t => t ^ 2 • u t) (r ^ 2 • du r) r)
    (hm : AEStronglyMeasurable du (volume.restrict (Ioi a)))
    (hG : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hGi : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a))
    (hL : ∀ t ∈ Ioi a, 0 ≤ L t)
    (hLi : IntegrableOn (fun t => t * L t) (Ioi a))
    (hb : ∀ t ∈ Ioi a, ‖du t‖ ≤ G t + L t) :
    IntegrableOn (fun r => ‖u r‖ ^ 2) (Ioi a) ∧
    Tendsto (fun r => Real.sqrt r * ‖u r‖) atTop (𝓝 0) := by
  let C := ‖a ^ 2 • u a‖ / a + ∫ t in Ioi a, t * L t
  have hi := energy_integrable ha hG hGi
  have hj := integrable_of_first_moment ha hLi
  have h (r : ℝ) (hr : a < r) : ‖u r‖ ≤ C / r + outgoing a G r := by
    have hr' := ha.trans hr
    have hh := connection_estimate ha hc hd hm (G := fun t => G t + L t) (hi.add hj) hb hr
    rw [outgoing_add ha hi hj hr] at hh
    have h₁ := outgoing_first_bound ha hL hLi hr
    have h₂ : ‖a ^ 2 • u a‖ / r ^ 2 ≤ ‖a ^ 2 • u a‖ / a / r := by
      rw [sq r, ← div_div]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (norm_nonneg _) ha hr.le) hr'.le
    unfold C
    rw [add_div]
    linarith
  have hC : IntegrableOn (fun r => (C / r) ^ 2) (Ioi a) := by
    simpa only [div_pow, mul_one_div, Nat.zero_add, IntegrableOn] using
      (NullPenrose.Schwarzschild.integral_Ioi_inv_pow 0 ha).1.const_mul (C ^ 2)
  constructor
  · refine Integrable.mono' ((hC.add (outgoing_energy ha hG hGi).1).const_mul (2:ℝ))
      ((((hc.norm.pow 2).mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have hx := pow_le_pow_left₀ (norm_nonneg _) (h r hr) 2
    nlinarith [sq_nonneg (C / r - outgoing a G r)]
  have hlim : Tendsto (fun r => C / Real.sqrt r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hlim' := hlim.add (outgoing_decay ha hG hGi)
  rw [add_zero] at hlim'
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlim'
  filter_upwards [eventually_gt_atTop a] with r hr
  have hr' := ha.trans hr
  have hs := Real.sqrt_pos.mpr hr'
  refine (mul_le_mul_of_nonneg_left (h r hr) hs.le).trans_eq ?_
  rw [mul_add, show Real.sqrt r * (C / r) = C / Real.sqrt r by
    rw [← mul_div_assoc, div_eq_div_iff hr'.ne' hs.ne']
    nlinarith [congrArg (fun t => C * t) (Real.sq_sqrt hr'.le)]]

end NullPenrose.Uniformization.Bondi
