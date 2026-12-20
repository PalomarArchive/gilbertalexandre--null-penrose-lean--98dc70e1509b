module

public import NullPenrose.Uniformization.BondiFirstMoment

/-!
# Square-integrable sources and their primitives

Control on bounded intervals comes from Cauchy–Schwarz. Splitting
at a fixed large radius then gives sub-square-root growth.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


variable {a x : ℝ} {G : ℝ → ℝ}

variable {f g : ℝ → ℝ}

/-- A mixed term controlled by two square integrals. -/
lemma integrable_mul_sq (hf : AEStronglyMeasurable f (volume.restrict (Ioi a)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi a)))
    (hf' : IntegrableOn (fun t => f t ^ 2) (Ioi a))
    (hg' : IntegrableOn (fun t => g t ^ 2) (Ioi a)) :
    IntegrableOn (fun t => f t * g t) (Ioi a) := by
  refine Integrable.mono' (hf'.add hg') (hf.mul hg) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
  constructor <;> nlinarith [sq_nonneg (f t + g t), sq_nonneg (f t - g t)]

lemma integrable_sq_add (hf : AEStronglyMeasurable f (volume.restrict (Ioi a)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi a)))
    (hf' : IntegrableOn (fun t => f t ^ 2) (Ioi a))
    (hg' : IntegrableOn (fun t => g t ^ 2) (Ioi a)) :
    IntegrableOn (fun t => (f t + g t) ^ 2) (Ioi a) := by
  refine Integrable.mono' ((hf'.add hg').const_mul (2 : ℝ)) ((hf.add hg).pow 2)
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (f t - g t)]

/-- A uniform Cauchy–Schwarz estimate on all end intervals. -/
lemma primitive_bound (ha : 0 < a) (hx : a < x)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi a)))
    (hi : IntegrableOn (fun t => f t ^ 2) (Ioi a)) :
    IntegrableOn f (Ioc a x) ∧
      (∫ t in Ioc a x, f t) ^ 2 ≤ x * ∫ t in Ioi a, f t ^ 2 := by
  have hx' := ha.trans hx
  have hu : (∫ _t in Ioc a x, (1 : ℝ)) ≤ x := by
    rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hx.le),
      smul_eq_mul, mul_one]
    exact sub_le_self x ha.le
  obtain ⟨h₁,h₂⟩ := square_integral_le hx' (integrableOn_const (C := (1 : ℝ))
    (s := Ioc a x) (by simp [Real.volume_Ioc]))
    (hm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
    ((hi.mono_set Ioc_subset_Ioi_self).const_mul x)
    (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ => mul_nonneg hx'.le (sq_nonneg _)) hu
    (Eventually.of_forall fun _ => by simp)
  rw [integral_const_mul] at h₂
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ ht => ht.1)) hx'.le)⟩

/-- A fixed compact contribution is negligible after dividing by `√r`.
The tail contribution is controlled by its arbitrarily small energy. -/
theorem primitive_decay (ha : 0 < a)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi a)))
    (hi : IntegrableOn (fun t => f t ^ 2) (Ioi a)) :
    Tendsto (fun r => (∫ t in Ioc a r, f t) / Real.sqrt r) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop a).and
    ((tail_limit hi).eventually (gt_mem_nhds (sq_pos_of_pos he)))).exists
  have hm' := hm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hR.le) le_rfl)
  have hi' := hi.mono_set (Ioi_subset_Ioi hR.le)
  have hsmall : Tendsto (fun r => |∫ t in Ioc a R, f t| / Real.sqrt r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  filter_upwards [eventually_gt_atTop R, hsmall.eventually (gt_mem_nhds he)] with r hr hcompact
  have hr' := (ha.trans hR).trans hr
  have hs := Real.sqrt_pos.mpr hr'
  obtain ⟨h₁,h₂⟩ := primitive_bound (ha.trans hR) hr hm' hi'
  have htail : |∫ t in Ioc R r, f t| / Real.sqrt r < ε/2 := by
    rw [div_lt_iff₀ hs]
    have hlt : (∫ t in Ioc R r, f t) ^ 2 < r * (ε/2) ^ 2 :=
      h₂.trans_lt (mul_lt_mul_of_pos_left hR' hr')
    have hlt' := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hr'.le, Real.sqrt_sq he.le, mul_comm] at hlt'
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hs, ← Ioc_union_Ioc_eq_Ioc hR.le hr.le,
    setIntegral_union (show Disjoint (Ioc a R) (Ioc R r) from
      Set.disjoint_left.mpr fun _ h₀ h₁ => h₁.1.not_ge h₀.2)
      measurableSet_Ioc (primitive_bound ha hR hm hi).1 h₁]
  refine (div_le_div_of_nonneg_right (abs_add_le _ _) hs.le).trans_lt ?_
  rw [add_div]
  exact (add_lt_add hcompact htail).trans_eq (add_halves _)

lemma growth_of_primitive {Z : ℝ → ℝ} {C D : ℝ} (ha : 0 < a)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi a)))
    (hi : IntegrableOn (fun t => f t ^ 2) (Ioi a))
    (h : ∀ᶠ r in atTop, |Z r| ≤ C + D * ∫ t in Ioc a r, f t) :
    Tendsto (fun r => Z r / Real.sqrt r) atTop (𝓝 0) := by
  have hc : Tendsto (fun r => C / Real.sqrt r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hlim := hc.add ((primitive_decay ha hm hi).const_mul D)
  rw [mul_zero, add_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [h] with r hr
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hr (Real.sqrt_nonneg _)

end NullPenrose.Uniformization.Bondi
