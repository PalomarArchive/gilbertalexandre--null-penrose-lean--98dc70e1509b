module

public import NullPenrose.Uniformization.SobolevExponent

/-!
# Conjugate-power bounds for the spherical Green kernel

For `q = p/(p-1) < 2`, the cap integral of a pole is of order
`R^(2-q)`. Outside the cap the oscillation of the pole has one
additional inverse power of the chord distance. Together these
give the Morrey rate `1-2/p` at the level of actual integrals.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon

variable (p : Index)

def near (x : Sph) (R : ℝ) (y : Sph) : ℝ :=
  indicator (Iic R) (fun ρ => (ρ⁻¹) ^ q p) (dist y x)

def far (x : Sph) (R : ℝ) (y : Sph) : ℝ :=
  indicator (Ioi R) (fun ρ => ρ ^ (-(2 * q p))) (dist y x)

lemma near_nonneg (x : Sph) (R : ℝ) (y : Sph) : 0 ≤ near p x R y := by
  unfold near Set.indicator
  split <;> positivity

lemma far_nonneg (x : Sph) (R : ℝ) (y : Sph) : 0 ≤ far p x R y := by
  unfold far Set.indicator
  split <;> positivity

lemma near_eq (x : Sph) (R : ℝ) (y : Sph) (h : dist y x ≤ R) :
    near p x R y = (dist y x)⁻¹ ^ q p :=
  Set.indicator_of_mem (show dist y x ∈ Iic R from h) _

lemma far_eq (x : Sph) (R : ℝ) (y : Sph) (h : R < dist y x) :
    far p x R y = dist y x ^ (-(2 * q p)) :=
  Set.indicator_of_mem (show dist y x ∈ Ioi R from h) _

lemma cap_power {R : ℝ} (hR : 0 ≤ R) (x : Sph) :
    Integrable (near p x R) skyMeasure ∧
    (∫ y, near p x R y ∂skyMeasure) ≤ R ^ (beta p).val / (2 * (beta p).val) := by
  have he (y : Sph) : near p x R y = indicator (Iic R)
      (fun ρ => ρ ^ (beta p).val / ρ ^ 2) ‖(y:Fit.E3) - x‖ := by
    rw [near, ← chord]
    by_cases hmem : dist y x ∈ Iic R
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]
      rcases dist_nonneg (x := y) (y := x) |>.eq_or_lt with h | h
      · rw [← h, inv_zero, Real.zero_rpow (q_pos p).ne', zero_pow (by decide), div_zero]
      · change (dist y x)⁻¹ ^ q p = dist y x ^ (2 - q p) / _
        rw [Real.inv_rpow dist_nonneg, Real.rpow_sub h, Real.rpow_two]
        have hq := Real.rpow_pos_of_pos h (q p)
        field_simp
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
  rw [funext he]
  exact Power.cap (beta p) x hR

lemma exterior_power {R : ℝ} (hR : 0 < R) (hR' : R ≤ 2) (x : Sph) :
    Integrable (far p x R) skyMeasure ∧
    (∫ y, far p x R y ∂skyMeasure) ≤ R ^ (2 - 2 * q p) / (2 * (2 * q p - 2)) := by
  have hq := q_gt_one p
  have hc : ContinuousOn (fun ρ : ℝ => ρ ^ (1 - 2 * q p)) (Icc R 2) := by
    intro ρ hρ
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (hR.trans_le hρ.1).ne')).continuousWithinAt
  obtain ⟨hi, hb⟩ := integral_far_le x hR.le hR'
    (k := fun ρ => ρ ^ (-(2 * q p))) (m := fun ρ => ρ ^ (1 - 2 * q p))
    (by fun_prop) (fun ρ hρ => by positivity) (fun ρ hρ => by
      have h := hR.trans hρ.1
      rw [Real.rpow_sub h, Real.rpow_one, Real.rpow_neg h.le, div_eq_mul_inv])
    ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  simp only [far, chord]
  refine ⟨hi, hb.trans ?_⟩
  rw [integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le hR']; exact fun h => hR.not_ge h.1⟩),
    show 1 - 2 * q p + 1 = 2 - 2 * q p by ring]
  have hd : 0 < 2 * q p - 2 := by linarith
  rw [show 2 - 2 * q p = -(2 * q p - 2) by ring, div_neg]
  field_simp
  rw [neg_sub]
  exact sub_le_self _ (by positivity)

lemma majorize {u v : Sph → ℝ} (hm : Measurable u) (h₀ : ∀ y, 0 ≤ u y)
    (hi : Integrable v skyMeasure) (h : ∀ y, u y ≤ v y) :
    Integrable u skyMeasure ∧ (∫ y, u y ∂skyMeasure) ≤ ∫ y, v y ∂skyMeasure := by
  have hu := hi.mono' hm.aestronglyMeasurable
    (.of_forall fun y => (Real.norm_of_nonneg (h₀ y)).le.trans (h y))
  exact ⟨hu, integral_mono hu hi h⟩

lemma pole_meas (x : Sph) : Measurable (fun y : Sph => gK y x) :=
  measurable_gK_prod.comp (f := fun y : Sph => ((y:Fit.E3), (x:Fit.E3)))
    (continuous_subtype_val.prodMk continuous_const).measurable

lemma field_meas (x : Sph) : Measurable (fun y : Sph => gK x y) :=
  measurable_gK_prod.comp (f := fun y : Sph => ((x:Fit.E3), (y:Fit.E3)))
    (continuous_const.prodMk continuous_subtype_val).measurable

def fieldCost : ℝ := 2 ^ q p * (2 ^ (beta p).val / (2 * (beta p).val))

lemma fieldCost_pos : 0 < fieldCost p := by
  have := exponent_pos (beta p)
  unfold fieldCost
  positivity

theorem field_power (x : Sph) :
    Integrable (fun y : Sph => ‖gK x y‖ ^ q p) skyMeasure ∧
    (∫ y : Sph, ‖gK x y‖ ^ q p ∂skyMeasure) ≤ fieldCost p := by
  obtain ⟨hi, hb⟩ := cap_power p (by norm_num : (0:ℝ) ≤ 2) x
  have hm : Measurable (fun y : Sph => ‖gK x y‖ ^ q p) := by
    have := field_meas x
    fun_prop
  have he (y : Sph) : ‖gK x y‖ ^ q p ≤ 2 ^ q p * near p x 2 y := by
    rw [near_eq p x 2 y (diameter y x), ← Real.mul_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow (norm_nonneg _) ((norm_gK_le x y).trans_eq ?_) (q_pos p).le
    rw [chord, norm_sub_rev, div_eq_mul_inv]
  obtain ⟨hi', hb'⟩ := majorize hm (fun _ => by positivity) (hi.const_mul _) he
  rw [integral_const_mul] at hb'
  exact ⟨hi', hb'.trans (mul_le_mul_of_nonneg_left hb (by positivity))⟩

/-- Absolute majorant for the change in the pole of the kernel. -/
def difference (x z y : Sph) : ℝ :=
  4 ^ q p * (near p x (3 * dist x z) y + near p z (3 * dist x z) y +
    dist x z ^ q p * far p x (dist x z) y)

lemma difference_near {x z y : Sph} (h : dist y x ≤ 2 * dist x z) :
    ‖gK y x - gK y z‖ ^ q p ≤ difference p x z y := by
  have h₁ : dist y x ≤ 3 * dist x z := by linarith [dist_nonneg (x := x) (y := z)]
  have h₂ : dist y z ≤ 3 * dist x z := by linarith [dist_triangle y x z]
  unfold difference
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (Real.rpow_nonneg dist_nonneg _) (far_nonneg _ _ _ _))) (by positivity))
  rw [near_eq p _ _ _ h₁, near_eq p _ _ _ h₂]
  have hnorm : ‖gK y x - gK y z‖ ≤ 2 * (dist y x)⁻¹ + 2 * (dist y z)⁻¹ := by
    rw [chord, chord, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact (norm_sub_le _ _).trans (add_le_add (norm_gK_le y x) (norm_gK_le y z))
  rcases le_total (dist y x)⁻¹ (dist y z)⁻¹ with ht | ht
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity))
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) (by linarith) (q_pos p).le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity))
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) (by linarith) (q_pos p).le

lemma difference_bound (x z y : Sph) :
    ‖gK y x - gK y z‖ ^ q p ≤ difference p x z y := by
  rcases le_or_gt (dist y x) (2 * dist x z) with h | h
  · exact difference_near p h
  refine (Real.rpow_le_rpow (norm_nonneg _) (green_pole h) (q_pos p).le).trans ?_
  unfold difference
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (add_nonneg (near_nonneg _ _ _ _) (near_nonneg _ _ _ _)))
      (by positivity))
  rw [far_eq p _ _ _ (by linarith [dist_nonneg (x := x) (y := z)]),
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) dist_nonneg,
    Real.rpow_neg dist_nonneg, Real.rpow_mul dist_nonneg, Real.rpow_two]
  exact le_of_eq (by ring)

def poleCost : ℝ :=
  4 ^ q p * (2 * (3 ^ (beta p).val / (2 * (beta p).val)) + 1 / (2 * (2 * q p - 2)))

lemma poleCost_pos : 0 < poleCost p := by
  have := exponent_pos (beta p)
  have h : 0 < 2 * q p - 2 := by linarith [q_gt_one p]
  unfold poleCost
  positivity

lemma integral_difference {x z : Sph} (h : 0 < dist x z) :
    Integrable (difference p x z) skyMeasure ∧
      (∫ y, difference p x z y ∂skyMeasure) ≤ poleCost p * dist x z ^ (beta p).val := by
  obtain ⟨h₁, h₁'⟩ := cap_power p (by positivity : 0 ≤ 3 * dist x z) x
  obtain ⟨h₂, h₂'⟩ := cap_power p (by positivity : 0 ≤ 3 * dist x z) z
  obtain ⟨h₃, h₃'⟩ := exterior_power p h (diameter x z) x
  refine ⟨((h₁.add h₂).add (h₃.const_mul _)).const_mul _, ?_⟩
  unfold difference
  rw [integral_const_mul, integral_add (show Integrable
    (fun y => near p x (3 * dist x z) y + near p z (3 * dist x z) y) skyMeasure from h₁.add h₂)
    (h₃.const_mul _), integral_add h₁ h₂, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h₁' h₂') (mul_le_mul_of_nonneg_left h₃'
      (by positivity : 0 ≤ dist x z ^ q p))) (by positivity : (0:ℝ) ≤ 4 ^ q p)).trans_eq ?_
  unfold poleCost
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) h.le, ← mul_div_assoc (dist x z ^ q p),
    ← Real.rpow_add h, show q p + (2 - 2 * q p) = (beta p).val by change _ = 2 - q p; ring]
  ring

theorem pole_power (x z : Sph) :
    Integrable (fun y : Sph => ‖gK y x - gK y z‖ ^ q p) skyMeasure ∧
      (∫ y : Sph, ‖gK y x - gK y z‖ ^ q p ∂skyMeasure) ≤
        poleCost p * dist x z ^ (beta p).val := by
  rcases eq_or_ne x z with rfl | h
  · simp only [sub_self, norm_zero, Real.zero_rpow (q_pos p).ne', dist_self,
      Real.zero_rpow (exponent_pos (beta p)).ne', integral_zero, mul_zero, le_refl, and_true]
    exact integrable_zero _ _ _
  obtain ⟨hi, hb⟩ := integral_difference p (dist_pos.mpr h)
  have hm : Measurable (fun y : Sph => ‖gK y x - gK y z‖ ^ q p) :=
    ((pole_meas x).sub (pole_meas z)).norm.pow_const _
  obtain ⟨hi', hb'⟩ := majorize hm (fun _ => by positivity) hi (difference_bound p x z)
  exact ⟨hi', hb'.trans hb⟩

lemma pole_symm (x y : Sph) : ‖gK y x‖ = ‖gK x y‖ := by
  by_cases he : (x:Fit.E3) = y
  · rw [he]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_gK_sq y x (Ne.symm he), norm_gK_sq x y he, norm_sub_rev]

lemma pole_int (x : Sph) : Integrable (fun y : Sph => gK y x) skyMeasure :=
  (integrable_gK x).mono (pole_meas x).aestronglyMeasurable (.of_forall fun y => (pole_symm x y).le)

/-- Green fields of continuous `Lᵖ` data obey a uniform norm estimate. -/
lemma green_bound (f : SF) :
    ‖greenOp f‖ ≤ fieldCost p ^ (1/q p) * ‖includeC p f‖ := by
  have hq := q_pos p
  have hc := fieldCost_pos p
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  obtain ⟨hi, hb⟩ := field_power p x
  rw [greenOp_apply, mul_comm]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  refine (pairing p f (field_meas x).norm.aestronglyMeasurable (fun _ => norm_nonneg _) hi).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    hb (by positivity)) (norm_nonneg _)

end

end NullPenrose.Uniformization.Sobolev
