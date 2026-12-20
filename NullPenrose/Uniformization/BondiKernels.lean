module

public import NullPenrose.Uniformization.BondiSchur

/-!
# Radial kernels and their exact constants

The angular derivative energy controls the tail integral and the
weighted outgoing primitive by the same Schur weight `1 / √r`.
The resulting constants are two and two thirds respectively.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

variable {a x : ℝ}

lemma tail_indicator (hx : a < x) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi x)) :
    IntegrableOn (fun y => if x ≤ y then f y else 0) (Ioi a) ∧
    (∫ y in Ioi a, if x ≤ y then f y else 0) = ∫ y in Ioi x, f y := by
  have hs : Ici x ⊆ Ioi a := fun _ hy => hx.trans_le hy
  change Integrable ((Ici x).indicator f) (volume.restrict (Ioi a)) ∧
    (∫ y in Ioi a, (Ici x).indicator f y) = _
  rw [integrable_indicator_iff measurableSet_Ici, setIntegral_indicator measurableSet_Ici,
    inter_eq_right.mpr hs, integral_Ici_eq_integral_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr hs]
  exact ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr hf, rfl⟩

lemma head_indicator {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc a x)) :
    IntegrableOn (fun y => if y ≤ x then f y else 0) (Ioi a) ∧
    (∫ y in Ioi a, if y ≤ x then f y else 0) = ∫ y in Ioc a x, f y := by
  change Integrable ((Iic x).indicator f) (volume.restrict (Ioi a)) ∧
    (∫ y in Ioi a, (Iic x).indicator f y) = _
  rw [integrable_indicator_iff measurableSet_Iic, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic, inter_comm,
    Ioi_inter_Iic]
  exact ⟨hf, rfl⟩

private lemma head_power (ha : 0 < a) (hx : a < x) {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t => t ^ p) (Ioc a x) ∧
    (∫ t in Ioc a x, t ^ p) ≤ x ^ (p + 1) / (p + 1) := by
  have hc : ContinuousOn (fun t : ℝ => t ^ p) (Icc a x) :=
    continuousOn_id.rpow_const fun _ ht => Or.inl (ha.trans_le ht.1).ne'
  refine ⟨hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le hx.le, integral_rpow (Or.inl hp)]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg ha.le _)) (by linarith)

/-- Kernel of the tail operator acting on the energy variable `t G(t)`. -/
def tailKernel (x y : ℝ) := if x ≤ y then y⁻¹ else 0

/-- Kernel of the outgoing primitive acting on the energy variable `t G(t)`. -/
def headKernel (x y : ℝ) := if y ≤ x then y / x ^ 2 else 0

def schurWeight (t : ℝ) := t ^ (-1/2 : ℝ)

lemma tail_measurable : Measurable (Function.uncurry tailKernel) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_snd.inv
    measurable_const

lemma head_measurable : Measurable (Function.uncurry headKernel) :=
  Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (measurable_snd.div (measurable_fst.pow_const (2 : ℕ))) measurable_const

lemma weight_measurable : Measurable schurWeight := measurable_id.pow_const _

lemma weight_pos (hx : 0 < x) : 0 < schurWeight x := Real.rpow_pos_of_pos hx _

lemma tail_nonneg (h : 0 < x) (y : ℝ) : 0 ≤ tailKernel y x := by
  unfold tailKernel
  split <;> positivity

lemma head_nonneg (h : 0 < x) (y : ℝ) : 0 ≤ headKernel y x := by
  unfold headKernel
  split <;> positivity

lemma tail_row (ha : 0 < a) (hx : a < x) :
    IntegrableOn (fun y => tailKernel x y * schurWeight y) (Ioi a) ∧
    (∫ y in Ioi a, tailKernel x y * schurWeight y) ≤ 2 * schurWeight x := by
  have hx' := ha.trans hx
  have he : (fun y => tailKernel x y * schurWeight y) =
      (fun y => if x ≤ y then y ^ (-3/2 : ℝ) else 0) := by
    funext y
    unfold tailKernel schurWeight
    split
    · next h =>
      rw [← Real.rpow_neg_one, ← Real.rpow_add (hx'.trans_le h)]
      norm_num
    · rw [zero_mul]
  obtain ⟨hi,heq⟩ := tail_indicator hx (integrableOn_Ioi_rpow_of_lt
    (show (-3/2 : ℝ) < -1 by norm_num) hx')
  rw [he, heq, integral_Ioi_rpow_of_lt (by norm_num) hx']
  refine ⟨hi, le_of_eq ?_⟩
  unfold schurWeight
  norm_num
  ring

lemma tail_column (ha : 0 < a) (hx : a < x) :
    IntegrableOn (fun t => tailKernel t x * schurWeight t) (Ioi a) ∧
    (∫ t in Ioi a, tailKernel t x * schurWeight t) ≤ 2 * schurWeight x := by
  have hx' := ha.trans hx
  have he : (fun t => tailKernel t x * schurWeight t) =
      (fun t => if t ≤ x then x⁻¹ * schurWeight t else 0) := by
    funext t
    unfold tailKernel
    split <;> simp
  obtain ⟨h,b⟩ := head_power ha hx (show (-1/2 : ℝ) > -1 by norm_num)
  obtain ⟨hi,heq⟩ := head_indicator (h.const_mul x⁻¹)
  rw [he]
  refine ⟨hi, heq.trans_le ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left b (inv_nonneg.mpr hx'.le)).trans_eq ?_
  rw [Real.rpow_add hx', Real.rpow_one]
  unfold schurWeight
  field_simp
  ring

lemma head_row (ha : 0 < a) (hx : a < x) :
    IntegrableOn (fun t => headKernel x t * schurWeight t) (Ioi a) ∧
    (∫ t in Ioi a, headKernel x t * schurWeight t) ≤ 2/3 * schurWeight x := by
  have hx' := ha.trans hx
  have he : EqOn (fun t => headKernel x t * schurWeight t)
      (fun t => if t ≤ x then (x ^ 2)⁻¹ * t ^ (1/2 : ℝ) else 0) (Ioi a) := by
    intro t ht
    simp only [headKernel, schurWeight]
    split
    · rw [show (1/2 : ℝ) = 1 + (-1/2) by norm_num,
        Real.rpow_add (ha.trans ht), Real.rpow_one]
      ring
    · rw [zero_mul]
  obtain ⟨h,b⟩ := head_power ha hx (show (1/2 : ℝ) > -1 by norm_num)
  obtain ⟨hi,heq⟩ := head_indicator (h.const_mul (x ^ 2)⁻¹)
  refine ⟨hi.congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, heq, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (x ^ 2)⁻¹)).trans_eq ?_
  rw [show (1/2 + 1 : ℝ) = 2 + (-1/2) by norm_num, Real.rpow_add hx', Real.rpow_two]
  unfold schurWeight
  field_simp
  ring

lemma head_column (ha : 0 < a) (hx : a < x) :
    IntegrableOn (fun y => headKernel y x * schurWeight y) (Ioi a) ∧
    (∫ y in Ioi a, headKernel y x * schurWeight y) ≤ 2/3 * schurWeight x := by
  have hx' := ha.trans hx
  have he : (fun y => headKernel y x * schurWeight y) =
      (fun y => if x ≤ y then x * y ^ (-5/2 : ℝ) else 0) := by
    funext y
    unfold headKernel schurWeight
    split
    · next h =>
      rw [show (-5/2 : ℝ) = -1/2 - 2 by norm_num,
        Real.rpow_sub (hx'.trans_le h), Real.rpow_two]
      ring
    · rw [zero_mul]
  obtain ⟨hi,heq⟩ := tail_indicator hx ((integrableOn_Ioi_rpow_of_lt
    (show (-5/2 : ℝ) < -1 by norm_num) hx').const_mul x)
  rw [he, heq, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx']
  refine ⟨hi, le_of_eq ?_⟩
  rw [show (-5/2 + 1 : ℝ) = -1/2 - 1 by norm_num, Real.rpow_sub hx', Real.rpow_one]
  unfold schurWeight
  field_simp
  ring

lemma head_column_one (ha : 0 < a) (hx : a < x) :
    IntegrableOn (fun y => headKernel y x) (Ioi a) ∧
    (∫ y in Ioi a, headKernel y x) = 1 := by
  have hx' := ha.trans hx
  have he : (fun y => headKernel y x) =
      (fun y => if x ≤ y then x * y ^ (-2 : ℝ) else 0) := by
    funext y
    unfold headKernel
    split
    · next h =>
      rw [Real.rpow_neg (hx'.trans_le h).le, Real.rpow_two, div_eq_mul_inv]
    · rfl
  obtain ⟨hi,heq⟩ := tail_indicator hx ((integrableOn_Ioi_rpow_of_lt
    (show (-2 : ℝ) < -1 by norm_num) hx').const_mul x)
  rw [he, heq, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx']
  refine ⟨hi, ?_⟩
  norm_num
  rw [Real.rpow_neg_one, mul_inv_cancel₀ hx'.ne']

end NullPenrose.Uniformization.Bondi
