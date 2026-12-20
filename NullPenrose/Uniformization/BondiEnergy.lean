module

public import NullPenrose.Uniformization.BondiKernels

/-!
# Weighted radial energy and luminosity primitives

The weight `t²` first gives absolute integrability on each half-line
with a positive inner radius. Thus the tail and outgoing operators
represent genuine integrals at every radius in the end.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


variable {a x : ℝ} {G : ℝ → ℝ}

/-- Tail majorant for the deviation of the metric. -/
def tail (G : ℝ → ℝ) (r : ℝ) := ∫ t in Ioi r, G t

/-- Zero-initial-data solution operator for `(r² v)' = r² G` on positive radii. -/
def outgoing (a : ℝ) (G : ℝ → ℝ) (r : ℝ) :=
  if 0 < r then (∫ t in Ioc a r, t ^ 2 * G t) / r ^ 2 else 0

lemma outgoing_apply (hx : 0 < x) :
    outgoing a G x = (∫ t in Ioc a x, t ^ 2 * G t) / x ^ 2 := ite_eq_left hx

lemma weighted_measurable (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a)) :
    AEStronglyMeasurable (fun t => t * G t) (volume.restrict (Ioi a)) := by
  refine (Integrable.aestronglyMeasurable hi).aemeasurable.sqrt.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg (ha.trans ht).le (hn t ht))]

lemma energy_measurable (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a)) :
    AEStronglyMeasurable G (volume.restrict (Ioi a)) := by
  refine ((weighted_measurable ha hn hi).aemeasurable.div
    measurable_id.aemeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_div_cancel_left₀ _ (ha.trans ht).ne'

lemma tail_cauchy (ha : 0 < a)
    (hm : AEStronglyMeasurable G (volume.restrict (Ioi a)))
    (hi : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a)) :
    IntegrableOn G (Ioi a) ∧
      tail G a ^ 2 ≤ (1 / a) * ∫ t in Ioi a, t ^ 2 * G t ^ 2 := by
  obtain ⟨hu,he⟩ := NullPenrose.Schwarzschild.integral_Ioi_inv_pow 0 ha
  have he' : (∫ y in Ioi a, 1 / y ^ (0 + 2 : ℕ)) = 1 / a := by simpa using he
  rw [← integral_const_mul]
  refine square_integral_le (by positivity : 0 < 1 / a) hu hm (hi.const_mul _)
    (Eventually.of_forall fun y => div_nonneg one_pos.le (sq_nonneg y))
    (Eventually.of_forall fun _ => by positivity) he'.le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := ha.trans ht
  exact le_of_eq (by norm_num; field_simp)

lemma energy_integrable (ha : 0 < a) (hn : ∀ t ∈ Ioi a, 0 ≤ G t)
    (hi : IntegrableOn (fun t => t ^ 2 * G t ^ 2) (Ioi a)) : IntegrableOn G (Ioi a) :=
  (tail_cauchy ha (energy_measurable ha hn hi) hi).1

lemma outgoing_integrable (ha : 0 < a) (hi : IntegrableOn G (Ioi a)) (x : ℝ) :
    IntegrableOn (fun t => t ^ 2 * G t) (Ioc a x) := by
  refine Integrable.bdd_mul (hi.mono_set Ioc_subset_Ioi_self)
    (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable (c := x ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (ha.trans ht.1).le ht.2 _

lemma tail_nonnegative (hn : ∀ t ∈ Ioi a, 0 ≤ G t) (hx : a ≤ x) :
    0 ≤ tail G x :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun t ht => hn t (Ioi_subset_Ioi hx ht))

lemma outgoing_nonnegative (hn : ∀ t ∈ Ioi a, 0 ≤ G t) (x : ℝ) :
    0 ≤ outgoing a G x := by
  unfold outgoing
  split
  · exact div_nonneg (integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono
      fun t ht => mul_nonneg (sq_nonneg _) (hn t ht.1))) (sq_nonneg _)
  · exact le_rfl

lemma tail_kernel_identity (ha : 0 < a) (hi : IntegrableOn G (Ioi a)) (hx : a < x) :
    IntegrableOn (fun y => tailKernel x y * (y * G y)) (Ioi a) ∧
    (∫ y in Ioi a, tailKernel x y * (y * G y)) = tail G x := by
  have he : (fun y => tailKernel x y * (y * G y)) =
      (fun y => if x ≤ y then G y else 0) := by
    funext y
    unfold tailKernel
    split
    · next h => rw [inv_mul_cancel_left₀ ((ha.trans hx).trans_le h).ne']
    · rw [zero_mul]
  rw [he]
  exact tail_indicator hx (hi.mono_set (Ioi_subset_Ioi hx.le))

lemma head_kernel_identity (ha : 0 < a) (hi : IntegrableOn G (Ioi a)) (hx : a < x) :
    IntegrableOn (fun y => headKernel x y * (y * G y)) (Ioi a) ∧
    (∫ y in Ioi a, headKernel x y * (y * G y)) = outgoing a G x := by
  have he : (fun y => headKernel x y * (y * G y)) =
      (fun y => if y ≤ x then (y ^ 2 * G y) / x ^ 2 else 0) := by
    funext y
    unfold headKernel
    split <;> ring
  rw [he, outgoing_apply (ha.trans hx), ← integral_div]
  exact head_indicator ((outgoing_integrable ha hi x).div_const _)

lemma integrable_of_first_moment (ha : 0 < a)
    (hi : IntegrableOn (fun t => t * G t) (Ioi a)) : IntegrableOn G (Ioi a) := by
  have hu : IntegrableOn (fun t => t⁻¹ * (t * G t)) (Ioi a) := by
    refine Integrable.bdd_mul hi measurable_id.inv.aestronglyMeasurable (c := a⁻¹) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : a < t := ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (ha.trans ht').le)]
    simpa only [one_div] using one_div_le_one_div_of_le ha ht'.le
  exact hu.congr_fun (fun t ht => inv_mul_cancel_left₀ (ha.trans ht).ne' _) measurableSet_Ioi


end NullPenrose.Uniformization.Bondi
