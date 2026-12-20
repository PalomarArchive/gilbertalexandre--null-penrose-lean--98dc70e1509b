module

public import NullPenrose.Uniformization.BondiOpticalDecay

/-!
# Improper primitives with a power bound

A continuous field of order at most minus two has a differentiable
tail with one power less of decay. The same estimate applies to its
angular jets in any finite-dimensional normed space.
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

open Asymptotics

namespace Affine

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {a r : ℝ} {n : ℕ} {f : ℝ → Y}

def tail (f : ℝ → Y) (r : ℝ) := ∫ t in Ioi r, f t

def Power (n : ℕ) (f : ℝ → Y) :=
  (fun r => r ^ n • f r) =O[atTop] (fun _ => (1:ℝ))

lemma Power.bound (h : Power n f) :
    ∃ C > 0, ∃ R : ℝ, ∀ r ≥ R, ‖f r‖ ≤ C * r ^ (-(n : ℝ)) := by
  obtain ⟨C,hC,hB⟩ := IsBigO.exists_pos h
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hB.bound.and (eventually_gt_atTop 0))
  refine ⟨C,hC,R,fun r hr => ?_⟩
  obtain ⟨hv,hp⟩ := hR r hr
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_one, mul_one] at hv
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le hv)

lemma Power.tail_estimate (hn : 0 < n) {C : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (Ioi r))
    (hb : ∀ t ≥ r, ‖f t‖ ≤ C * t ^ (-((n+1:ℕ) : ℝ))) :
    IntegrableOn f (Ioi r) ∧ ‖r ^ n • tail f r‖ ≤ C / n := by
  have hx : -((n+1:ℕ) : ℝ) < -1 := by
    push_cast
    exact neg_lt_neg (lt_add_of_pos_left _ (by positivity))
  have h := (integrableOn_Ioi_rpow_of_lt hx hr).const_mul C
  have hm : ∀ᵐ t ∂volume.restrict (Ioi r), ‖f t‖ ≤ C * t ^ (-((n+1:ℕ) : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb t (le_of_lt ht)
  have hi := h.mono' (hc.aestronglyMeasurable measurableSet_Ioi) hm
  refine ⟨hi, ?_⟩
  have ht := norm_integral_le_of_norm_le h hm
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hx hr,
    show -((n+1:ℕ) : ℝ) + 1 = -(n : ℝ) by push_cast; ring, Real.rpow_neg hr.le,
    Real.rpow_natCast] at ht
  rw [norm_smul, Real.norm_of_nonneg (by positivity), tail]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ r ^ n)).trans_eq ?_
  field_simp

theorem Power.primitive (hn : 0 < n)
    (hc : ContinuousOn f (Ici a)) (hp : Power (n+1) f) :
    IntegrableOn f (Ioi a) ∧ Power n (tail f) := by
  obtain ⟨C,hC,R,hR⟩ := hp.bound
  obtain ⟨b,hb⟩ := exists_gt (max 0 (max a R))
  rw [max_lt_iff, max_lt_iff] at hb
  have ht : ∀ r ≥ b, IntegrableOn f (Ioi r) ∧ ‖r ^ n • tail f r‖ ≤ C / n := by
    intro r hr
    exact Power.tail_estimate hn (hb.1.trans_le hr)
      (hc.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr (hb.2.1.le.trans hr))))
      (fun t htr => hR t (hb.2.2.le.trans (hr.trans htr)))
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi hb.2.1.le, integrableOn_union]
    exact ⟨((hc.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self,
      (ht b le_rfl).1⟩
  refine IsBigO.of_bound (C / n) ?_
  filter_upwards [eventually_ge_atTop b] with r hr
  simpa using (ht r hr).2

lemma tail_difference (hi : IntegrableOn f (Ioi a)) (hr : a ≤ r) :
    tail f r = tail f a - ∫ t in a..r, f t := by
  exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi hr)))

def extend (f : ℝ → Y) (a t : ℝ) := f (max a t)

omit [NormedSpace ℝ Y] in
lemma extend_continuous (hc : ContinuousOn f (Ici a)) : Continuous (extend f a) :=
  hc.comp_continuous (continuous_const.max continuous_id) (fun _ => le_max_left _ _)

lemma tail_extend (hi : IntegrableOn f (Ioi a)) (hr : a ≤ r) :
    tail f r = tail f a - ∫ t in a..r, extend f a t := by
  rw [tail_difference hi hr]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hr] at ht
  rw [extend, max_eq_right ht.1]

lemma tail_continuous (hi : IntegrableOn f (Ioi a)) (hc : ContinuousOn f (Ici a)) :
    ContinuousOn (tail f) (Ici a) :=
  (continuous_const.sub (intervalIntegral.continuous_primitive
    (extend_continuous hc).intervalIntegrable a)).continuousOn.congr
    fun _ ht => tail_extend hi ht

variable [CompleteSpace Y]

lemma tail_derivative (hi : IntegrableOn f (Ioi a)) (hc : ContinuousOn f (Ici a)) (hr : a < r) :
    HasDerivAt (tail f) (- f r) r := by
  have he := extend_continuous hc
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (he.intervalIntegrable a r) (he.stronglyMeasurableAtFilter _ _) he.continuousAt).const_sub (tail f a)
  rw [show extend f a r = f r by rw [extend, max_eq_right hr.le]] at hd
  exact hd.congr_of_eventuallyEq ((eventually_gt_nhds hr).mono fun _ ht => tail_extend hi (le_of_lt ht))

omit [CompleteSpace Y] in
lemma tail_zero (hi : IntegrableOn f (Ioi a)) : Tendsto (tail f) atTop (𝓝 0) := by
  have h := (intervalIntegral_tendsto_integral_Ioi a hi tendsto_id).const_sub (tail f a)
  rw [show tail f a - ∫ t in Ioi a, f t = 0 by exact sub_self _] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop a] with r hr
  exact (tail_difference hi hr).symm

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
