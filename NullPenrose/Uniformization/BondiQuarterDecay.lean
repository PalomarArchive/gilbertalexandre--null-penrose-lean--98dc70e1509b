module

public import NullPenrose.Uniformization.BondiScaledSky

/-!
# Integrating the cross equation with a fractional decay rate

If a derivative is a constant divided by radius plus an integrable
remainder, its primitive has a logarithmic leading term. Boundedness
of the primitive removes this term. A quarter power suffices for the
bound on the error after one angular interpolation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

namespace Falloff

open Real

/-- Decay at least as fast as the inverse fourth root. -/
def Quarter (f : ℝ → ℝ) : Prop :=
  (fun r => √√r * f r) =O[atTop] (fun _ => (1:ℝ))

namespace Quarter

variable {f g : ℝ → ℝ} {c : ℝ}

lemma of_bound (h : ∀ᶠ r : ℝ in atTop, √√r * |f r| ≤ c) : Quarter f := by
  apply IsBigO.of_bound c
  filter_upwards [h] with r hr
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_one,mul_one] using hr

lemma of_power (h : Power 1 f) : Quarter f := by
  obtain ⟨C,hc⟩ := IsBigO.isBigOWith h
  apply of_bound (c := C)
  filter_upwards [hc.bound,eventually_ge_atTop 1] with r hr hp
  have hu : √√r ≤ r :=
    (Real.sqrt_le_self_iff.mpr (.inr (Real.one_le_sqrt.mpr hp))).trans
      (Real.sqrt_le_self_iff.mpr (.inr hp))
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans ?_
  simpa only [pow_one,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (zero_le_one.trans hp),abs_one,mul_one] using hr

lemma add (hf : Quarter f) (hg : Quarter g) : Quarter (fun r => f r + g r) :=
  (IsBigO.add hf hg).congr (fun _ => (mul_add _ _ _).symm) (fun _ => rfl)

lemma sub (hf : Quarter f) (hg : Quarter g) : Quarter (fun r => f r - g r) :=
  (IsBigO.sub hf hg).congr (fun _ => (mul_sub _ _ _).symm) (fun _ => rfl)

lemma congr (hf : Quarter f) (he : f =ᶠ[atTop] g) : Quarter g :=
  IsBigO.congr' hf (he.mono fun _ hh => congrArg (_ * ·) hh) EventuallyEq.rfl

lemma sum {ι : Type*} {a : ι → ℝ → ℝ} (s : Finset ι) (h : ∀ i, Quarter (a i)) :
    Quarter (fun r => ∑ i ∈ s, a i r) := by
  refine (IsBigO.sum (s := s) (A := fun i r => √√r * a i r)
    (fun i _ => h i)).congr (fun r => ?_) (fun _ => rfl)
  simp only [Finset.sum_apply, Finset.mul_sum]

lemma integrable (h : Quarter (fun r => r * g r - c)) (hg : Continuous g) :
    ∃ R > 0, IntegrableOn (fun r => g r - c / r) (Ioi R) := by
  obtain ⟨C,hC,hb⟩ := IsBigO.exists_pos h
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hb.bound.and (eventually_gt_atTop 0))
  have hp := (hR R le_rfl).2
  refine ⟨R,hp,?_⟩
  have hc : ContinuousOn (fun r => g r - c / r) (Ioi R) :=
    hg.continuousOn.sub (continuousOn_const.div continuousOn_id
      (fun _ hr => (hp.trans hr).ne'))
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5:ℝ)/4 < -1)
    hp).const_mul C).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have ht : 0 < r := hp.trans hr
  have hu := (hR r (le_of_lt hr)).1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),norm_one,mul_one] at hu
  rw [show -(5:ℝ)/4 = -((1/2)*(1/2)+1) by ring, Real.rpow_neg ht.le,
    Real.rpow_add ht, Real.rpow_one, Real.rpow_mul ht.le, ←Real.sqrt_eq_rpow,
    ←Real.sqrt_eq_rpow,← div_eq_mul_inv,Real.norm_eq_abs]
  apply (le_div_iff₀ (by positivity)).mpr
  dsimp only at hu
  rw [show r * g r - c = r * (g r - c / r) by field_simp,abs_mul,abs_of_pos ht] at hu
  exact le_trans (le_of_eq (by ring)) hu

lemma logarithmic (h : Quarter (fun r => r * g r - c)) (hg : Continuous g)
    (hd : ∀ r, HasDerivAt f (g r) r) :
    ∃ b : ℝ, Tendsto (fun r => f r - c * Real.log r) atTop (𝓝 b) := by
  obtain ⟨R,hp,hi⟩ := h.integrable hg
  let b := f R - c * Real.log R
  have ht := (intervalIntegral_tendsto_integral_Ioi R hi tendsto_id).add_const b
  refine ⟨_,ht.congr' ?_⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  have hu : ∀ t ∈ Set.uIcc R r, HasDerivAt (fun x => f x - c * Real.log x)
      (g t - c / t) t := by
    rw [Set.uIcc_of_le hr]
    intro t h
    simpa only [div_eq_mul_inv] using! (hd t).sub
      ((Real.hasDerivAt_log (hp.trans_le h.1).ne').const_mul c)
  have hv : IntervalIntegrable (fun t => g t - c / t) volume R r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
    exact hi.mono_set Ioc_subset_Ioi_self
  rw [id_eq,intervalIntegral.integral_eq_sub_of_hasDerivAt hu hv]
  exact sub_add_cancel _ _

lemma bounded_primitive (h : Quarter (fun r => r * g r - c)) (hg : Continuous g)
    (hd : ∀ r, HasDerivAt f (g r) r) (hf : Power 0 f) :
    c = 0 ∧ ∃ b : ℝ, Tendsto f atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := h.logarithmic hg hd
  have hf' : f =O[atTop] (fun _ => (1:ℝ)) := by
    simpa only [Power,pow_zero,one_smul] using hf
  have hi : Tendsto (fun r => (Real.log r)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hz := ((hf'.sub (hb.isBigO_one ℝ)).mul
    (isBigO_refl (fun r => (Real.log r)⁻¹) atTop)).trans_tendsto
      (by simpa only [one_mul] using hi)
  have hc : c = 0 := by
    refine tendsto_nhds_unique tendsto_const_nhds (hz.congr' ?_)
    filter_upwards [eventually_gt_atTop 1] with r hr
    rw [sub_sub_cancel,mul_assoc,mul_inv_cancel₀ (Real.log_pos hr).ne',mul_one]
  refine ⟨hc,b,?_⟩
  simpa [hc] using hb

end Quarter
end Falloff

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
