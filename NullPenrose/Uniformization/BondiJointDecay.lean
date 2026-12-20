module

public import NullPenrose.Uniformization.BondiJointTail

/-!
# Propagation of power bounds through the affine lapse

Uniform decay on compact angular patches is expressed on the
product of radial infinity and an angular neighborhood. This
turns products with bounded operators into ordinary asymptotic
estimates, including the Hessian of the exponential.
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

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
variable {n : ℕ} {F : Base3 → Y} {G : Base3 → Z}

def skyEnd (x : V3) : Filter Base3 := atTop ×ˢ 𝓝 x

lemma radius_limit (x : V3) : Tendsto (fun z => z.1) (skyEnd x) atTop := tendsto_fst

lemma sky_limit (x : V3) : Tendsto (fun z => z.2) (skyEnd x) (𝓝 x) := tendsto_snd

lemma uniform_iff : Uniform n F ↔ ∀ x : V3,
    (fun z : Base3 => z.1 ^ n * ‖F z‖) =O[skyEnd x] (fun _ => (1:ℝ)) := by
  constructor
  · intro h x
    obtain ⟨U,hU,C,_,R,hR,hb⟩ := h x
    refine IsBigO.of_bound C ?_
    filter_upwards [(radius_limit x).eventually (eventually_ge_atTop R),
      (sky_limit x).eventually hU] with z hr hy
    have hp := lt_of_lt_of_le zero_lt_one (hR.trans hr)
    have hi := hb z.2 hy z.1 hr
    rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv] at hi
    rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hi
  intro h x
  obtain ⟨C,hC,hb⟩ := (h x).exists_pos
  obtain ⟨T,hT,U,hU,hv⟩ := mem_prod_iff.mp hb.bound
  obtain ⟨R,hR⟩ := mem_atTop_sets.mp hT
  refine ⟨U,hU,C,hC,max 1 R,le_max_left _ _,fun y hy r hr => ?_⟩
  have hp := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr)
  have hi : ‖r^n * ‖F (r,y)‖‖ ≤ C * ‖(1:ℝ)‖ :=
    hv (show (r,y) ∈ T ×ˢ U from ⟨hR _ ((le_max_right _ _).trans hr),hy⟩)
  rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one, mul_comm] at hi
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr hi

lemma Uniform.zero (h : Uniform (n+1) F) (x : V3) :
    Tendsto F (skyEnd x) (𝓝 0) := by
  obtain ⟨U,hU,C,_,R,_,hb⟩ := h x
  have hl := ((tendsto_rpow_neg_atTop (show 0 < ((n+1:ℕ):ℝ) by positivity)).comp
    (radius_limit x)).const_mul C
  rw [mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop R),
    (sky_limit x).eventually hU] with z hr hy
  exact hb _ hy _ hr

lemma Uniform.bound_product (h : Uniform n F) {q : Base3 → ℝ}
    (hq : ∀ x, ∃ c, Tendsto q (skyEnd x) (𝓝 c))
    (hb : ∀ x, ∀ᶠ z in skyEnd x, ‖G z‖ ≤ ‖F z‖ * q z) : Uniform n G := by
  rw [uniform_iff] at h ⊢
  intro x
  obtain ⟨c,hc⟩ := hq x
  have hi := (h x).mul (hc.isBigO_one ℝ)
  simp only [one_mul] at hi
  refine IsBigO.trans (IsBigO.of_bound' ?_) hi
  filter_upwards [hb x, (radius_limit x).eventually (eventually_gt_atTop 0)] with z hz hp
  refine (Real.norm_of_nonneg (by positivity : 0 ≤ z.1 ^ n * ‖G z‖)).trans_le ?_
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
  rw [← mul_assoc]
  exact le_abs_self _

lemma Uniform.add {A B : Base3 → Y} (h : Uniform n A) (k : Uniform n B) :
    Uniform n (fun z => A z + B z) := by
  rw [uniform_iff] at h k ⊢
  intro x
  refine IsBigO.trans (IsBigO.of_bound' ?_) ((h x).add (k x))
  filter_upwards [(radius_limit x).eventually (eventually_gt_atTop 0)] with z hp
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

lemma Uniform.smul [NormedSpace ℝ Y] (h : Uniform n F) {q : Base3 → ℝ}
    (hq : ∀ x, ∃ c, Tendsto q (skyEnd x) (𝓝 c)) :
    Uniform n (fun z => q z • F z) := by
  refine h.bound_product (q := fun z => ‖q z‖) (fun x => ?_)
    (fun _ => Eventually.of_forall fun z => ?_)
  · obtain ⟨c,hc⟩ := hq x
    exact ⟨_,hc.norm⟩
  · rw [norm_smul, mul_comm]

variable {f : Base3 → ℝ}

def delta (f : Base3 → ℝ) (z : Base3) := 1 - exp (-f z)

lemma Uniform2.delta (h : Uniform2 (n+1) f) : Uniform2 (n+1) (Affine.delta f) := by
  let q := fun z => exp (-f z)
  have hq : ∀ x, ∃ c, Tendsto q (skyEnd x) (𝓝 c) := fun x =>
    ⟨_,Real.continuous_exp.continuousAt.tendsto.comp (h.value.zero x).neg⟩
  have h₁ : ContDiff ℝ 1 (fderiv ℝ f) := h.smooth.fderiv_right (by norm_num)
  have hd := h.smooth.differentiable (by norm_num)
  have he : ∀ z, HasFDerivAt q (q z • -fderiv ℝ f z) z :=
    fun z => (hd z).hasFDerivAt.neg.exp
  have hδ : fderiv ℝ (Affine.delta f) = fun z => q z • fderiv ℝ f z := by
    funext z
    have h' := (he z).const_sub 1
    rw [smul_neg, neg_neg] at h'
    exact h'.fderiv
  refine ⟨contDiff_const.sub (Real.contDiff_exp.comp h.smooth.neg), ?_, ?_, ?_⟩
  · refine h.value.bound_product (q := fun _ => 2) (fun _ => ⟨_,tendsto_const_nhds⟩)
      (fun x => ?_)
    filter_upwards [(h.value.zero x).abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))] with z hz
    rw [Affine.delta, norm_sub_rev, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    simpa only [abs_neg] using abs_exp_sub_one_le (x := -f z) (by rw [abs_neg]; exact le_of_lt hz)
  · rw [hδ]
    exact h.first.smul hq
  have h₂ : fderiv ℝ (fderiv ℝ (Affine.delta f)) = fun z =>
      q z • fderiv ℝ (fderiv ℝ f) z +
      (q z • -fderiv ℝ f z).smulRight (fderiv ℝ f z) := by
    rw [hδ]
    funext z
    exact ((he z).smul ((h₁.differentiable one_ne_zero z).hasFDerivAt)).fderiv
  rw [h₂]
  refine (h.second.smul hq).add (h.first.bound_product
    (q := fun z => ‖q z‖ * ‖fderiv ℝ f z‖) (fun x => ?_) (fun _ => ?_))
  · obtain ⟨c,hc⟩ := hq x
    exact ⟨_,hc.norm.mul (h.first.zero x).norm⟩
  refine Eventually.of_forall fun z => ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg]
  exact (by ring : ‖q z‖ * ‖fderiv ℝ f z‖ * ‖fderiv ℝ f z‖ =
    ‖fderiv ℝ f z‖ * (‖q z‖ * ‖fderiv ℝ f z‖)).le

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
