module

public import NullPenrose.Uniformization.SobolevMollifier

/-!
# Smooth convolution in the graph norm

A function and its distributional rotation derivatives can be
regularized by one and the same operator. The polynomial kernels
supply an explicit common approximating sequence.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon
open scoped ContDiff


/-- Distributional rotation derivatives against smooth ambient tests. -/
def Weak (p : Index) (u : Space p ℝ) (v : Derivatives p) : Prop :=
  ∀ i, ∀ H : Smooth, pair p (v i) H.sf = -pair p u (angular H.c1 i)

lemma Graph.distributional {p : Index} {f : SF} {v : Derivatives p} (h : Graph p f v) :
    Weak p (includeC p f) v := fun i H => h.weak i H.c1

namespace Mollifier

variable (p : Index) (n : ℕ)

def test (u : Space p ℝ) : SF →L[ℝ] ℝ :=
  (innerSL ℝ (toTwo p u)).comp (ContinuousMap.toLp 2 skyMeasure ℝ)

lemma test_eq (u : Space p ℝ) (f : SF) : test p u f = pair p u f :=
  real_inner_comm (ContinuousMap.toLp 2 skyMeasure ℝ f) (toTwo p u)

def average (u : Space p ℝ) : Smooth :=
  ⟨test p u ∘ poly n, (test p u).contDiff.comp (poly_smooth n)⟩

lemma average_apply (u : Space p ℝ) (x : Sph) :
    (average p n u).sf x = pair p u (poly n (pt x)) := test_eq p u _

lemma average_integral (f : SF) (x : Sph) :
    (average p n (includeC p f)).sf x = ∫ y, f y * kernel n (pt x) (pt y) ∂skyMeasure := by
  rw [average_apply, pair_includeC]
  rfl

lemma average_cont : Continuous (fun u => (average p n u).sf) := by
  have h : Continuous (fun z : Space p ℝ × Sph => pair p z.1 (poly n (pt z.2))) :=
    ((ContinuousMap.toLp 2 skyMeasure ℝ).continuous.comp
      ((poly_smooth n).continuous.comp (continuous_pt.comp continuous_snd))).inner
      ((toTwo p).continuous.comp continuous_fst)
  have he : (fun u => (average p n u).sf) =
      ContinuousMap.curry (⟨_,h⟩ : C(Space p ℝ × Sph, ℝ)) :=
    funext fun u => ContinuousMap.ext (average_apply p n u)
  rw [he]
  exact ContinuousMap.continuous _

lemma average_sub (u v : Space p ℝ) :
    (average p n (u - v)).sf = (average p n u).sf - (average p n v).sf := by
  ext x
  simp only [average_apply, ContinuousMap.sub_apply, pair, map_sub, inner_sub_right]

lemma average_rot {u : Space p ℝ} {v : Derivatives p} (h : Weak p u v) (i : Fin 3) :
    angular (average p n u).c1 i = (average p n (v i)).sf := by
  ext x
  let K : Smooth := ⟨kernel n (pt x), smooth n (pt x)⟩
  have he : fderiv ℝ (poly n) (pt x) (axis i (pt x)) = -(angular K.c1 i) :=
    ContinuousMap.ext fun y => poly_rot n i (pt x) y
  rw [angular_apply, rotD, average, fderiv_comp _ (test p u).differentiableAt
    ((poly_smooth n).differentiable (by simp) _), ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, he, map_neg, test_eq, ← h i K]
  exact (average_apply p n (v i) x).symm

lemma concentration {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 2) (M : ℝ) :
    Tendsto (fun j : ℕ => M * ((j + 1 : ℝ) * (1-δ^2/4)^j)) atTop (𝓝 0) := by
  have h₀ : 0 ≤ 1 - δ ^ 2 / 4 := by nlinarith
  have h₁ : 1 - δ ^ 2 / 4 < 1 := by nlinarith
  have ht := (tendsto_self_mul_const_pow_of_lt_one h₀ h₁).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁)
  simpa only [add_mul, one_mul, add_zero, mul_zero] using ht.const_mul M

lemma tail_bound {δ : ℝ} {x y : Sph} (hd : 0 ≤ δ) (h : δ ≤ dist y x) :
    kernel n (pt x) (pt y) ≤ (n+1:ℝ) * (1-δ^2/4)^n := by
  rw [chord] at h
  refine mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (base_nonneg x y) ?_ n) (by positivity)
  rw [base_eq]
  nlinarith

theorem uniform (f : SF) :
    Tendsto (fun j => (average p j (includeC p f)).sf) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨d,hd,hm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/3) hp
  let δ := min d 2
  have hδ : 0 < δ := lt_min hd (by norm_num)
  have he := (concentration hδ (min_le_right _ _) (2*‖f‖)).eventually (ge_mem_nhds hp)
  filter_upwards [he] with j hj
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (show 0 ≤ ε/3 + ε/3 by positivity)).mpr ?_)
    (by linarith)
  intro x
  let K (y : Sph) := kernel j (pt x) (pt y)
  have hK : Integrable K skyMeasure := integrable_of_cont (slice_cont j _)
  have hmK : (∫ y, K y ∂skyMeasure) = 1 := mass j x
  have hdiff : (average p j (includeC p f)).sf x - f x =
      ∫ y, (f y - f x) * K y ∂skyMeasure := by
    simp only [sub_mul]
    have hf : Integrable (fun y => f y * K y) skyMeasure :=
      integrable_of_cont (f.continuous.mul (slice_cont j (pt x)))
    rw [integral_sub hf
      (hK.const_mul _), integral_const_mul, hmK, mul_one, average_integral]
  rw [ContinuousMap.sub_apply, hdiff]
  have hi := (hK.const_mul (ε/3)).add (integrable_const (ε/3))
  refine (norm_integral_le_of_norm_le hi (.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ K y from nonneg j x y)]
    change _ ≤ ε/3 * K y + ε/3
    by_cases hy : dist y x < δ
    · refine le_add_of_le_of_nonneg ?_ hp.le
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (hm (hy.trans_le (min_le_left _ _))).le (nonneg j x y)
    refine le_add_of_nonneg_of_le (mul_nonneg hp.le (nonneg j x y)) ?_
    have h' : ‖f y - f x‖ ≤ 2*‖f‖ := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
    exact (mul_le_mul h' (tail_bound j hδ.le (le_of_not_gt hy))
      (nonneg j x y) (by positivity)).trans hj
  simp only [Pi.add_apply]
  rw [integral_add (hK.const_mul _) (integrable_const _), integral_const_mul, hmK, mul_one,
    integral_const, probReal_univ, one_smul]

end Mollifier

end

end NullPenrose.Uniformization.Sobolev
