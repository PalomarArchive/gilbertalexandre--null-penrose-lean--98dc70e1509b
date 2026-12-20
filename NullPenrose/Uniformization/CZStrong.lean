module

public import NullPenrose.Uniformization.CZCaps

/-!
# A good-level estimate for a singular integral on the sphere

Suppose the operator is bounded in quadratic mean and that its far
part has controlled oscillation on the fourfold cap. At a high point
either the input already has large local mean, or the last large
output cap provides a radius. In the latter case the near part must
be large everywhere on the enlarged high set. Its energy has the
small factor needed for absorption in the dyadic sum.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Calderon

noncomputable section

open MeasureTheory Set Metric Filter
open NullPenrose.Fit NullPenrose.SphereGreenOperator

variable {f g k : Sph → ℝ} {x : Sph} {b r t δ C : ℝ}

/-- The near part is bounded in quadratic mean over the whole sphere.
The difference of the far values is controlled on the enlarged cap. -/
def Splits (f g : Sph → ℝ) (C : ℝ) : Prop :=
  ∀ (x : Sph) (r b : ℝ), 0 < r → 0 < b → Good x f b →
    ∃ k : Sph → ℝ, Continuous k ∧
      (∫ y, k y ^ 2 ∂skyMeasure) ≤ 1024 * b ^ 2 * skyMeasure.real (ball x r) ∧
      ∀ y ∈ ball x (4 * r), ∀ z ∈ ball x r, g y ≤ k y + g z + k z + C * b

lemma int_sq (hg : Continuous g) : Integrable (fun y => g y ^ 2) skyMeasure := int_cont (hg.pow 2)

lemma modest (hg : Continuous g) (hk : Continuous k) (hr : 0 < r)
    (ht : 0 < t) (hb : 0 < b) (hbt : b ≤ t)
    (h₁ : (∫ y in ball x (2*r), g y ^ 2 ∂skyMeasure) ≤
      t ^ 2 * skyMeasure.real (ball x (2*r)))
    (h₂ : (∫ y, k y ^ 2 ∂skyMeasure) ≤ 1024 * b ^ 2 * skyMeasure.real (ball x r)) :
    ∃ z ∈ ball x r, g z + k z ≤ 64*t := by
  by_contra! h
  have hbig (y : Sph) (hy : y ∈ ball x r) : 2048 * t ^ 2 ≤ g y ^ 2 + k y ^ 2 := by
    nlinarith [h y hy, sq_nonneg (g y - k y)]
  have hi := setIntegral_mono_on (integrable_const (μ := skyMeasure) (2048 * t ^ 2)).integrableOn
    ((int_sq hg).add (int_sq hk)).integrableOn measurableSet_ball hbig
  simp only [Pi.add_apply, setIntegral_const, smul_eq_mul] at hi
  rw [integral_add (int_sq hg).integrableOn (int_sq hk).integrableOn] at hi
  have he₁ := (setIntegral_mono_set (int_sq hg).integrableOn
    (.of_forall fun y => sq_nonneg (g y))
    (.of_forall fun _ => @ball_subset_ball _ _ x r (2*r) (by linarith) _)).trans h₁
  have he₂ := (setIntegral_le_integral (s := ball x r) (int_sq hk)
    (.of_forall fun y => sq_nonneg (k y))).trans h₂
  have ha := cap_doubling x hr (by norm_num : (1:ℝ) ≤ 2)
  have hp := cap_area_pos x hr
  have he₃ := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
  have he₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hbt 2) hp.le
  have he₅ : 0 < t ^ 2 * skyMeasure.real (ball x r) := by positivity
  linarith only [hi, he₁, he₂, he₃, he₄, he₅]

/-- Control of the high output set from the near input energy. -/
lemma Splits.high_cap (h : Splits f g C) (hC : 0 ≤ C) (hg : Continuous g) (hr : 0 < r)
    (ht : 0 < t) (hb : 0 < b) (hbt : b ≤ t) (hgood : Good x f b)
    (h₂ : (∫ y in ball x (2*r), g y ^ 2 ∂skyMeasure) ≤
      t ^ 2 * skyMeasure.real (ball x (2*r))) :
    t ^ 2 * skyMeasure.real ({y | (C+65)*t ≤ g y} ∩ ball x (4*r)) ≤
      1024 * b ^ 2 * skyMeasure.real (ball x r) := by
  obtain ⟨k, hk, he, ho⟩ := h x r b hr hb hgood
  obtain ⟨z, hz, hz'⟩ := modest hg hk hr ht hb hbt h₂ he
  let K := {y | (C+65)*t ≤ g y} ∩ ball x (4*r)
  have hK : MeasurableSet K :=
    (measurableSet_le measurable_const hg.measurable).inter measurableSet_ball
  have hhigh (y : Sph) (hy : y ∈ K) : t ^ 2 ≤ k y ^ 2 := by
    have hy' : (C+65)*t ≤ g y := hy.1
    exact pow_le_pow_left₀ ht.le (by linarith [ho y hy.2 z hz, mul_le_mul_of_nonneg_left hbt hC]) 2
  have hi := setIntegral_mono_on (integrable_const (μ := skyMeasure) (t ^ 2)).integrableOn
    (int_sq hk).integrableOn hK hhigh
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hi
  exact hi.trans ((setIntegral_le_integral (int_sq hk)
    (.of_forall fun y => sq_nonneg (k y))).trans he)

lemma Splits.ballLevels (h : Splits f g C) (hC : 0 ≤ C)
    (hf : Continuous f) (hf₀ : ∀ y, 0 ≤ f y) (hg : Continuous g) (hg₀ : ∀ y, 0 ≤ g y)
    (hL : (∫ y, g y ^ 2 ∂skyMeasure) ≤ ∫ y, f y ^ 2 ∂skyMeasure) :
    BallLevels skyMeasure f g (C+65) 32 2048 := by
  intro δ hδ hδ1 t ht x hx
  have hb := mul_pos hδ ht
  have hbt := mul_le_of_le_one_left ht.le hδ1
  by_cases hgood : Good x f (δ*t)
  · have hL' := hL.trans (hgood.global.trans (pow_le_pow_left₀ hb.le hbt 2))
    have hx' : t < g x := by nlinarith
    obtain ⟨r, hr, hr₁, hr₂⟩ := last_bad hg ht hx' hL'
    refine ⟨r, hr, le_add_of_nonneg_of_le ?_ ?_⟩
    · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun _ _ =>
        tail_nonneg _ _)
    · refine (h.high_cap hC hg hr ht hb hbt hgood hr₂).trans ?_
      have hm := tail_lower hg hg₀ ht hr₁
      rw [show 1/2*t = t/2 by ring]
      linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg δ)]
  · unfold Good at hgood
    push Not at hgood
    obtain ⟨r, hr, hbad⟩ := hgood
    have hsmall := tail_lower hf hf₀ hb hbad
    refine ⟨r, hr, le_add_of_le_of_nonneg ?_ ?_⟩
    · have ha := (measureReal_mono (μ := skyMeasure) (s₁ :=
          {y | (C+65)*t ≤ g y} ∩ ball x (4*r)) Set.inter_subset_right).trans
          (cap_doubling x hr (by norm_num : (1:ℝ) ≤ 4))
      rw [show δ/2*t = δ*t/2 by ring, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [hsmall, mul_le_mul_of_nonneg_left ha
        (show 0 ≤ t ^ 2 * δ ^ 2 by positivity)]
    · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun _ _ =>
        tail_nonneg _ _)

/-- Calderón–Zygmund estimate for arbitrary finite `p > 2` on the
round sphere. The constant is independent of the pair of functions. -/
theorem strong {p : ℝ} (hp : 2 < p) (hC : 0 ≤ C) :
    ∃ K > 0, ∀ f g : Sph → ℝ, Continuous f → (∀ y, 0 ≤ f y) →
      Continuous g → (∀ y, 0 ≤ g y) → Splits f g C →
      (∫ y, g y ^ 2 ∂skyMeasure) ≤ (∫ y, f y ^ 2 ∂skyMeasure) →
      (∫ y, g y ^ p ∂skyMeasure) ≤ K * ∫ y, f y ^ p ∂skyMeasure := by
  obtain ⟨K, hK, hs⟩ := strong_of_levels skyMeasure hp (by linarith : 0 < C+65)
    (by norm_num : (0:ℝ) < 32) (by norm_num : (0:ℝ) ≤ 2048)
  refine ⟨K, hK, fun f g hf hf₀ hg hg₀ h hL => hs f g hf hf₀ hg hg₀ ?_⟩
  exact (h.ballLevels hC hf hf₀ hg hg₀ hL).global hf hg (by norm_num) (by norm_num)

end

end NullPenrose.Uniformization.Calderon
