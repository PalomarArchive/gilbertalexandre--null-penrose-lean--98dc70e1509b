module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Angular functions for a squared impact parameter

The even power series of cosine and of sine divided by its argument
are entire in the squared argument. Evaluating the first coefficient
also determines both derivatives at zero impact.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Filter Topology FormalMultilinearSeries
open scoped ContDiff

noncomputable section
namespace NullPenrose.ShearedFit.RN.Exterior

namespace AngularSeries

def coefficient (q n : ℕ) : ℝ := (-1 : ℝ)^n / (Nat.factorial (2*n+q) : ℝ)

lemma coefficient_norm (q n : ℕ) :
    ‖coefficient q n‖ = (Nat.factorial (2*n+q) : ℝ)⁻¹ := by
  simp [coefficient,norm_div,norm_pow]

lemma entire (q : ℕ) : (ofScalars ℝ (coefficient q)).radius = ⊤ := by
  apply ofScalars_radius_eq_top_of_tendsto
  · refine Eventually.of_forall fun n => ?_
    rw [← norm_ne_zero_iff,coefficient_norm]
    exact inv_ne_zero (by exact_mod_cast (Nat.factorial_pos (2*n+q)).ne')
  have ht (i : ℕ) : Tendsto (fun n : ℕ => ((2*n+q+i:ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := Nat.cast) (fun n => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (show n ≤ 2*n+q+i by omega)
  refine ((ht 1).atTop_mul_atTop₀ (ht 2)).inv_tendsto_atTop.congr fun n => ?_
  have h₀ : (Nat.factorial (2*n+q) : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.factorial_pos (2*n+q)).ne'
  rw [coefficient_norm,coefficient_norm,show 2*n.succ+q = 2*n+q+1+1 by omega,
    Nat.factorial_succ,Nat.factorial_succ]
  simp only [Pi.inv_apply,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h₀ ⊢
  field_simp
  ring

lemma analytic (q : ℕ) :
    AnalyticOnNhd ℝ (ofScalarsSum (E := ℝ) (coefficient q)) Set.univ := by
  have h := (ofScalars ℝ (coefficient q)).hasFPowerSeriesOnBall (by rw [entire];simp)
  have ha := h.analyticOnNhd
  rw [entire,Metric.eball_top] at ha
  exact ha

lemma derivative_zero (q : ℕ) :
    HasDerivAt (ofScalarsSum (E := ℝ) (coefficient q)) (coefficient q 1) 0 := by
  have h : HasFPowerSeriesAt (ofScalarsSum (coefficient q))
      (ofScalars ℝ (coefficient q)) 0 :=
    ⟨_,(ofScalars ℝ (coefficient q)).hasFPowerSeriesOnBall (by rw [entire];simp)⟩
  simpa only [ofScalars_apply_eq,one_pow,smul_eq_mul,mul_one] using h.hasDerivAt

end AngularSeries

open AngularSeries

def cosine (t : ℝ) : ℝ := ofScalarsSum (coefficient 0) t

def sine (t : ℝ) : ℝ := ofScalarsSum (coefficient 1) t

lemma cosine_analytic : AnalyticOnNhd ℝ cosine Set.univ := analytic 0

lemma sine_analytic : AnalyticOnNhd ℝ sine Set.univ := analytic 1

lemma cosine_smooth : ContDiff ℝ 2 cosine := cosine_analytic.contDiff

lemma sine_smooth : ContDiff ℝ 2 sine := sine_analytic.contDiff

lemma cosine_sq (t : ℝ) : cosine (t^2) = Real.cos t := by
  rw [cosine,ofScalars_sum_eq,Real.cos_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul,coefficient,add_zero,pow_mul]
  ring

lemma sine_sq (t : ℝ) : t * sine (t^2) = Real.sin t := by
  rw [sine,ofScalars_sum_eq,← tsum_mul_left,Real.sin_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul,coefficient,pow_succ t (2*n),pow_mul]
  ring

lemma cosine_zero : cosine 0 = 1 := by simp [cosine,coefficient]

lemma sine_zero : sine 0 = 1 := by simp [sine,coefficient]

lemma cosine_diff_zero : HasDerivAt cosine (-(1:ℝ)/2) 0 := by
  have h := derivative_zero 0
  norm_num [coefficient,Nat.factorial] at h
  rw [neg_div]
  exact h

lemma sine_diff_zero : HasDerivAt sine (-(1:ℝ)/6) 0 := by
  have h := derivative_zero 1
  norm_num [coefficient,Nat.factorial] at h
  rw [neg_div]
  exact h

lemma cosine_diff {t : ℝ} (ht : 0 ≤ t) : HasDerivAt cosine (-sine t / 2) t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [sine_zero]
    exact cosine_diff_zero
  let x := Real.sqrt t
  have hx : x^2 = t := Real.sq_sqrt ht.le
  have hx' : x ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hd := (cosine_smooth.differentiable (by norm_num) (x^2)).hasDerivAt
  have hc := hd.comp (h := fun v => v^2) x (hasDerivAt_pow 2 x)
  rw [show cosine ∘ (fun v : ℝ => v^2) = Real.cos from funext cosine_sq] at hc
  have he := hc.unique (Real.hasDerivAt_cos x)
  rw [← hx]
  refine hd.congr_deriv ?_
  rw [← sine_sq] at he
  norm_num at he
  apply mul_left_cancel₀ hx'
  linear_combination he / 2

lemma sine_diff {t : ℝ} (ht : 0 ≤ t) :
    2*t*deriv sine t = cosine t - sine t := by
  let x := Real.sqrt t
  have hx : x^2 = t := Real.sq_sqrt ht
  have hd := (sine_smooth.differentiable (by norm_num) (x^2)).hasDerivAt
  have hc := (hasDerivAt_id' x).fun_mul (hd.comp (h := fun v => v^2) x (hasDerivAt_pow 2 x))
  rw [show (fun v : ℝ => v * (sine ∘ (fun w => w^2)) v) = Real.sin from funext sine_sq] at hc
  have he := hc.unique (Real.hasDerivAt_sin x)
  norm_num [Function.comp_apply] at he
  rw [← hx,cosine_sq]
  linear_combination he

end NullPenrose.ShearedFit.RN.Exterior
