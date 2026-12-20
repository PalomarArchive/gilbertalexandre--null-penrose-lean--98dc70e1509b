module

public import NullPenrose.ShearedComplete.AffineSharpness
public import NullPenrose.ShearedComplete.D3SmoothParameters

/-!
# Even Taylor expansion of the measured connection cost at fixed separation
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace AffineSphere.Profile

open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner


variable {T ε : ℝ}

def price (T ε : ℝ) := FiniteInequality.avg
  (fun x => 9 * (1 + ε * x) ^ 6 * (1 - x^2) / (T + (1 + ε * x)^2)^3)

lemma measured_price (T ε : ℝ) : Wcorr ε T = ε^2 * price T ε := by
  unfold Wcorr price FiniteInequality.avg
  rw [mul_left_comm]
  congr 1
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [mul_comm 9 (ε^2),mul_assoc (ε^2),mul_assoc (ε^2),mul_div_assoc]

lemma price_smooth (hT : 0 < T) : ContDiff ℝ (⊤ : ℕ∞) (price T) := by
  apply contDiff_iff_contDiffAt.mpr
  intro ε
  apply contDiffAt_const.mul
  refine RN.primitive_smooth_all (f := fun ε x =>
    9 * (1 + ε * x) ^ 6 * (1 - x^2) / (T + (1 + ε * x)^2)^3)
    contDiffAt_const contDiffAt_const ?_
  intro x _
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => 9 * (1 + z.1 * z.2)^6 * (1 - z.2 ^ 2) /
    (T + (1 + z.1 * z.2)^2)^3) (ε,x)
  fun_prop (disch := positivity)

lemma price_even (T : ℝ) : Function.Even (price T) := by
  intro ε
  have he := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 1)
    (fun x => 9 * (1 + ε * x) ^ 6 * (1 - x^2) / (T + (1 + ε * x)^2)^3)
  unfold price FiniteInequality.avg
  simp only [neg_neg,mul_neg,neg_sq] at he
  simp only [neg_mul,he]

lemma price_zero (T : ℝ) : price T 0 = 6 / (1 + T)^3 := by
  have h : ∀ x ∈ uIcc (-1:ℝ) 1,
      HasDerivAt (fun x => 9*x - 3*x^3) (9*(1-x^2)) x := by
    intro x _
    exact (((hasDerivAt_id' x).const_mul 9).sub ((hasDerivAt_pow 3 x).const_mul 3)).congr_deriv
      (by ring)
  simp only [price,FiniteInequality.avg,zero_mul,add_zero,one_pow,mul_one]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous (fun x : ℝ => 9*(1-x^2))).intervalIntegrable _ _),add_comm T]
  ring


lemma price_stationary (hT : 0 < T) : HasDerivAt (price T) 0 0 := by
  have h := ((price_smooth hT).differentiable (by simp) 0).hasDerivAt
  have he : HasDerivAt (price T) (deriv (price T) 0 * (-1)) 0 :=
    (h.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall (fun x => (price_even T x).symm))
  exact h.congr_deriv (by linarith [h.unique he])

theorem price_quartic (hT : 0 < T) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 →
      |Wcorr ε T - 6*ε^2/(1+T)^3| ≤ C*ε^4 := by
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound
    (n := 1) (a := 0) (b := 1) ((price_smooth hT).of_le (by simp)).contDiffOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun ε hε => ?_⟩
  have hd : derivWithin (price T) (Icc 0 1) 0 = 0 :=
    (price_stationary hT).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl,zero_le_one⟩)
  have he : price T |ε| = price T ε := by
    rcases le_total 0 ε with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,price_even T ε]
  have hx := hC |ε| ⟨abs_nonneg _,hε⟩
  rw [he,taylorWithinEval_succ _ 0,taylor_within_zero_eval,price_zero,
    iteratedDerivWithin_one,hd,smul_zero,add_zero,Real.norm_eq_abs,sub_zero,
    show 1+1 = (2:ℕ) by rfl,sq_abs] at hx
  rw [measured_price,show 6*ε^2/(1+T)^3 = ε^2*(6/(1+T)^3) by ring,
    ←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg ε)]
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans
    (by rw [show ε^2 * (C * ε^2) = C*ε^4 by ring]; gcongr; exact le_max_left _ _)

end AffineSphere.Profile


end

end NullPenrose.ShearedFit
