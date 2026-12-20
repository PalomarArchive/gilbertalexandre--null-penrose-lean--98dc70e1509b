module

public import NullPenrose.ShearedComplete.MaxwellWork

/-!
# Completing the matter and focusing squares of the charged comparison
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


namespace RN

namespace Maxwell

/-- Coordinate components of the cofactor-scaled matter momentum, after the
Maxwell part has been removed. -/
def residual (M : M2) (v Jm : Plane) (p b : ℝ) :=
  P M Jm - M.det • momentum (epsilon M v) p b

structure Dominant (M : M2) (v Jm : Plane) (j e p b : ℝ) : Prop where
  null : 0 ≤ j - Complex.normSq (epsilon M v)
  energy : 0 ≤ e - (p^2 + b^2)
  bound : sq (residual M v Jm p b) ≤
    4 * M.det^2 * (j - Complex.normSq (epsilon M v)) * (e - (p^2 + b^2))

lemma nonnegative {R j e : ℝ} {u : Plane}
    (hr : 0 ≤ R) (hj : 0 ≤ j) (he : 0 ≤ e) (hu : sq u ≤ 4 * R^2 * j * e) (V : Plane) :
    0 ≤ R * e - (u 0 * V 0 + u 1 * V 1) + R * j * sq V := by
  have hsq : 0 ≤ sq V := by unfold sq; positivity
  have hc : (u 0 * V 0 + u 1 * V 1)^2 ≤ sq u * sq V := by
    unfold sq
    nlinarith [sq_nonneg (u 0 * V 1 - u 1 * V 0)]
  have hh : (u 0 * V 0 + u 1 * V 1)^2 ≤ (R * e + R * j * sq V)^2 := by
    refine hc.trans ((mul_le_mul_of_nonneg_right hu hsq).trans ?_)
    nlinarith [sq_nonneg (R * e - R * j * sq V)]
  have hp : 0 ≤ R * e + R * j * sq V := by positivity
  linarith [(sq_le_sq.mp hh), le_abs_self (u 0 * V 0 + u 1 * V 1), abs_of_nonneg hp]

def matter (M : M2) (v Jm V : Plane) (j e p b : ℝ) :=
  let U := residual M v Jm p b
  M.det * (e - (p^2 + b^2)) - (U 0 * V 0 + U 1 * V 1) +
    M.det * (j - Complex.normSq (epsilon M v)) * sq V

lemma split (M : M2) (v Jm V : Plane) (j e p b : ℝ) :
    remaining M Jm V e j = matter M v Jm V j e p b +
      M.det * ((p - pair (epsilon M v) V)^2 + (b + cross (epsilon M v) V)^2) := by
  rw [← stress]
  simp only [remaining,matter,residual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Local charged identity with arbitrary impact, arbitrary phase of the
complex Green variable and an arbitrary second source. -/
theorem completed (M H : M2) (hd : M.det ≠ 0) (v Jm I : Plane)
    (d F G l C q q₀ j e p b : ℝ) (π₀ : ℂ) (hF : F ≠ 0) (hc : C*G = d*q)
    (hq : q₀^2 = q^2 + F*C^2) :
    let V := displacement M (d • I)
    let ε := epsilon M v
    chargeTerms M v Jm V (rowOne M H I F G l) j e F q₀ C π₀ -
      work M v (electricGradient H C G l) q p =
    matter M v Jm V j e p b +
      M.det * ((p - pair ε V - q)^2 + (b + cross ε V)^2) +
      M.det * (((j - Complex.normSq ε) * Complex.normSq (F + π₀) +
        Complex.normSq (π₀ * ε + F * (ε - C))) / F) := by
  dsimp only
  unfold chargeTerms
  rw [split M v _ _ j e p b,hq,← focusing _ _ _ _ _ hF]
  linear_combination row_work M H hd v I d F G l C q p hc

theorem Dominant.excess_nonneg {M : M2} {v Jm : Plane} {j e p b : ℝ}
    (h : Dominant M v Jm j e p b) (hd : 0 < M.det) (H : M2) (I : Plane)
    (d F G l C q q₀ : ℝ) (π₀ : ℂ) (hF : 0 < F) (hc : C*G = d*q)
    (hq : q₀^2 = q^2 + F*C^2) :
    0 ≤ chargeTerms M v Jm (displacement M (d • I)) (rowOne M H I F G l) j e F q₀ C π₀ -
      work M v (electricGradient H C G l) q p := by
  rw [completed M H hd.ne' v Jm I d F G l C q q₀ j e p b π₀ hF.ne' hc hq]
  refine add_nonneg (add_nonneg ?_ (mul_nonneg hd.le (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    (mul_nonneg hd.le (div_nonneg (add_nonneg (mul_nonneg h.null (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)) hF.le))
  exact nonnegative hd.le h.null h.energy h.bound _

end Maxwell

end RN


end

end NullPenrose.ShearedFit
