module

public import NullPenrose.ShearedComplete.RNCharge

/-!
# Cancellation of the angular Maxwell work

In the adapted plane the cofactor and the electric component of the
rotated current recover a wedge product. This makes the work of the
electric potential intrinsic and cancels the charged row insertion.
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

def pair (z : ℂ) (u : Plane) := z.re * u 0 + z.im * u 1

def cross (z : ℂ) (u : Plane) := z.re * u 1 - z.im * u 0

lemma cofactor_wedge (M : M2) (u v : Plane) :
    wedge (P M u) (P M v) = M.det * wedge u v := by
  simp [wedge,P,Matrix.det_fin_two]
  ring

lemma wedge_eq (M : M2) (hd : M.det ≠ 0) (u v : Plane) :
    wedge u v = pair (epsilon M v) (P M u) := by
  simp only [pair,epsilon]
  field_simp
  have h := cofactor_wedge M u v
  unfold wedge at h ⊢
  linear_combination -h

lemma work_eq (M : M2) (hd : M.det ≠ 0) (v u : Plane) (q p : ℝ) :
    work M v u q p = 2 * (M.det * q * p - wedge u v) := by
  rw [wedge_eq M hd]
  unfold work pair
  ring

lemma electric_pair (M : M2) (hd : M.det ≠ 0) (v I : Plane) (d : ℝ) :
    M.det * pair (epsilon M v) (displacement M (d • I)) = d * wedge I v := by
  rw [wedge_eq M hd]
  unfold pair displacement
  simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  field_simp

lemma row_work (M H : M2) (hd : M.det ≠ 0) (v I : Plane) (d F G l C q p : ℝ)
    (h : C*G = d*q) :
    wedge (rowOne M H I F G l) (insertRow v C) -
        work M v (electricGradient H C G l) q p =
      -2*C*F*M.det*(epsilon M v).re -
        2*M.det*q*(p - pair (epsilon M v) (displacement M (d • I))) := by
  have he : M.det * (epsilon M v).re = M 0 0 * v 1 - M 0 1 * v 0 := by
    rw [epsilon, mul_div_cancel₀ _ hd]
    rfl
  have hc := electric_pair M hd v I d
  rw [work_eq M hd]
  simp only [wedge,rowOne,insertRow,electricGradient,Pi.smul_apply,smul_eq_mul] at *
  linear_combination 2*C*F*he - 2*q*hc + 2 * (I 0 * v 1 - I 1 * v 0) * h

/-- The complex square including the imaginary component of the new source. -/
theorem focusing (ε π₀ : ℂ) (j C F : ℝ) (hF : F ≠ 0) :
    F*j - 2*C*F*ε.re + F*C^2 +
      2 * ((starRingEnd ℂ) π₀ * coupling ε j C).re + j / F * Complex.normSq π₀ =
    ((j - Complex.normSq ε) * Complex.normSq (F + π₀) +
      Complex.normSq (π₀ * ε + F * (ε - C))) / F := by
  simp [coupling,Complex.normSq_apply]
  field_simp
  ring

/-- Algebraic content of the null Maxwell stress decomposition. -/
def momentum (ε : ℂ) (p b : ℝ) : Plane :=
  ![2*(p*ε.re + b*ε.im), 2*(p*ε.im - b*ε.re)]

lemma stress (ε : ℂ) (p b : ℝ) (u : Plane) :
    p^2 + b^2 - (momentum ε p b 0 * u 0 + momentum ε p b 1 * u 1) +
      Complex.normSq ε * sq u = (p - pair ε u)^2 + (b + cross ε u)^2 := by
  simp [momentum,pair,cross,sq,Complex.normSq_apply]
  ring

end Maxwell

end RN


end

end NullPenrose.ShearedFit
