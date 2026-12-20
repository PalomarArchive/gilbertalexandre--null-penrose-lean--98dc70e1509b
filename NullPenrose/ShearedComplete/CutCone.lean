module

public import NullPenrose.ShearedComplete.RadiationRigidity
public import NullPenrose.Characteristic.RadiationWork

/-!
# # Removing angular derivative bounds on the radiative end

A cutoff multiplies the radiative covector by χ and replaces the lost
electric flux by a radial field. The extra transverse energy needed for
the cone condition is bounded by the square of that radial field times
1−χ. No derivatives of either Maxwell field enter this step.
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

lemma cone_of_nonnegative {R j e : ℝ} {u : Plane} (hr : 0 < R) (hj : 0 ≤ j)
    (h : ∀ V : Plane, 0 ≤ R*e - (u 0 * V 0 + u 1 * V 1) + R*j*sq V) :
    0 ≤ e ∧ sq u ≤ 4 * R^2 * j * e := by
  have he : 0 ≤ e := by
    have hz := h 0
    simp [sq] at hz
    exact nonneg_of_mul_nonneg_right hz hr
  refine ⟨he,?_⟩
  have hu (k : ℝ) : 0 ≤ R*e - k*sq u + R*j*k^2*sq u := by
    convert h (k • u) using 1
    simp [sq]
    ring
  rcases hj.eq_or_lt with rfl|hj
  · by_contra! hh
    rw [mul_zero,zero_mul] at hh
    have hc := hu ((R*e + 1) / sq u)
    rw [div_mul_cancel₀ _ hh.ne',mul_zero,zero_mul,zero_mul] at hc
    linarith
  have hc := mul_nonneg (show 0 ≤ 4 * R * j by positivity) (hu (1/(2*R*j)))
  field_simp at hc
  linarith


lemma dominant_iff {M : M2} {v J : Plane} {j e p b : ℝ} (hd : 0 < M.det) :
    Dominant M v J j e p b ↔ 0 ≤ j - Complex.normSq (epsilon M v) ∧
      ∀ V : Plane, 0 ≤ matter M v J V j e p b := by
  constructor
  · intro h
    exact ⟨h.null,nonnegative hd.le h.null h.energy h.bound⟩
  rintro ⟨hj,hm⟩
  have he := cone_of_nonnegative (u := residual M v J p b)
    (e := e - (p^2 + b^2)) hd hj hm
  exact ⟨hj,he.1,he.2⟩

lemma square_convex {χ : ℝ} (h : χ ∈ Icc 0 1) (a b : ℝ) :
    (χ*a+(1-χ)*b)^2 ≤ χ*a^2+(1-χ)*b^2 := by
  nlinarith [mul_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2)) (sq_nonneg (a-b))]

lemma epsilon_scale (M : M2) (v : Plane) (χ : ℝ) :
    epsilon M (χ • v) = χ • epsilon M v := by
  apply Complex.ext <;> simp [epsilon,P] <;> ring


lemma stress_convex {χ : ℝ} (h : χ ∈ Icc 0 1)
    (M : M2) (v V : Plane) (p b q : ℝ) :
    (χ*p+(1-χ)*q - pair (epsilon M (χ • v)) V)^2 +
        (χ*b + cross (epsilon M (χ • v)) V)^2 ≤
      χ * ((p - pair (epsilon M v) V)^2 + (b + cross (epsilon M v) V)^2) +
        (1-χ) * q^2 := by
  rw [epsilon_scale]
  have hp := square_convex h (p - pair (epsilon M v) V) q
  have hb := square_convex h (b + cross (epsilon M v) V) 0
  simp only [pair,cross,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hp hb ⊢
  linear_combination hp + hb

lemma Dominant.cut {M : M2} {v J : Plane} {j e p b χ q δ : ℝ}
    (h : Dominant M v J j e p b) (hd : 0 < M.det) (hχ : χ ∈ Icc 0 1)
    (hδ : (1-χ)*q^2 ≤ δ) :
    Dominant M (χ • v) J j (e+δ) (χ*p+(1-χ)*q) (χ*b) := by
  refine (dominant_iff hd).mpr ⟨?_,?_⟩
  · have hns (z : ℂ) : Complex.normSq (χ • z) = χ^2 * Complex.normSq z := by
      simp only [Complex.normSq_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul]
      ring
    rw [epsilon_scale,hns]
    have hle : χ^2 ≤ 1 := pow_le_one₀ hχ.1 hχ.2
    linarith [h.null,mul_le_of_le_one_left (Complex.normSq_nonneg (epsilon M v)) hle]

  intro V
  have hm := ((dominant_iff hd).mp h).2 V
  have hk := mul_le_mul_of_nonneg_left (stress_convex hχ M v V p b q) hd.le
  have hs := split M v J V j e p b
  have ht := split M (χ • v) J V j (e+δ) (χ*p+(1-χ)*q) (χ*b)
  have hr : remaining M J V (e+δ) j = remaining M J V e j + M.det * δ := by
    unfold remaining
    ring
  rw [hr] at ht
  have hb : 0 ≤ M.det * ((p-pair (epsilon M v) V)^2 + (b+cross (epsilon M v) V)^2) := by
    positivity
  linarith [mul_le_mul_of_nonneg_left hδ hd.le,mul_le_of_le_one_left hb hχ.2]

end Maxwell

end RN


end

end NullPenrose.ShearedFit
