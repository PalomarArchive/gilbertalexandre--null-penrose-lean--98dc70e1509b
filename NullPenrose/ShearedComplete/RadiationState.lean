module

public import NullPenrose.ShearedComplete.D3Cone
public import NullPenrose.ShearedComplete.MaxwellSquares

/-!
# The vanishing electromagnetic remainder in an arbitrary adapted frame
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

/-- The non-Maxwell stress vanishes in the distinguished null direction.
The Maxwell fields are exactly the tilted Coulomb data. -/
structure RNState (M : M2) (v Jm V : Plane) (j e p b q C : ℝ) : Prop where
  transverse : v = C • M 1
  focusing : j = C^2
  energy : e = p^2+b^2
  mixed : P M Jm = M.det • momentum C p b
  electric : p - C * V 0 = q
  magnetic : b + C * V 1 = 0

variable {M : M2} {v Jm V : Plane} {j e p b q C : ℝ}

lemma epsilon_iff (hd : M.det ≠ 0) :
    epsilon M v = C ↔ v = C • M 1 := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [epsilon,Complex.ofReal_re,Complex.ofReal_im] at hr hi
    field_simp at hr hi
    simp only [P,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.det_fin_two] at hr hi
    ext i
    rw [Pi.smul_apply,smul_eq_mul]
    apply mul_left_cancel₀ hd
    rw [Matrix.det_fin_two]
    fin_cases i
    · change _ * v 0 = _ * (C * M 1 0)
      linear_combination M 1 0 * hr - M 0 0 * hi
    · change _ * v 1 = _ * (C * M 1 1)
      linear_combination M 1 1 * hr - M 0 1 * hi
  · rintro rfl
    apply Complex.ext
    · simp only [epsilon,Complex.ofReal_re]
      rw [div_eq_iff hd, Matrix.det_fin_two]
      simp [P]
      ring
    · simp only [epsilon,Complex.ofReal_im]
      rw [neg_eq_zero,div_eq_zero_iff,or_iff_left hd]
      simp [P]
      ring


def completedState (M : M2) (v Jm V : Plane) (j e p b q C F : ℝ) :=
  let ε := epsilon M v
  matter M v Jm V j e p b +
    M.det * ((p - pair ε V - q)^2 + (b + cross ε V)^2) +
    M.det * (((j - Complex.normSq ε) * Complex.normSq (F:ℂ) +
      Complex.normSq ((F:ℂ) * (ε - C))) / F)

lemma slots_zero {F : ℝ} (hD : Dominant M v Jm j e p b)
    (hd : 0 < M.det) (hF : 0 < F)
    (h : completedState M v Jm V j e p b q C F = 0) :
    matter M v Jm V j e p b = 0 ∧
    (p - pair (epsilon M v) V - q)^2 + (b + cross (epsilon M v) V)^2 = 0 ∧
    (j - Complex.normSq (epsilon M v)) * Complex.normSq (F:ℂ) +
      Complex.normSq ((F:ℂ) * (epsilon M v - C)) = 0 := by
  have hm : 0 ≤ matter M v Jm V j e p b :=
    nonnegative hd.le hD.null hD.energy hD.bound V
  have ha := add_nonneg (mul_nonneg hD.null (Complex.normSq_nonneg (F:ℂ)))
    (Complex.normSq_nonneg ((F:ℂ) * (epsilon M v - C)))
  dsimp only [completedState] at h
  have h₁ := (add_eq_zero_iff_of_nonneg
    (add_nonneg hm (mul_nonneg hd.le (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    (mul_nonneg hd.le (div_nonneg ha hF.le))).mp h
  have h₂ := (add_eq_zero_iff_of_nonneg hm (mul_nonneg hd.le
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))).mp h₁.1
  exact ⟨h₂.1,(mul_eq_zero.mp h₂.2).resolve_left hd.ne',
    (div_eq_zero_iff.mp ((mul_eq_zero.mp h₁.2).resolve_left hd.ne')).resolve_right hF.ne'⟩


lemma state_of_zero {F : ℝ} (hD : Dominant M v Jm j e p b)
    (hd : 0 < M.det) (hF : 0 < F)
    (h : completedState M v Jm V j e p b q C F = 0) : RNState M v Jm V j e p b q C := by
  obtain ⟨hm,he,hf⟩ := slots_zero hD hd hF h
  obtain ⟨hp,hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he
  obtain ⟨hj,ht⟩ := (add_eq_zero_iff_of_nonneg
    (mul_nonneg hD.null (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)).mp hf
  have hFc := Complex.ofReal_ne_zero.mpr hF.ne'
  have hε := sub_eq_zero.mp ((mul_eq_zero.mp (Complex.normSq_eq_zero.mp ht)).resolve_left hFc)
  have hj' : j - Complex.normSq (epsilon M v) = 0 :=
    (mul_eq_zero.mp hj).resolve_right (mt Complex.normSq_eq_zero.mp hFc)
  have hu := hD.bound
  rw [hj',mul_zero,zero_mul] at hu
  have hr := sq_zero_iff.mp (hu.antisymm (sq_nonnegative _))
  rw [matter,hj',hr] at hm
  simp only [Pi.zero_apply,zero_mul,mul_zero,add_zero,sub_zero] at hm
  rw [residual,hε] at hr
  rw [hε] at hp hb hj'
  refine ⟨(epsilon_iff hd.ne').mp hε,?_,sub_eq_zero.mp
    ((mul_eq_zero.mp hm).resolve_left hd.ne'),sub_eq_zero.mp hr,?_,?_⟩
  · simpa [Complex.normSq_apply,pow_two] using sub_eq_zero.mp hj'
  · simpa [pair] using sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  · simpa [cross] using sq_eq_zero_iff.mp hb


lemma RNState.zero (h : RNState M v Jm V j e p b q C) (hd : 0 < M.det) (F : ℝ) :
    completedState M v Jm V j e p b q C F = 0 := by
  have hr := (epsilon_iff hd.ne').mpr h.transverse
  have he : Complex.normSq (C:ℂ) = C^2 := by simp [Complex.normSq_apply,pow_two]
  simp [completedState,matter,residual,hr,he,h.energy,h.focusing,h.mixed,pair,cross,
    h.electric,h.magnetic]

end Maxwell

end RN


end

end NullPenrose.ShearedFit
