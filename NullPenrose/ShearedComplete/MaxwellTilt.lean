module

public import NullPenrose.ShearedComplete.MaxwellTrace

/-!
# Covariance of the matter condition after subtraction of the electromagnetic stress
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix hiding gram
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

namespace Gauge

open Observer

open Optics
open NullPenrose.ShearedFit.Tilt (gram gram_nonneg gram_zero gram_scale)

def matJ (u v k : Plane) (p b : ℝ) :=
  k - (2:ℝ) • (p • u - b • v)

def condition (M : M2) (u v k : Plane) (j e p b : ℝ) : Prop :=
  let j₀ := j - gram M u u
  let e₀ := e - (p^2+b^2)
  let k₀ := matJ u v k p b
  0 ≤ j₀ ∧ 0 ≤ e₀ ∧ gram M k₀ k₀ ≤ 4 * j₀ * e₀

def transportCost (M : M2) (k d : Plane) (s j e : ℝ) :=
  e - s * gram M k d + s^2 * j * gram M d d

variable (M : M2) (u v k d : Plane) (s j e p b : ℝ)

theorem dec_transport (hd : M.det ≠ 0) (hj : 0 ≤ j) (he : 0 ≤ e)
    (h : gram M k k ≤ 4*j*e) : 0 ≤ transportCost M k d s j e ∧
    gram M (k - (2*s*j) • d) (k - (2*s*j) • d) ≤ 4*j*transportCost M k d s j e := by
  have heq : 4*j*transportCost M k d s j e -
      gram M (k - (2*s*j) • d) (k - (2*s*j) • d) =
      4*j*e - gram M k k := by
    simp only [transportCost,gram,P_sub,P_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,dotProduct_comm (P _ d) (P _ k)]
    ring
  have hh := sub_nonneg.mpr h
  rw [← heq] at hh
  refine ⟨?_,sub_nonneg.mp hh⟩
  rcases hj.eq_or_lt with hz|hp
  · rw [← hz,mul_zero,zero_mul] at h
    have hk := gram_zero hd (h.antisymm (gram_nonneg _ _))
    simpa [transportCost,gram,hk,← hz] using he
  exact nonneg_of_mul_nonneg_right ((gram_nonneg _ _).trans (sub_nonneg.mp hh))
    (by positivity : 0 < 4*j)

lemma pythagoras (h : P M v = J (P M u)) :
    gram M u d ^ 2 + gram M v d ^ 2 = gram M u u * gram M d d := by
  simp [gram,h,J,dotProduct,Fin.sum_univ_two]
  ring

lemma complete (h : P M v = J (P M u)) :
    gram M u d • P M u + gram M v d • P M v = gram M u u • P M d := by
  ext i
  simp only [gram,h,dotProduct,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> simp [J] <;> ring

lemma cost_identity (h : P M v = J (P M u)) :
    transportCost M k d s j e - ((p - s*gram M u d)^2 + (b + s*gram M v d)^2) =
    transportCost M (matJ u v k p b) d s (j - gram M u u) (e - (p^2+b^2)) := by
  have hk : gram M (matJ u v k p b) d = gram M k d -
      2 * (p * gram M u d - b * gram M v d) := by
    simp only [gram,matJ,P_sub,P_smul,sub_dotProduct,smul_dotProduct,smul_eq_mul]
    ring
  unfold transportCost
  rw [hk]
  linear_combination -(s^2) * pythagoras M u v d h

lemma current_identity (h : P M v = J (P M u)) :
    P M (matJ u v (k - (2*s*j) • d) (p - s*gram M u d) (b + s*gram M v d)) =
    P M (matJ u v k p b - (2*s*(j - gram M u u)) • d) := by
  have hh := complete M u v d h
  simp only [matJ,P_sub,P_smul]
  ext i
  have hi := congrFun hh i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at hi ⊢
  linear_combination 2 * s * hi

lemma condition_tilt (hd : M.det ≠ 0) (hv : P M v = J (P M u))
    (h : condition M u v k j e p b) :
    condition M u v (k - (2*s*j) • d) j (transportCost M k d s j e)
      (p-s*gram M u d) (b+s*gram M v d) := by
  obtain ⟨hn,he,hb⟩ := h
  obtain ⟨h₁,h₂⟩ := dec_transport M (matJ u v k p b) d s _ _ hd hn he hb
  dsimp only [condition]
  rw [cost_identity M u v k d s j e p b hv]
  refine ⟨hn,h₁,?_⟩
  have heq := current_identity M u v k d s j p b hv
  unfold gram at h₂ heq ⊢
  rw [heq]
  exact h₂

lemma condition_rotate {f : ℝ} (hf : 0 < f) (a : ℝ) (h : condition M u v k j e p b) :
    condition (f • Turn.matrix a M) (Turn.vec a u) (Turn.vec a v) (Turn.vec a k)
      (j / f^2) e p b := by
  have hk : matJ (Turn.vec a u) (Turn.vec a v) (Turn.vec a k) p b =
      Turn.vec a (matJ u v k p b) := by
    simp only [matJ,Turn.vec_sub,Turn.vec_smul]
  obtain ⟨hn,he,hb⟩ := h
  dsimp only [condition]
  rw [hk,gram_scale _ _ hf,gram_scale _ _ hf,← sub_div]
  refine ⟨div_nonneg hn (sq_nonneg f),he,?_⟩
  exact (div_le_div_of_nonneg_right hb (sq_nonneg f)).trans_eq (by ring)

end Gauge

end Maxwell

end RN


end

end NullPenrose.ShearedFit
