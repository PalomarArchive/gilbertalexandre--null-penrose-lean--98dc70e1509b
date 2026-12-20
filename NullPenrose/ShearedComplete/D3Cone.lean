module

public import NullPenrose.ShearedComplete.D3Turn
public import NullPenrose.ShearedComplete.MaxwellSquares

/-!
# Uncharged matter square and its equality case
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


def uncharged : Voltage := ⟨0,le_rfl,zero_le_one⟩

lemma sq_nonnegative (w : Plane) : 0 ≤ sq w := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma sq_zero_iff {w : Plane} : sq w = 0 ↔ w = 0 := by
  constructor
  · intro h
    unfold sq at h
    ext i
    fin_cases i
    · change w 0 = 0
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 1)])
    · change w 1 = 0
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0)])
  · rintro rfl
    simp [sq]

structure Cone (M : M2) (J : Plane) (j e : ℝ) : Prop where
  det : 0 < M.det
  focus : 0 ≤ j
  energy : 0 ≤ e
  bound : sq (displacement M J) ≤ 4 * j * e

def source (M : M2) (J V : Plane) (j e f : ℝ) (π₀ : ℂ) :=
  remaining M J V e j + M.det * j * Complex.normSq ((f:ℂ) + π₀) / f

lemma source_eq (M : M2) (J V row : Plane) (j e f : ℝ) (π₀ : ℂ) (hf : 0 < f) :
    chargeTerms M 0 J V row j e f 0 0 π₀ = source M J V j e f π₀ := by
  simp [chargeTerms,source,insertRow,coupling,wedge,Complex.normSq_apply]
  field_simp
  ring

namespace Cone

variable {M : M2} {J : Plane} {j e : ℝ} (h : Cone M J j e)

include h

lemma momentum : sq (P M J) ≤ 4 * M.det^2 * j * e := by
  have hd := h.det
  have he := h.bound
  rw [displacement,sq,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at he
  field_simp at he
  unfold sq
  linarith

lemma remaining_nonneg (V : Plane) : 0 ≤ remaining M J V e j :=
  Maxwell.nonnegative h.det.le h.focus h.energy h.momentum V

lemma source_nonneg (V : Plane) {f : ℝ} (π₀ : ℂ) (hf : 0 < f) :
    0 ≤ source M J V j e f π₀ :=
  add_nonneg (h.remaining_nonneg V)
    (div_nonneg (mul_nonneg (mul_nonneg h.det.le h.focus) (Complex.normSq_nonneg _)) hf.le)

lemma mixed_zero (hj : j = 0) : J = 0 := by
  have hq := h.momentum
  rw [hj,mul_zero,zero_mul] at hq
  have hz := sq_zero_iff.mp (hq.antisymm (sq_nonnegative _))
  apply P_injective h.det.ne'
  rw [hz,P_eq,Matrix.mulVec_zero]

lemma source_zero (V : Plane) {f : ℝ} (hf : 0 < f) (hz : source M J V j e f 0 = 0) :
    j = 0 ∧ e = 0 ∧ J = 0 := by
  rw [source,add_zero,Complex.normSq_ofReal] at hz
  have hj : j = 0 := by
    refine h.focus.eq_or_lt.elim Eq.symm (fun hp => False.elim ?_)
    have h₁ : 0 < M.det * j * (f*f) / f := by have := h.det; positivity
    exact (add_pos_of_nonneg_of_pos (h.remaining_nonneg V) h₁).ne' hz
  have hJ := h.mixed_zero hj
  simp [remaining,hj,hJ,P] at hz
  exact ⟨hj,hz.resolve_left h.det.ne',hJ⟩

end Cone


lemma Complete.cone_rotated {S : Complete} (h : S.Laws) (ω : Angle) (a : ℝ)
    {s : ℝ} (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    Cone (((S.X ω).rotated a).M s) (Turn.vec a (S.mixed ω s))
      ((S.X ω).j s) (S.e (s,sky ω)) := by
  obtain ⟨he,hc⟩ := h.cone ω s hs hn
  refine ⟨?_,(S.X ω).hj0 s hs.le,he,?_⟩
  · rw [D3Ray.M_det,D3Ray.rotated_ρ]
    exact (S.X ω).ρ_pos hs.le
  · rw [D3Ray.rotated_displacement]
    exact hc

end RN


end

end NullPenrose.ShearedFit
