module

public import NullPenrose.ShearedComplete.RNOpticalField

/-!
# Charged Picone identity and nonnegative optical remainder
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


namespace Beam

variable (N : Beam) {s : ℝ}

/-- The optical derivative and potential terms. -/
def optical (s : ℝ) :=
  N.inverseWeight s * N.ρ s * Complex.normSq (N.v₁ s - N.shift s * N.v s) +
    N.Θ s * N.ρ s * Complex.normSq (N.π₀ s)

def focused (s : ℝ) :=
  N.ρ s * (N.j s / N.F s * Complex.normSq (N.π₀ s))

def pflux (s : ℝ) :=
  N.inverseWeight s * (N.X.P s + N.ρ s * N.shift s) * Complex.normSq (N.v s)

lemma optical_lower (hs : 0 < s) :
    N.Θ s * N.ρ s * Complex.normSq (N.π₀ s) ≤ N.optical s :=
  le_add_of_nonneg_left
    (mul_nonneg (mul_pos (N.inverseWeight_pos hs) (N.ρ_pos hs.le)).le
      (Complex.normSq_nonneg _))

lemma optical_nonneg (hs : 0 < s) : 0 ≤ N.optical s :=
  (mul_nonneg (mul_pos (N.Θ_pos hs) (N.ρ_pos hs.le)).le
    (Complex.normSq_nonneg _)).trans (N.optical_lower hs)

lemma focused_eq (s : ℝ) :
    N.focused s = N.inverseWeight s * N.ρ s * N.j s * Complex.normSq (N.v s) := by
  rw [focused,π₀,normSq_real_mul,inverseWeight]
  ring

lemma optical_eq (hs : 0 < s) :
    N.optical s = N.inverseWeight s * N.ρ s *
      (Complex.normSq (N.v₁ s) - 2 * N.shift s * pair (N.v s) (N.v₁ s) +
        (N.shift s ^ 2 + N.Θ s * N.F s) * Complex.normSq (N.v s)) := by
  have he : N.inverseWeight s * N.F s = N.G s ^ 2 :=
    div_mul_cancel₀ _ (N.F_pos hs).ne'
  rw [optical,normSq_minus_real,π₀,normSq_real_mul,← he]
  ring

/-- Changing variables by the complex linear component of the physical
coframe absorbs its shear without differentiating singular values. -/
lemma picone_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    HasDerivAt N.pflux (N.QA s - N.QM s - N.optical s - N.focused s) s := by
  have hρ : HasDerivAt N.ρ (2 * N.X.P s) s := N.X.hasDerivAt_ρ hs hn
  have hP := (N.P_diff hs hn).add (hρ.mul (N.shift_diff hs))
  refine (((N.inverseWeight_diff hs).mul hP).mul
    (Picone.hasDerivAt_normSq (N.v_diff hs hn))).congr_deriv ?_
  rw [N.frame hs hn,N.optical_eq hs,N.focused_eq]
  simp only [Pi.add_apply,Pi.mul_apply, pair]
  ring


def cross (s : ℝ) :=
  -pair (N.h₀ s) (N.PC s) + pair (N.m s) (N.Z s)

def source (s : ℝ) :=
  N.ρ s * pair (N.π₀ s) (coupling (N.ε s) (N.j s) (N.C s))

lemma source_eq (hs : 0 ≤ s) {p z : ℂ}
    (he : (starRingEnd ℂ) (N.X.α s) * p - (starRingEnd ℂ) (N.X.β s) * z =
      -(N.G s : ℂ) * N.ρ s * coupling (N.ε s) (N.j s) (N.C s)) :
    pair (N.h₀ s) p - pair (N.m s) z = -N.source s := by
  rw [← N.v_eq hs,m,pair,pair,← Complex.sub_re,map_mul,map_mul]
  rw [show (starRingEnd ℂ) (N.X.α s) * (starRingEnd ℂ) (N.v s) * p -
      (starRingEnd ℂ) (N.X.β s) * (starRingEnd ℂ) (N.v s) * z =
    -(N.ρ s : ℂ) * ((starRingEnd ℂ) (N.π₀ s) *
      coupling (N.ε s) (N.j s) (N.C s)) by
      rw [π₀,map_mul,Complex.conj_ofReal]
      linear_combination (starRingEnd ℂ) (N.v s) * he]
  rw [neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
  rfl

lemma cross_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    HasDerivAt N.cross (N.QA s + pair (N.m₁ s) (N.Z s) + N.source s) s := by
  obtain ⟨p,z,hp,hz,he⟩ := N.slots hs hn
  refine ((pair_diff (N.h₀_diff hs hn) hp).neg.add
    (pair_diff (N.m_diff hs hn) hz)).congr_deriv ?_
  simp only [← Complex.ofReal_neg, pair_real_left,pair_self,QA]
  linear_combination - N.source_eq hs.le he

def δ := N.ζ / N.L
def tune (s : ℝ) := 2 * pair N.δ (N.h₀ s) - N.l s * Complex.normSq N.δ

lemma tune_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    HasDerivAt N.tune
      (-2*N.weight s * pair N.δ (N.PC s) - N.weight s * Complex.normSq N.δ) s := by
  refine (((pair_diff (hasDerivAt_const s N.δ) (N.h₀_diff hs hn)).const_mul 2).sub
    ((N.l_diff hs.le).mul_const _)).congr_deriv ?_
  rw [← Complex.ofReal_neg,pair_real_right, show pair 0 (N.h₀ s) = 0 by simp [pair]]
  ring

def dir (s : ℝ) := N.inverseWeight s * Complex.normSq
  (N.m₁ s + N.weight s * N.Z s)

lemma dir_nonneg (hs : 0 < s) : 0 ≤ N.dir s :=
  mul_nonneg (N.inverseWeight_pos hs).le (Complex.normSq_nonneg _)

lemma dir_eq (hs : 0 < s) :
    N.dir s = N.QM s + N.weight s * Complex.normSq (N.Z s) +
      2 * pair (N.m₁ s) (N.Z s) := by
  rw [dir,normSq_plus_real,pair_flip,QM]
  linear_combination (N.weight s * Complex.normSq (N.Z s) +
    2 * pair (N.m₁ s) (N.Z s)) * N.inverseWeight_mul hs

def concomitant (s : ℝ) := N.pflux s - 2*N.cross s + N.tune s

lemma optical_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    HasDerivAt N.concomitant (-(N.weight s * (N.Φ s).det) - N.dir s - N.optical s -
      N.focused s - 2 * N.source s) s := by
  refine (((N.picone_diff hs hn).sub ((N.cross_diff hs hn).const_mul 2)).add
    (N.tune_diff hs hn)).congr_deriv ?_
  have he : Complex.normSq (plus (N.Φ s)) =
      Complex.normSq (N.PC s) + Complex.normSq N.δ + 2*pair N.δ (N.PC s) := by
    conv => lhs; rw [show plus (N.Φ s) = N.PC s + N.δ from (sub_add_cancel _ _).symm]
    rw [Complex.normSq_add,mul_comm (N.PC s)]
    rfl
  rw [N.dir_eq hs,Matrix2x2.det_eq,he,QA,Z]
  ring

end Beam

end RN


end

end NullPenrose.ShearedFit
