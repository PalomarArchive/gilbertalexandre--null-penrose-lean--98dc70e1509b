module

public import NullPenrose.ShearedComplete.RNJacobi
public import NullPenrose.ShearedComplete.RNCoercive

/-!
# Reciprocal-coframe variables for the charged Picone identity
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


open NullPenrose.GeneralCoframeReduction (hasDerivAt_conj hasDerivAt_re plus_ofPM minus_ofPM)

def pair (x y : ℂ) := ((starRingEnd ℂ) x * y).re

lemma pair_diff {x y : ℝ → ℂ} {x' y' : ℂ} {s : ℝ}
    (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) :
    HasDerivAt (fun t => pair (x t) (y t))
      (pair x' (y s) + pair (x s) y') s := by
  exact hasDerivAt_re ((hasDerivAt_conj hx).mul hy)

lemma pair_self (x : ℂ) : pair x x = Complex.normSq x :=
  GeneralCoframeReduction.re_conj_mul_self _

lemma pair_flip (x y : ℂ) : pair x y = pair y x := by simp [pair]; ring

lemma pair_real_left (x y : ℂ) (c : ℝ) :
    pair ((c:ℂ) * x) y = c * pair x y := by simp [pair]; ring

lemma pair_real_right (x y : ℂ) (c : ℝ) :
    pair x ((c:ℂ) * y) = c * pair x y := by
  rw [pair_flip,pair_real_left,pair_flip]

lemma normSq_real_mul (c : ℝ) (x : ℂ) :
    Complex.normSq ((c:ℂ)*x) = c^2 * Complex.normSq x := by
  rw [map_mul,Complex.normSq_ofReal,pow_two]

lemma normSq_minus_real (c : ℝ) (x y : ℂ) :
    Complex.normSq (x - c*y) =
      Complex.normSq x + c^2 * Complex.normSq y - 2*c*pair y x := by
  rw [Complex.normSq_sub,normSq_real_mul,mul_comm x]
  change _ + _ - 2 * pair _ _ = _
  rw [pair_real_left]
  ring

lemma normSq_plus_real (c : ℝ) (x y : ℂ) :
    Complex.normSq (x + c*y) =
      Complex.normSq x + c^2 * Complex.normSq y + 2*c*pair y x := by
  rw [Complex.normSq_add,normSq_real_mul,mul_comm x]
  change _ + _ + 2 * pair _ _ = _
  rw [pair_real_left]
  ring


lemma normSq_frame (a b a' b' v v' : ℂ)
    (hc : ((starRingEnd ℂ) a * a' - (starRingEnd ℂ) b * b').im = 0) :
    Complex.normSq (a' * v + a * v') - Complex.normSq (b' * v + b * v') =
      (Complex.normSq a' - Complex.normSq b') * Complex.normSq v +
      2 * ((starRingEnd ℂ) a * a' - (starRingEnd ℂ) b * b').re * pair v v' +
      (Complex.normSq a - Complex.normSq b) * Complex.normSq v' := by
  have hx : (a' * v * (starRingEnd ℂ) (a * v')).re -
      (b' * v * (starRingEnd ℂ) (b * v')).re =
      ((starRingEnd ℂ) a * a' - (starRingEnd ℂ) b * b').re * pair v v' := by
    rw [← Complex.sub_re,map_mul,map_mul]
    rw [show a' * v * ((starRingEnd ℂ) a * (starRingEnd ℂ) v') -
      b' * v * ((starRingEnd ℂ) b * (starRingEnd ℂ) v') =
        ((starRingEnd ℂ) a * a' - (starRingEnd ℂ) b * b') * ((starRingEnd ℂ) v' * v)
      by ring,Complex.mul_re,hc,zero_mul,sub_zero,pair_flip]
    rfl
  simp only [Complex.normSq_add,map_mul Complex.normSq]
  linear_combination 2 * hx

namespace Beam

variable (N : Beam) {s : ℝ}

def dh (s : ℝ) : ℂ := -(N.weight s : ℂ) * N.PC s
def v (s : ℝ) : ℂ := N.h₀ s / N.X.α s
def v₁ (s : ℝ) : ℂ := (N.dh s - N.X.α₁ s * N.v s) / N.X.α s
def m (s : ℝ) : ℂ := N.X.β s * N.v s
def m₁ (s : ℝ) : ℂ := N.X.β₁ s * N.v s + N.X.β s * N.v₁ s
def π₀ (s : ℝ) : ℂ := N.G s * N.v s

lemma v_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) : HasDerivAt N.v (N.v₁ s) s := by
  have ha := N.X.α_ne hs.le
  refine ((N.h₀_diff hs hn).div (N.X.hα s hs hn) ha).congr_deriv ?_
  unfold v₁ v dh
  field_simp

lemma m_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) : HasDerivAt N.m (N.m₁ s) s :=
  (N.X.hβ s hs hn).mul (N.v_diff hs hn)

lemma v_eq (hs : 0 ≤ s) : N.X.α s * N.v s = N.h₀ s := mul_div_cancel₀ _ (N.X.α_ne hs)
lemma v₁_eq (hs : 0 ≤ s) :
    N.X.α₁ s * N.v s + N.X.α s * N.v₁ s = N.dh s := by
  rw [v₁,mul_div_cancel₀ _ (N.X.α_ne hs),add_sub_cancel]

lemma v_cont : ContinuousOn N.v (Ici 0) :=
  N.h₀_cont.div N.X.continuousOn_α (fun _ hs => N.X.α_ne hs)

lemma m_cont : ContinuousOn N.m (Ici 0) := N.X.continuousOn_β.mul N.v_cont

lemma π₀_cont : ContinuousOn N.π₀ (Ici 0) :=
  (Complex.continuous_ofReal.comp_continuousOn N.G_cont).mul N.v_cont


def QA (s : ℝ) := N.weight s * Complex.normSq (N.PC s)
def QM (s : ℝ) := N.inverseWeight s * Complex.normSq (N.m₁ s)

lemma QA_eq (hs : 0 < s) :
    N.QA s = N.inverseWeight s * Complex.normSq (N.dh s) := by
  rw [QA,dh,neg_mul,Complex.normSq_neg,normSq_real_mul]
  linear_combination -(N.weight s * Complex.normSq (N.PC s)) * N.inverseWeight_mul hs

lemma frame (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    N.QA s - N.QM s =
      N.inverseWeight s * ((N.Dm s).det * Complex.normSq (N.v s) +
        2 * N.X.P s * pair (N.v s) (N.v₁ s) + N.ρ s * Complex.normSq (N.v₁ s)) := by
  obtain ⟨_,_,_,_,_,hc⟩ := N.X.second_off hs hn
  rw [N.QA_eq hs,QM,← mul_sub,← N.v₁_eq hs.le,m₁,normSq_frame _ _ _ _ _ _ hc]
  rw [Matrix2x2.det_eq,Dm,D3Ray.Dm,plus_ofPM,minus_ofPM]
  rfl

end Beam

end RN


end

end NullPenrose.ShearedFit
