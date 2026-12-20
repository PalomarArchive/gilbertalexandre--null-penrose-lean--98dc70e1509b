module

public import NullPenrose.ShearedComplete.RNWronskian

/-!
# The strictly positive optical potential up to the extremal horizon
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


lemma potential_id (θ : Voltage) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    (k θ a r * r)^2 * r^4 =
      ((1-θ.val^2)*a)^2 + 4 * charge θ a ^ 2 * f θ a r := by
  rw [f_expand]
  unfold charge k mass2
  unfold charge
  field_simp
  ring

namespace Beam

variable (N : Beam) {s : ℝ}

def Θ (s : ℝ) : ℝ :=
  3 * ((1-N.θ.val^2) * N.a)^2 / (4 * N.r s ^ 4 * N.F s ^ 3) +
    2 * N.q s ^ 2 / N.F s ^ 2

lemma Θ_pos (hs : 0 < s) : 0 < N.Θ s := by
  have hr : 0 < N.r s := N.h.pos hs.le
  have hf := N.F_pos hs
  have ha := N.h.ha
  unfold Θ
  by_cases hθ : N.θ.val = 0
  · rw [hθ,zero_pow (by norm_num : 2 ≠ 0),sub_zero,one_mul]
    positivity
  · have hq : N.q s ≠ 0 := div_ne_zero (mul_ne_zero hθ ha.ne') (pow_ne_zero _ hr.ne')
    positivity

lemma Θ_formula (hs : 0 < s) :
    N.Θ s = 3 * (N.F₁ s ^ 2 + N.y * N.κ s ^ 2 * N.F s) / (4 * N.F s ^ 3) -
      N.q s ^ 2 / N.F s ^ 2 := by
  have hr : 0 < N.r s := N.h.pos hs.le
  have hf := N.F_pos hs
  have hg : N.G s ^ 2 = N.r s ^ 2 - N.y * N.F s := N.h.g_sq hs.le
  have he : (N.κ s * N.r s)^2 * N.r s^4 =
      ((1-N.θ.val^2)*N.a)^2 + 4 * charge N.θ N.a ^ 2 * N.F s :=
    potential_id N.θ N.a hr
  have hq : N.q s = charge N.θ N.a / N.r s ^ 2 := rfl
  rw [Θ,hq,N.F₁_eq,mul_pow (N.κ s) (N.G s),hg]
  field_simp
  linear_combination -3 * he

def shift (s : ℝ) : ℝ := N.F₁ s / (2 * N.F s) - N.G₁ s / N.G s
def inverseWeight (s : ℝ) : ℝ := N.G s ^ 2 / N.F s

lemma inverseWeight_pos (hs : 0 < s) : 0 < N.inverseWeight s :=
  div_pos (pow_pos (N.G_pos hs.le) _) (N.F_pos hs)

lemma inverseWeight_mul (hs : 0 < s) : N.inverseWeight s * N.weight s = 1 := by
  unfold inverseWeight weight
  field_simp [(N.G_pos hs.le).ne',(N.F_pos hs).ne']


lemma inverseWeight_diff (hs : 0 < s) :
    HasDerivAt N.inverseWeight (-2 * N.shift s * N.inverseWeight s) s := by
  have hg := N.G_pos hs.le
  have hf := N.F_pos hs
  refine (((N.G_diff hs.le).pow 2).div (N.F_diff hs.le) hf.ne').congr_deriv ?_
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,inverseWeight,shift]
  field_simp
  ring

lemma U (hs : 0 ≤ s) :
    N.F₂ s / 2 + 3 * N.y * N.κ s ^ 2 / 4 =
      N.F s * N.Λ s - N.κ s * N.G₁ s + N.q s ^ 2 :=
  N.h.U hs

lemma shift_diff (hs : 0 < s) :
    HasDerivAt N.shift (N.shift s ^ 2 - N.Θ s * N.F s) s := by
  have hg := N.G_pos hs.le
  have hf := N.F_pos hs
  refine (((N.F₁_diff hs.le).div ((N.F_diff hs.le).const_mul 2)
      (by positivity)).sub ((N.G₁_diff hs.le).div (N.G_diff hs.le) hg.ne')).congr_deriv ?_
  rw [N.Θ_formula hs,shift,N.F₁_eq]
  field_simp
  linear_combination 16 * N.F s * N.G s ^ 2 * N.U hs.le

end Beam

end RN


end

end NullPenrose.ShearedFit
