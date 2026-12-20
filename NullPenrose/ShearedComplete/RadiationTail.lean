module

public import NullPenrose.ShearedComplete.RadiationData
public import NullPenrose.ShearedComplete.RNTail

/-!
# Complete Maxwell current in a fixed comparison frame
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


namespace Radiation

variable (A : Radiation) (h : A.Regular) {θ : Voltage} (Z : Test θ) (ω : Angle)

include h in
lemma size : ∃ C : ℝ, ∀ s, 0 ≤ s → ∀ x ∈ S2, (1+s)*‖A.star (s,x)‖ ≤ C := by
  obtain ⟨C,_,hC⟩ := h.bound.bound _ isCompact_S2
  refine ⟨C,fun s hs x hx => ?_⟩
  have h₁ := (hC s hs x hx).val
  rw [weighted,norm_smul,Real.norm_of_nonneg (add_nonneg zero_le_one hs)] at h₁
  exact h₁

def tail : TailCurrent where
  field := A.rotated Z ω
  continuous := by
    apply continuous_pi
    intro i
    exact (h.smooth.continuous.comp
      (continuous_id.prodMk continuous_const)).dotProduct continuous_const
  bounded := by
    intro i
    obtain ⟨C,hC⟩ := A.size h
    refine ⟨3*C,fun s hs => ?_⟩
    rw [Real.norm_eq_abs]
    refine (dot_bound (unit_basis (hat_frame Z.b ω.1 ω.2) i)).trans ?_
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right hs)).trans (hC s hs _ (nVec_dot_self _ _))) (by norm_num)

end Radiation

end RN


end

end NullPenrose.ShearedFit
