module

public import NullPenrose.ShearedComplete.AtomIntegral

/-!
# Homogeneous first-jet estimates for compact C¹ amplitudes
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


namespace Atom


variable {A : Arg → ℝ → ℝ}

lemma slice_diff (hA : ContDiff ℝ 1 A.uncurry) (p : Arg) (s : ℝ) :
    DifferentiableAt ℝ (fun q => A q s) p :=
  (hA.differentiable one_ne_zero (p,s)).comp (g := A.uncurry) p
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p s).differentiableAt

lemma dilate_slice_diff (hA : ContDiff ℝ 1 A.uncurry) {d m : ℝ}
    (he : ∀ p s, A (dilate d p) s = m * A p s) (p q : Arg) (s : ℝ) :
    fderiv ℝ (fun z => A z s) (dilate d p) (dilate d q) =
      m * fderiv ℝ (fun z => A z s) p q := by
  have hl : HasDerivAt (fun t : ℝ => dilate d (p + t • q)) (dilate d q) 0 := by
    refine (line_deriv (dilate d p) (dilate d q)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp [dilate, smul_add, smul_comm d t]
  have hu := (slice_diff hA (dilate d p) s).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  have hv := (slice_diff hA p s).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0:ℝ) (line_deriv p q) (by simp)
  exact hu.unique ((hv.const_mul m).congr_of_eventuallyEq
    (Eventually.of_forall fun t => he _ _))


lemma bounded (hA : ContDiff ℝ 1 A.uncurry) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ BoundedAmplitude (fun _ => R) A C := by
  have ht : Continuous (Tail.angular A).uncurry := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨p,s⟩
    exact (Tail.angular_smooth (n := 0) (by rw [zero_add]; exact hA.contDiffAt)).continuousAt
  have hk := (isCompact_closedBall (0:Arg) 1).prod (isCompact_Icc (a := 0) (b := R))
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn hA.continuous.continuousOn
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn ht.continuousOn
  refine ⟨max 0 (max a b),le_max_left _ _,fun p hp s hs => ?_⟩
  have hx : (p,s) ∈ Metric.closedBall (0:Arg) 1 ×ˢ Icc (0:ℝ) R := ⟨by simpa using hp,hs⟩
  rw [← Real.norm_eq_abs]
  refine ⟨(ha _ hx).trans (by simp),fun q hq => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((Tail.angular A p s).le_opNorm q).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hq).trans ((hb _ hx).trans (by simp)))

end Atom

end RN


end

end NullPenrose.ShearedFit
