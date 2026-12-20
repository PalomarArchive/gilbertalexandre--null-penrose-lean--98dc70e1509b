module

public import NullPenrose.ShearedComplete.D3Est

/-!
# Uniform control of ambient columns on a complete smooth sheet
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


namespace Residual

variable (B : Residual) {u : V3 → ℝ}

lemma growth (hu : ContDiff ℝ 2 u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, 0 ≤ s → ∀ x ∈ S2, ‖B.C u s x‖ ≤ M*(s+1) := by
  obtain ⟨A,hA⟩ := isCompact_S2.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨L,hL⟩ := B.bound _ isCompact_S2
  refine ⟨1+|A|+|L|,by positivity,fun s hs x hx => ?_⟩
  rw [C]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,ContinuousLinearMap.norm_id,mul_one]
  have he := norm_add_le s (u x)
  rw [Real.norm_of_nonneg hs] at he
  nlinarith [hA x hx,(hL s hs x hx).1,le_abs_self A,le_abs_self L,
    mul_nonneg hs (abs_nonneg A),mul_nonneg hs (abs_nonneg L)]

lemma C_smooth (hu : ContDiff ℝ 2 u) : ContDiff ℝ 2 (B.C u).uncurry := by
  exact (contDiff_fst.add (hu.comp contDiff_snd)).smul contDiff_const |>.add B.hD

lemma C_fixed (hu : ContDiff ℝ 2 u) (s : ℝ) : ContDiff ℝ 2 (B.C u s) :=
  (B.C_smooth hu).comp (contDiff_const.prodMk contDiff_id)


lemma derivative_bound (hu : ContDiff ℝ 2 u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, 0 ≤ s → ∀ x ∈ S2, ‖fderiv ℝ (B.C u s) x‖ ≤ M := by
  let I := ContinuousLinearMap.id ℝ V3
  let F (x : V3) := u x • I
  have hf : ContDiff ℝ 2 F := hu.smul contDiff_const
  obtain ⟨A,hA⟩ := isCompact_S2.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨L,hL⟩ := B.bound _ isCompact_S2
  refine ⟨|A|+|L|,by positivity,fun s hs x hx => ?_⟩
  have hd : ContDiff ℝ 2 (fun y => B.D (s,y)) :=
    B.hD.comp (contDiff_const.prodMk contDiff_id)
  have he : B.C u s = fun y => s • I + (F y + B.D (s,y)) := by
    funext y
    simp only [C,F,I,add_smul,add_assoc]
  have hj := ((hf.differentiable (by norm_num) x).hasFDerivAt.fun_add
    (hd.differentiable (by norm_num) x).hasFDerivAt).const_add (s • I)
  rw [he,hj.fderiv]
  exact (norm_add_le _ _).trans
    (add_le_add ((hA x hx).trans (le_abs_self _))
      ((hL s hs x hx).2.1.trans (le_abs_self _)))


lemma col_turn (hu : ContDiff ℝ 2 u) {θ : Voltage} (Z : Test θ) (ω : Angle) (s : ℝ) :
    L (Momentum.jet (Z.basis ω) (sky ω) (B.C u s)) =
      Turn.vec (Z.angle ω) (B.col u ω s) :=
  Turn.jet_turn (Z.angle ω) (axes_frame ω) (B.C_smooth hu) s

lemma col_bound (hu : ContDiff ℝ 2 u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω s, 0 ≤ s → ∀ i, |B.col u ω s i| ≤ M := by
  obtain ⟨C,hp,hC⟩ := B.derivative_bound hu
  exact ⟨6*C,by positivity,fun ω s hs i =>
    (columns_bound (axes_frame ω) (B.C u s) i).trans
      (mul_le_mul_of_nonneg_left (hC s hs _ (nVec_dot_self _ _)) (by norm_num))⟩

end Residual

end RN


end

end NullPenrose.ShearedFit
