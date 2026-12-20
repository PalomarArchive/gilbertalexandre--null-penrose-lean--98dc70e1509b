module

public import NullPenrose.ShearedComplete.ResolutionCross

/-!
# Vanishing shear and connection on the round observation section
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


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open scoped ContDiff

namespace Resolution

namespace Lens

variable (A : Lens)

lemma time_sum : (fun x => A.S.T x + A.u x) = fun _ => A.R := funext fun _ => A.terminal

lemma slope (x : V3) : tgrad A.S.T x = -tgrad A.u x := by
  have h := tgrad_add (A.smooth_time.of_le (by norm_num : 1 ≤ ∞)) (A.smooth.of_le (by norm_num))
  rw [A.time_sum,tgrad_const] at h
  exact eq_neg_of_add_eq_zero_left (congrFun h.symm x)

lemma lap_constant (c θ φ : ℝ) : lapS (fun _ => c) θ φ = 0 := by
  rw [lapS_div contDiff_const,tgrad_const]
  simp [divS]

lemma lap_time (θ φ : ℝ) : lapS A.S.T θ φ = -lapS A.u θ φ := by
  have h := lapS_add (A.smooth_time.of_le (by simp : 2 ≤ ∞)) A.hu θ φ
  rw [A.time_sum,lap_constant] at h
  linarith

lemma round (θ φ : ℝ) : A.S.rawKg θ φ = 1/A.R^2 := by
  change (1 - lapS (fun _ => Real.log A.R) θ φ)/A.R^2 = _
  rw [lap_constant,sub_zero]

lemma velocity (x : V3) :
    radial A.S.q (A.S.T x,x) = (2*A.R) • ContinuousLinearMap.id ℝ V3 := by
  change radial A.family.q _ = _
  rw [A.family.radial_q]
  change (2*(A.S.T x + A.u x)) • _ = _
  rw [A.terminal]

lemma shear (w : ℝ × ℝ) :
    skyBlock (radial A.S.q) w (A.S.T (nVec w.1 w.2)) = (2*A.R) • (1:M2) := by
  rw [skyBlock,A.velocity,block_smul,block_identity (axes_frame w)]

lemma at_end (x : V3) : A.W (A.S.T x,x) = (-1 / A.R) • tgrad A.u x := by
  rw [A.W_value (by rw [A.terminal]; exact A.below),A.terminal]

lemma zero_connection : A.S.rawZ A.W = fun _ => 0 := by
  have he : tgrad A.S.R = 0 := tgrad_const A.R
  funext x
  have hd (v : V3) : dual ((2*A.R) • ContinuousLinearMap.id ℝ V3) v = (2*A.R) • v := by
    funext i
    simp [dual_apply,Screen.trans,smul_dotProduct]
  dsimp only [ScreenMetric.rawZ]
  rw [he,Pi.zero_apply,smul_zero,add_zero,A.velocity,hd,A.at_end,A.slope,
    ← neg_one_smul ℝ (tgrad A.u x)]
  simp only [CapFamily.tproj_smul,smul_smul]
  change _ - (1/(2*A.R^2) * (2*A.R * (-1))) • _ = _
  rw [show 1/(2*A.R^2) * (2*A.R * (-1)) = -1 / A.R by field_simp [A.R_pos.ne'],sub_self]

end Lens

end Resolution

end

end NullPenrose.ShearedFit
