module

public import NullPenrose.ShearedComplete.ResolutionScreen

/-!
# Smooth level pressure through the first cut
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

lemma smooth_time : ContDiff ℝ ∞ A.S.T := contDiff_const.sub A.smooth

lemma smooth_screen : ContDiff ℝ ∞ A.S.q :=
  ((contDiff_fst.add (A.smooth.comp contDiff_snd)).pow 2).smul contDiff_const

lemma smooth_gradient : ContDiff ℝ ∞ (tgrad A.u) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ A.u) := A.smooth.fderiv_right (by simp)
  have h : ContDiff ℝ ∞ (grad A.u) :=
    contDiff_pi.mpr fun _ => hd.clm_apply contDiff_const
  exact contDiff_tproj contDiff_id h

lemma smooth_log : ContDiff ℝ ∞ A.L := by
  have h : ContDiff ℝ ∞ fun t : ℝ => smoothTransition (4 * t - 1) :=
    (smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)
  have hf : ContDiff ℝ ∞ Fid := (contDiff_id.mul h).add ((contDiff_const.sub h).div_const 4)
  exact (contDiff_const.mul
    (hf.comp ((contDiff_fst.add (A.smooth.comp contDiff_snd)).div_const A.ρ))).log
    (fun _ => (mul_pos A.hρ (Fid_pos _)).ne')

lemma smooth_electric : ContDiff ℝ ∞ A.P :=
  (A.field.comp contDiff_snd).div ((contDiff_exp.comp A.smooth_log).pow 2)
    (fun _ => pow_ne_zero _ (exp_pos _).ne')

lemma smooth_connection : ContDiff ℝ ∞ A.W :=
  (contDiff_exp.comp (contDiff_const.mul A.smooth_log)).smul
    ((contDiff_fst.add (A.smooth.comp contDiff_snd)).neg.smul
      (A.smooth_gradient.comp contDiff_snd))

def intensity (x : V3) := A.G x ^ 2 + tgrad A.u x ⬝ᵥ tgrad A.u x

def pressure (z : Base) : ℝ :=
  let r := exp (A.L z)
  let u := exp (A.L (0,z.2))
  (-z.1 + A.ν*(u^3-r^3) + A.intensity z.2 * (1/u - 1/r))/r^2

lemma smooth_pressure : ContDiff ℝ ∞ A.pressure := by
  have hr := contDiff_exp.comp A.smooth_log
  have hu : ContDiff ℝ ∞ (fun z : Base => exp (A.L (0,z.2))) :=
    hr.comp (contDiff_const.prodMk contDiff_snd)
  have hi : ContDiff ℝ ∞ A.intensity :=
    (A.field.pow 2).add (contDiff_dot A.smooth_gradient A.smooth_gradient)
  refine ((contDiff_fst.neg.add (contDiff_const.mul ((hu.pow 3).sub (hr.pow 3)))).add
    ((hi.comp contDiff_snd).mul ((contDiff_const.div hu ?_).sub
      (contDiff_const.div hr ?_)))).div (hr.pow 2) ?_
  · exact fun _ => (exp_pos _).ne'
  · exact fun _ => (exp_pos _).ne'
  exact fun _ => pow_ne_zero _ (exp_pos _).ne'

lemma initial (x : V3) : A.pressure (0,x) = 0 := by simp [pressure]

lemma pressure_value {x : V3} (hx : x ∈ S2) {s : ℝ} (hs : 0 ≤ s) :
    A.pressure (s,x) = (-s + A.ν*(A.u x^3-(s+A.u x)^3) +
      A.intensity x * (1/A.u x - 1/(s+A.u x)))/(s+A.u x)^2 := by
  dsimp only [pressure]
  rw [A.rad_eq (by linarith [(A.inside_at hx).1]),
    A.rad_eq (by linarith [(A.inside_at hx).1]),zero_add]

end Lens

end Resolution

end

end NullPenrose.ShearedFit
