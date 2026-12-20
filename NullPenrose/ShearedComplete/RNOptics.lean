module

public import NullPenrose.ShearedComplete.RNSkyTerm
public import NullPenrose.ShearedComplete.RNBounds

/-!
# Radial optical identities for all charged horizons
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

variable {θ : Voltage} {a y s r : ℝ}

def g'Y (θ : Voltage) (a y s : ℝ) := 1 - y * kY θ a y s / 2
def lamY (θ : Voltage) (a y s : ℝ) := y * tidal θ a (R θ a y s)
def qY (θ : Voltage) (a y s : ℝ) := q₀ θ a (R θ a y s)
def f'Y (θ : Voltage) (a y s : ℝ) := kY θ a y s * gY θ a y s
def f''Y (θ : Voltage) (a y s : ℝ) :=
  -(2 * tidal θ a (R θ a y s) * gY θ a y s^2) + kY θ a y s * g'Y θ a y s

lemma f_expand (θ : Voltage) (a r : ℝ) :
    f θ a r = 1 - mass2 θ a / r + charge θ a^2 / r^2 := by
  unfold f factor charge mass2
  ring

lemma f_diff_R (θ : Voltage) (a : ℝ) (hr : 0 < r) :
    HasDerivAt (f θ a) (k θ a r * r) r := by
  simp_rw [show f θ a = fun t => 1 - mass2 θ a / t + charge θ a^2 / t^2
    from funext (f_expand θ a)]
  refine ((((hasDerivAt_const r (mass2 θ a)).div (hasDerivAt_id' r) hr.ne').const_sub 1).add
    ((hasDerivAt_const r (charge θ a^2)).div ((hasDerivAt_id' r).pow 2)
      (pow_ne_zero _ hr.ne'))).congr_deriv ?_
  simp only [Pi.pow_apply,k]
  field_simp
  ring

lemma k_nonneg (θ : Voltage) (ha : 0 < a) (hr : a ≤ r) : 0 ≤ k θ a r := by
  have h := ha.trans_le hr
  have hq : 2*charge θ a ^ 2 ≤ mass2 θ a * a := by
    unfold charge mass2
    nlinarith [mul_le_mul_of_nonneg_right (voltage_sq θ) (sq_nonneg a)]
  have he := hq.trans (mul_le_mul_of_nonneg_left hr (mass_bounds θ ha).1)
  unfold k
  field_simp
  linarith

namespace Sub

variable (h : Sub θ a y)
include h

lemma g_sq (hs : 0 ≤ s) :
    gY θ a y s ^ 2 = R θ a y s ^ 2 - y * fY θ a y s := by
  rw [gY,g,mul_pow,h.D_sq hs,fY]
  field_simp [(h.pos hs).ne']

lemma f_diff (hs : 0 ≤ s) :
    HasDerivAt (fY θ a y) (f'Y θ a y s) s := by
  refine ((f_diff_R θ a (h.pos hs)).comp s (h.diff_R hs)).congr_deriv ?_
  rw [f'Y,kY,gY,g,mul_assoc]

lemma g_diff (hs : 0 ≤ s) :
    HasDerivAt (gY θ a y) (g'Y θ a y s) s := by
  have hd : DifferentiableAt ℝ (gY θ a y) s := by
    have hg := (h.smooth_gY hs).comp s (show ContDiffAt ℝ 2 (fun t => (a,y,t)) s by fun_prop)
    exact hg.differentiableAt (by norm_num)
  have hr := h.above hs
  have he := ((h.diff_R hs).pow 2).sub ((h.f_diff hs).const_mul y)
  have hu := (hd.hasDerivAt.pow 2).unique (he.congr_of_eventuallyEq (by
    have hc := (h.diff_R hs).continuousAt
    filter_upwards [hc.eventually (lt_mem_nhds hr)] with t ht
    simp only [Pi.pow_apply,Pi.sub_apply,gY,g,mul_pow,RN.D_sq h.range (le_of_lt ht),Q,fY]
    have hn : R θ a y t ≠ 0 := (lt_trans (by linarith [h.ha] : 0 < 20*a/21) ht).ne'
    field_simp))
  refine hd.hasDerivAt.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one,f'Y] at hu
  apply mul_left_cancel₀ (h.g_pos hs).ne'
  rw [g'Y]
  change 2 * gY θ a y s * _ = _ - _ * _ at hu
  rw [mul_assoc 2 (R θ a y s),show R θ a y s * D θ a y (R θ a y s) = gY θ a y s from rfl] at hu
  linarith

lemma g'_diff (hs : 0 ≤ s) :
    HasDerivAt (g'Y θ a y) (lamY θ a y s * gY θ a y s) s := by
  refine ((((h.k_diff_s hs).const_mul y).div_const 2).const_sub 1).congr_deriv ?_
  unfold lamY
  ring

lemma f'_diff (hs : 0 ≤ s) :
    HasDerivAt (f'Y θ a y) (f''Y θ a y s) s := by
  refine ((h.k_diff_s hs).mul (h.g_diff hs)).congr_deriv ?_
  unfold f''Y
  ring

lemma U (hs : 0 ≤ s) :
    f''Y θ a y s / 2 + 3*y*kY θ a y s^2/4 =
      fY θ a y s * lamY θ a y s - kY θ a y s * g'Y θ a y s + qY θ a y s ^ 2 := by
  have hr := h.pos hs
  simp only [f''Y,h.g_sq hs,lamY,g'Y,kY,k,tidal,qY,q₀]
  field_simp
  ring

lemma horizon : fY θ a y 0 = 0 := by simp [fY,h.R_zero,f,factor,h.ha.ne']

lemma g_initial : gY θ a y 0 = a := by
  rw [gY,g,h.R_zero,D,Q, show f θ a a = 0 by simp [f,factor,h.ha.ne']]
  simp

lemma f'_initial : f'Y θ a y 0 = (1-θ.val^2) / a := by
  rw [f'Y,h.g_initial,kY,h.R_zero,k,mass2,charge]
  field_simp [h.ha.ne']
  ring

end Sub

end RN


end

end NullPenrose.ShearedFit
