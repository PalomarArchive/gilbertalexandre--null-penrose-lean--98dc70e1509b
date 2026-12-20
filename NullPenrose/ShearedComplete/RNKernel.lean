module

public import NullPenrose.ShearedComplete.RNClock
public import NullPenrose.ShearedComplete.RNFitData

/-!
# Smooth radial weights of the charged comparison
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

variable (θ : Voltage) (a y s : ℝ)

def kY := k θ a (R θ a y s)
def fY := f θ a (R θ a y s)
def gY := g θ a y (R θ a y s)
def lY := lker θ a y (R θ a y s)
def hY := 2 * tidal θ a (R θ a y s) * gY θ a y s * lY θ a y s
def KY := kY θ a y s + y * hY θ a y s
def wY := 2 * charge θ a * gY θ a y s * lY θ a y s / R θ a y s ^ 3

variable {θ a y s}

lemma k_diff (θ : Voltage) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (k θ a) (-(2 * tidal θ a r * r)) r := by
  refine (((hasDerivAt_const r (mass2 θ a)).div ((hasDerivAt_id' r).pow 3)
      (pow_ne_zero _ hr.ne')).sub
    ((hasDerivAt_const r (2 * charge θ a ^ 2)).div ((hasDerivAt_id' r).pow 4)
      (pow_ne_zero _ hr.ne'))).congr_deriv ?_
  simp only [Pi.pow_apply,tidal]
  field_simp
  ring

namespace Sub

variable (h : Sub θ a y)
include h

lemma smooth_lY (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun p : Triple => lY θ p.1 p.2.1 p.2.2) (a,y,s) := by
  have hl := (h.range.smooth_l (h.above hs).le).comp (a,y,s)
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (h.smooth_R hs)))
  exact hl

lemma smooth_gY (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun p : Triple => gY θ p.1 p.2.1 p.2.2) (a,y,s) := by
  have hd := (h.range.smooth_D (h.above hs).le).comp (a,y,s)
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (h.smooth_R hs)))
  exact (h.smooth_R hs).mul hd

lemma smooth_kY (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun p : Triple => kY θ p.1 p.2.1 p.2.2) (a,y,s) := by
  have hr := h.smooth_R hs
  have hn := (h.pos hs).ne'
  unfold kY k mass2 charge
  fun_prop (disch := exact pow_ne_zero _ hn)

lemma smooth_hY (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun p : Triple => hY θ p.1 p.2.1 p.2.2) (a,y,s) := by
  have hr := h.smooth_R hs
  have hn := (h.pos hs).ne'
  refine ((ContDiffAt.mul contDiffAt_const ?_).mul (h.smooth_gY hs)).mul (h.smooth_lY hs)
  unfold tidal mass2 charge
  fun_prop (disch := simp [hn])

lemma smooth_wY (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun p : Triple => wY θ p.1 p.2.1 p.2.2) (a,y,s) :=
  (((contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_fst)).mul
    (h.smooth_gY hs)).mul (h.smooth_lY hs)).div ((h.smooth_R hs).pow 3) (pow_ne_zero _ (h.pos hs).ne')

lemma g_pos (hs : 0 ≤ s) : 0 < gY θ a y s :=
  mul_pos (h.pos hs) (h.D_pos hs)

lemma l_zero : lY θ a y 0 = 0 := by rw [lY,h.R_zero,lker]; simp

lemma l_diff (hs : 0 ≤ s) : HasDerivAt (lY θ a y)
    (fY θ a y s / gY θ a y s ^ 2) s := h.l_deriv hs

lemma k_diff_y (hs : 0 ≤ s) : HasDerivAt (fun v => kY θ a v s) (hY θ a y s / 2) y := by
  refine ((k_diff θ a (h.pos hs)).comp y (h.diff_y hs)).congr_deriv ?_
  unfold hY lY gY g
  ring

lemma k_diff_s (hs : 0 ≤ s) : HasDerivAt (kY θ a y)
    (-(2 * tidal θ a (R θ a y s) * gY θ a y s)) s := by
  refine ((k_diff θ a (h.pos hs)).comp s (h.diff_R hs)).congr_deriv ?_
  unfold gY g
  ring

lemma l_bounds_s (hs : 0 ≤ s) : 0 ≤ lY θ a y s ∧ lY θ a y s ≤ Lker θ a y :=
  h.l_bounds (h.ge hs)

lemma l_diff_zero : HasDerivAt (lY θ a y) 0 0 := by
  convert h.l_diff le_rfl using 1
  simp [fY,h.R_zero,f,factor,h.ha.ne']

end Sub

end RN


end

end NullPenrose.ShearedFit
