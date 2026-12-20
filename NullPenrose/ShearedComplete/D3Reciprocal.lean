module

public import NullPenrose.ShearedComplete.D3Control
public import NullPenrose.ShearedComplete.RNWeights

/-!
# Compactified dependence of the infinite comparison weights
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


variable (θ : Voltage)

/-- The compact coordinate is the radius ratio along the comparison.
It tends to zero at infinity. -/
def reciprocal (a y s : ℝ) := a / R θ a y s

namespace Compact

def domain : Set Triple := {p | Sub θ p.1 p.2.1 ∧ p.2.2 ∈ Icc (0:ℝ) 1}

def clock (p : Triple) := ∫ z in p.2.2..1, drag θ (p.2.1/p.1^2) z
def gain (p : Triple) := p.1 + p.2.2 * (1-p.1+p.1*clock θ p)
def lens (p : Triple) := (∫ z in p.2.2..1, dist θ (p.2.1/p.1^2) z) / p.1
def speedAt (p : Triple) := speed θ (p.2.1/p.1^2) p.2.2
def sensitivity (p : Triple) := p.2.2^2 * speedAt θ p * lens θ p / (2*p.1)

def first (p : Triple) := (1+θ.val^2-2*θ.val^2*p.2.2) * gain θ p ^ 3 / (p.1^2 * (2 * Lker θ p.1 p.2.1))
def second (p : Triple) :=
  (3*(1+θ.val^2)-8*θ.val^2*p.2.2) * gain θ p ^ 3 * p.2.2 * speedAt θ p * lens θ p / (p.1^3 * (2 * Lker θ p.1 p.2.1))

def third (p : Triple) :=
  θ.val * gain θ p ^ 2 * speedAt θ p * lens θ p / (p.1 * Lker θ p.1 p.2.1)

variable {θ} {p : Triple}

lemma smooth_integrated {F : ℝ → ℝ → ℝ} (hp : p ∈ domain θ)
    (hF : ∀ z ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 F.uncurry (p.2.1/p.1^2,z)) :
    ContDiffAt ℝ 2 (fun q : Triple => ∫ z in q.2.2..1, F (q.2.1/q.1^2) z) p := by
  apply smooth_primitive (f := fun q z => F (q.2.1/q.1^2) z)
    contDiffAt_snd.snd contDiffAt_const
  rw [uIcc_of_le hp.2.2]
  intro z hz
  exact (hF z ⟨hp.2.1.trans hz.1,hz.2⟩).comp (p,z)
    (((contDiffAt_fst.snd.fst).div (contDiffAt_fst.fst.pow 2)
      (pow_ne_zero _ hp.1.ha.ne')).prodMk contDiffAt_snd)


lemma smooth_clock (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (clock θ) p :=
  smooth_integrated (F := drag θ) hp fun _ hz => smooth_drag hp.1.ratio_lt hz

lemma smooth_gain (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (gain θ) p := by
  unfold gain
  have hc := smooth_clock hp
  fun_prop

lemma smooth_lens (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (lens θ) p :=
  (smooth_integrated (F := dist θ) hp fun _ hz =>
    smooth_dist hp.1.ratio_lt hz).div contDiffAt_fst hp.1.ha.ne'

lemma smooth_speedAt (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (speedAt θ) p :=
  (smooth_speed hp.1.ratio_lt hp.2).comp (f := fun p : Triple => (p.2.1/p.1^2,p.2.2)) p
    ((contDiffAt_snd.fst.div (contDiffAt_fst.pow 2) (pow_ne_zero _ hp.1.ha.ne')).prodMk
    contDiffAt_snd.snd)

lemma smooth_sensitivity (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (sensitivity θ) p := by
  unfold sensitivity
  have hs := smooth_speedAt hp
  have hl := smooth_lens hp
  exact ContDiffAt.div (by fun_prop) (by fun_prop) (mul_ne_zero two_ne_zero hp.1.ha.ne')

lemma smooth_first (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (first θ) p := by
  have hg := smooth_gain hp
  unfold first
  refine ContDiffAt.div ?_
    ((contDiffAt_fst.pow 2).mul <| contDiffAt_const.mul <|
      hp.1.smooth_L.comp p (contDiffAt_fst.prodMk contDiffAt_snd.fst))
    (mul_ne_zero (pow_ne_zero _ hp.1.ha.ne') (mul_ne_zero two_ne_zero hp.1.L_pos.ne'))
  fun_prop

lemma smooth_second (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (second θ) p := by
  have hg := smooth_gain hp
  have hs := smooth_speedAt hp
  have hl := smooth_lens hp
  unfold second
  refine ContDiffAt.div ?_ ((contDiffAt_fst.pow 3).mul <| contDiffAt_const.mul <|
    hp.1.smooth_L.comp p (contDiffAt_fst.prodMk contDiffAt_snd.fst))
    (mul_ne_zero (pow_ne_zero _ hp.1.ha.ne') (mul_ne_zero two_ne_zero hp.1.L_pos.ne'))
  fun_prop

lemma smooth_third (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (third θ) p := by
  have hg := smooth_gain hp
  have hs := smooth_speedAt hp
  have hl := smooth_lens hp
  unfold third
  refine ContDiffAt.div ?_ (contDiffAt_fst.mul <|
    hp.1.smooth_L.comp p (contDiffAt_fst.prodMk contDiffAt_snd.fst))
    (mul_ne_zero hp.1.ha.ne' hp.1.L_pos.ne')
  fun_prop

end Compact


namespace Sub

variable {θ} {a y s : ℝ} (h : Sub θ a y)
include h

lemma reciprocal_mem (hs : 0 ≤ s) : reciprocal θ a y s ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg h.ha.le (h.pos hs).le, div_le_one_of_le₀ (h.ge hs) (h.pos hs).le⟩

lemma reciprocal_diff (hs : 0 ≤ s) :
    HasDerivAt (fun t => reciprocal θ a t s) (Compact.sensitivity θ (a,y,reciprocal θ a y s)) y := by
  refine ((hasDerivAt_const y a).div (h.diff_y hs) (h.pos hs).ne').congr_deriv ?_
  simp only [Compact.sensitivity,Compact.speedAt,Compact.lens,D_eq h.range,
    h.compact_l (h.ge hs),reciprocal]
  field_simp [h.ha.ne', (h.pos hs).ne']
  ring

lemma reciprocal_gain (hs : 0 ≤ s) :
    Compact.gain θ (a,y,reciprocal θ a y s) = (1+s) * reciprocal θ a y s := by
  have ht := h.compact_travel (h.ge hs)
  rw [(h.spec hs).2] at ht
  simp only [Compact.gain, Compact.clock, reciprocal]
  field_simp [(h.pos hs).ne']
  linear_combination -a * ht


lemma reciprocal_iso (hs : 0 ≤ s) :
    isotropic θ a y s =
      (1/(1+s)^3) * Compact.first θ (a,y,reciprocal θ a y s) := by
  have hp := add_pos_of_pos_of_nonneg one_pos hs
  rw [Compact.first,h.reciprocal_gain hs]
  simp only [isotropic,kY,k,mass2,charge,
    reciprocal]
  field_simp [h.ha.ne', (h.pos hs).ne', h.L_pos.ne']

lemma reciprocal_aniso (hs : 0 ≤ s) :
    anisotropic θ a y s =
      (1/(1+s)^3) * Compact.second θ (a,y,reciprocal θ a y s) := by
  have hp := add_pos_of_pos_of_nonneg one_pos hs
  rw [Compact.second,h.reciprocal_gain hs]
  simp only [Compact.speedAt,Compact.lens,
    anisotropic,hY,gY,g,lY,h.compact_l (h.ge hs),D_eq h.range,tidal,mass2,charge,
    reciprocal]
  field_simp [h.ha.ne', (h.pos hs).ne', h.L_pos.ne']
  ring


lemma reciprocal_current (hs : 0 ≤ s) :
    chargeWeight θ a y s / (1+s) =
      (1/(1+s)^3) * Compact.third θ (a,y,reciprocal θ a y s) := by
  have hp := add_pos_of_pos_of_nonneg one_pos hs
  rw [Compact.third,h.reciprocal_gain hs]
  simp only [Compact.speedAt,Compact.lens,chargeWeight,wY,gY,g,lY,h.compact_l (h.ge hs),
    D_eq h.range,charge,reciprocal]
  field_simp [h.ha.ne', (h.pos hs).ne', h.L_pos.ne']

end Sub

end RN


end

end NullPenrose.ShearedFit
