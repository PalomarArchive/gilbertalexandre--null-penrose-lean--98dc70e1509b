module

public import NullPenrose.Uniformization.BondiCoframe

/-!
# Velocity of the affine coframe

The angular transport removes the skew part of the logarithmic
derivative. Radial dilation and reparametrization preserve this
property, including for a nonconstant angle-dependent lapse.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

variable (O : Observer) (D : Gauge) (A : Base3 → End3) (ω : RN.Angle)

def slope := (D.rays (pt (sourceAt O ω))).speed
def advance (s : ℝ) := (D.scale O s (pt (sourceAt O ω)))⁻¹

def unitMatrix (r : ℝ) :=
  block (frameAt O ω) (normalized A (r,pt (sourceAt O ω)))
def unitVelocity (r : ℝ) :=
  block (frameAt O ω) (rate (normalized A) (r,pt (sourceAt O ω)))
def unitAcceleration (r : ℝ) :=
  block (frameAt O ω) (rate (rate (normalized A)) (r,pt (sourceAt O ω)))

def affineVelocity (s : ℝ) :=
  slope O D ω s • unitMatrix O A ω (radius O D ω s) +
    (distance O D ω s * advance O D ω s) • unitVelocity O A ω (radius O D ω s)

lemma matrix_eq (s : ℝ) :
    matrix O D A ω s = distance O D ω s • unitMatrix O A ω (radius O D ω s) := rfl

lemma slope_eq (s : ℝ) : slope O D ω s = factor O (sourceAt O ω) * advance O D ω s := by
  have hp := factor_positive O (sourceAt O ω)
  change _ = factor O (sourceAt O ω) *
    (factor O (sourceAt O ω) * (D.rays (pt (sourceAt O ω))).lapse (distance O D ω s))⁻¹
  rw [mul_inv,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  rfl

lemma products_eq (s : ℝ) :
    distance O D ω s * advance O D ω s = slope O D ω s * radius O D ω s := by
  rw [slope_eq,mul_right_comm,rescale_radius]

lemma distance_derivative (s : ℝ) : HasDerivAt (distance O D ω) (slope O D ω s) s :=
  (D.rays _).radius_derivative s

lemma radius_derivative (s : ℝ) : HasDerivAt (radius O D ω) (advance O D ω s) s :=
  D.affine_speed O s _

lemma slope_continuous : Continuous (slope O D ω) :=
  ((D.rays _).lapse_continuous.comp (D.rays _).radius.continuous).inv₀
    fun _ => ((D.rays _).lapse_positive _).ne'

lemma advance_continuous : Continuous (advance O D ω) := by
  exact (continuous_const.mul ((D.rays (pt (sourceAt O ω))).lapse_continuous.comp
    (D.rays (pt (sourceAt O ω))).radius.continuous)).inv₀ (fun s => (D.scale_pos O s _).ne')

lemma unitVolume {r : ℝ}
    (h : Riemannian (sourceAt O ω) (A (r,pt (sourceAt O ω)))) :
    (unitMatrix O A ω r).det = 1 := normalized_volume (frameAt_frame O ω) h

variable {A} (ha : ScaledOrder 1 5 A)
include ha

lemma unit_derivative (r : ℝ) :
    HasMatrixDerivAt (unitMatrix O A ω) (unitVelocity O A ω r) r :=
  block_radial ((normalized_smooth ha).of_le (by norm_num)) (frameAt O ω)

lemma unit_second (r : ℝ) :
    HasMatrixDerivAt (unitVelocity O A ω) (unitAcceleration O A ω r) r :=
  block_radial (radial_C1 ((normalized_smooth ha).of_le (by norm_num))) (frameAt O ω)

lemma matrix_derivative (s : ℝ) :
    HasMatrixDerivAt (matrix O D A ω) (affineVelocity O D A ω s) s := by
  intro i j
  have hh := (unit_derivative O ω ha (radius O D ω s) i j).comp s
    (radius_derivative O D ω s)
  refine ((distance_derivative O D ω s).mul hh).congr_deriv ?_
  simp only [affineVelocity,Matrix.smul_apply,smul_eq_mul,Function.comp_apply,Matrix.add_apply]
  ring

lemma matrix_continuous (i j : Fin 2) : Continuous (fun s => matrix O D A ω s i j) :=
  continuous_iff_continuousAt.mpr (fun s => (matrix_derivative O D ω ha s i j).continuousAt)

lemma velocity_continuous (i j : Fin 2) :
    Continuous (fun s => affineVelocity O D A ω s i j) := by
  have hd : Continuous (distance O D ω) :=
    continuous_iff_continuousAt.mpr (fun s => (distance_derivative O D ω s).continuousAt)
  have hr : Continuous (radius O D ω) :=
    continuous_iff_continuousAt.mpr (fun s => (radius_derivative O D ω s).continuousAt)
  have hm : Continuous (fun r => unitMatrix O A ω r i j) :=
    continuous_iff_continuousAt.mpr (fun r => (unit_derivative O ω ha r i j).continuousAt)
  have hv : Continuous (fun r => unitVelocity O A ω r i j) :=
    continuous_iff_continuousAt.mpr (fun r => (unit_second O ω ha r i j).continuousAt)
  exact ((slope_continuous O D ω).mul (hm.comp hr)).add
    ((hd.mul (advance_continuous O D ω)).mul (hv.comp hr))

lemma matrix_second {s : ℝ} (hs : 0 < s) :
    ∃ W, HasMatrixDerivAt (affineVelocity O D A ω) W s := by
  have hh : DifferentiableAt ℝ (slope O D ω) s :=
    ((D.rays (pt (sourceAt O ω))).acceleration hs).differentiableAt
  have hr := radius_derivative O D ω s
  have ht : DifferentiableAt ℝ (fun t => distance O D ω t * advance O D ω t) s := by
    simp_rw [products_eq]
    exact hh.mul hr.differentiableAt
  refine ⟨Matrix.of (fun i j => deriv (fun t => affineVelocity O D A ω t i j) s),
    fun i j => DifferentiableAt.hasDerivAt ?_⟩
  exact (hh.mul ((unit_derivative O ω ha _ i j).comp s hr).differentiableAt).add
    (ht.mul ((unit_second O ω ha _ i j).comp s hr).differentiableAt)

lemma unit_parallel {r : ℝ}
    (h : ∀ᶠ t in 𝓝 r, Riemannian (sourceAt O ω) (A (t,pt (sourceAt O ω)))) :
    let H := unitVelocity O A ω r * inverse (unitMatrix O A ω r)
    Hᵀ = H := parallel (frameAt_frame O ω) ha h

omit ha in
lemma affine_logarithm {s : ℝ} (hs : 0 ≤ s)
    (h : Riemannian (sourceAt O ω) (A (position O D ω s))) :
    affineVelocity O D A ω s * inverse (matrix O D A ω s) =
      (slope O D ω s / distance O D ω s) • (1 : M2) +
      advance O D ω s • (unitVelocity O A ω (radius O D ω s) *
        inverse (unitMatrix O A ω (radius O D ω s))) := by
  have hm := (matrix_positive O D A ω hs h).ne'
  have hd := (distance_pos O D ω hs).ne'
  have hu : (unitMatrix O A ω (radius O D ω s)).det ≠ 0 :=
    (unitVolume O A ω h).trans_ne one_ne_zero
  generalize hr : (slope O D ω s / distance O D ω s) • (1 : M2) +
      advance O D ω s • (unitVelocity O A ω (radius O D ω s) *
        inverse (unitMatrix O A ω (radius O D ω s))) = H
  suffices affineVelocity O D A ω s = H * matrix O D A ω s by
    rw [this,Matrix.mul_assoc,inverse_right _ hm,Matrix.mul_one]
  rw [← hr,matrix_eq,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_assoc,inverse_left _ hu,Matrix.mul_one,smul_smul,
    smul_smul,div_mul_cancel₀ _ hd,mul_comm (advance O D ω s)]
  rfl

theorem affine_parallel {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ᶠ t in 𝓝 (radius O D ω s), Riemannian (sourceAt O ω) (A (t,pt (sourceAt O ω)))) :
    let B := affineVelocity O D A ω s * inverse (matrix O D A ω s)
    Bᵀ = B := by
  dsimp only
  rw [affine_logarithm O D ω hs h.self_of_nhds,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.transpose_one,Matrix.transpose_smul,unit_parallel O ω ha h]

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
