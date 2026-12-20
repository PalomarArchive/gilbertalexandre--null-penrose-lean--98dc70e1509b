module

public import NullPenrose.Uniformization.BondiScaledFunctions
public import NullPenrose.Uniformization.BondiRetraction

/-!
# Normalized square root and spin

Write the positive square root of the determinant-one angular metric
as the identity plus a small tensor. The spin density is quadratic in
that tensor and its first derivative. It is therefore integrable all
the way to infinity and its primitive has order two.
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
open scoped ContDiff

def scale (A : End3) := Real.sqrt (Fid (4 + trace3 A))

def deviation (A : End3) :=
  (scale A)⁻¹ • ((2:ℝ) • ContinuousLinearMap.id ℝ V3 + A) -
    ContinuousLinearMap.id ℝ V3

lemma scale_pos (A : End3) : 0 < scale A := sqrt_pos.mpr (Fid_pos _)

lemma scale_zero : scale 0 = 2 := by
  rw [scale,map_zero,add_zero,Fid_eq (by norm_num)]
  norm_num

lemma deviation_zero : deviation 0 = 0 := by
  rw [deviation,scale_zero,add_zero,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0),sub_self]

lemma scale_smooth : ContDiff ℝ ∞ scale :=
  (smooth_Fid.comp (contDiff_const.add trace3.contDiff)).sqrt (fun _ => (Fid_pos _).ne')

lemma deviation_smooth : ContDiff ℝ ∞ deviation :=
  ((scale_smooth.inv (fun A => (scale_pos A).ne')).smul
    (contDiff_const.add contDiff_id)).sub contDiff_const

lemma deviation_differential {B : End3} (ht : trace3 B = 0) :
    fderiv ℝ deviation 0 B = (1/2:ℝ) • B := by
  have h₀ := (deviation_smooth.differentiable (by simp) 0).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => t • B) B 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const B
  have he : (deviation ∘ fun t : ℝ => t • B) = fun t : ℝ => (1/2:ℝ) • (t • B) := by
    funext t
    have hs : scale (t • B) = 2 := by
      rw [scale,map_smul,ht,smul_zero,add_zero]
      simpa [scale] using scale_zero
    rw [Function.comp_apply,deviation,hs,smul_add,inv_smul_smul₀
      (by norm_num : (2:ℝ) ≠ 0),add_sub_cancel_left,one_div]
  have h₁ : DifferentiableAt ℝ deviation ((0:ℝ) • B) := by simpa using h₀.differentiableAt
  have h := h₁.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [he,zero_smul] at h
  exact h.unique (hd.const_smul (1/2:ℝ))

def rate {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Base3 → Y) (z : Base3) := fderiv ℝ F z (1,0)

variable (A : Base3 → End3)

def small := deviation ∘ A
def root (z : Base3) := ContinuousLinearMap.id ℝ V3 + small A z

def speed (z : Base3) :=
  -(trace3 ((crossBL z.2).comp ((rate (small A) z).comp (small A z)))) / 2

def angle (z : Base3) := -primitive (speed A) z

def extra (z : Base3) :=
  (cos (angle A z) - 1) • ContinuousLinearMap.id ℝ V3 +
    sin (angle A z) • crossBL z.2

def remainder (z : Base3) := (extra A z).comp (root A z)
def residual (z : Base3) := small A z + remainder A z
def normalized (z : Base3) := ContinuousLinearMap.id ℝ V3 + residual A z

lemma normalized_eq (z : Base3) :
    normalized A z = (orientedTurn z.2 (angle A z)).comp (root A z) := by
  have he : ContinuousLinearMap.id ℝ V3 + extra A z = orientedTurn z.2 (angle A z) := by
    rw [extra,orientedTurn]
    module
  rw [normalized,residual,remainder,← he,ContinuousLinearMap.add_comp,
    ContinuousLinearMap.id_comp,← add_assoc]
  rfl

variable {A} (h : ScaledOrder 1 5 A)
include h

lemma small_order : ScaledOrder 1 5 (small A) :=
  h.preserve (deviation_smooth.of_le (by simp)) deviation_zero

lemma root_order : ScaledOrder 0 5 (root A) :=
  (ScaledOrder.const _).add ((small_order h).weaken (Nat.zero_le _))

lemma speed_order : ScaledOrder 3 4 (speed A) := by
  have hb := (small_order h).radial_derivative.bilinear (small_order h).lower
    (ContinuousLinearMap.compL ℝ V3 V3 V3)
  have hj : ScaledOrder 0 4 (fun z => crossBL z.2) := ScaledOrder.fixed crossBL.contDiff
  have hc := hj.bilinear hb (ContinuousLinearMap.compL ℝ V3 V3 V3)
  exact (hc.linear trace3).neg.div_const _

lemma angle_order : ScaledOrder 2 4 (angle A) :=
  ((speed_order h).tail (by decide : 0 < 2)).neg

lemma angle_derivative (z : Base3) : rate (angle A) z = speed A z := by
  have hc := (speed_order h).lower.lower.lower
  have hd : ContDiff ℝ 1 (speed A) := by simpa using hc.order.smooth
  unfold rate angle
  rw [fderiv_fun_neg,neg_apply,
    primitive_radial (by decide : 0 < 2) hd hc.value hc.ambient.value,neg_neg]

lemma extra_order : ScaledOrder 2 4 (extra A) := by
  have ht := angle_order h
  have hc : ScaledOrder 2 4 (fun z => cos (angle A z) - 1) :=
    ht.preserve (f := fun t => cos t - 1) (contDiff_cos.sub contDiff_const) (by simp)
  have hs := ht.preserve contDiff_sin Real.sin_zero
  have hj : ScaledOrder 0 4 (fun z => crossBL z.2) := ScaledOrder.fixed crossBL.contDiff
  exact (hc.smul (ScaledOrder.const _)).add (hs.smul hj)

lemma remainder_order : ScaledOrder 2 4 (remainder A) :=
  (extra_order h).bilinear (root_order h).lower (ContinuousLinearMap.compL ℝ V3 V3 V3)

lemma residual_order : ScaledOrder 1 4 (residual A) :=
  (small_order h).lower.add ((remainder_order h).weaken (by decide))

lemma normalized_smooth : ContDiff ℝ 4 (normalized A) := by
  have hh : ContDiff ℝ 4 (residual A) := by simpa using (residual_order h).order.smooth
  exact contDiff_const.add hh

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
