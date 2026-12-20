module

public import NullPenrose.Characteristic.SpinRiemann

/-!
# Angular curvature of the sheared spacetime metric

The exterior derivative of the relative connection contributes the
round divergence of its area-dual field. The round contribution is
computed from the second derivative of the tangent projection.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

def angular (Y : Base → V3) (z : Base) : Endo :=
  (fderiv ℝ Y z).comp (ContinuousLinearMap.inr ℝ ℝ V3)

def skyDiv (Y : Base → V3) (z : Base) := Screen.tr z.2 (angular Y z)

lemma skyDiv_cont {Y : Base → V3} (hY : ContDiff ℝ 1 Y) : Continuous (skyDiv Y) :=
  (Screen.tr_smooth (k := 0) contDiff_snd
    ((hY.fderiv_right (by norm_num : (0:WithTop ℕ∞) + 1 ≤ 1)).clm_comp contDiff_const)).continuous

lemma skyDiv_eq (Y : Base → V3) (z : Base) {u v : V3} (F : Frame u v z.2) :
    skyDiv Y z = fderiv ℝ Y z (0,u) ⬝ᵥ u + fderiv ℝ Y z (0,v) ⬝ᵥ v :=
  Screen.tr_eq F _

lemma skyDiv_polar (Y : Base → V3) (s θ φ : ℝ) :
    skyDiv Y (s,nVec θ φ) = jdiv Y s θ φ := skyDiv_eq _ _ (frameS θ φ)

section Turn

variable {u v x : V3} (F : Frame u v x)
include F

lemma round_turn {a b c d : V3} (ha : a ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0) :
    (c ⬝ᵥ b) * (a ⬝ᵥ d) - (c ⬝ᵥ a) * (b ⬝ᵥ d) =
      -(crossProduct x a ⬝ᵥ b) * (crossProduct x c ⬝ᵥ d) := by
  rw [turn_bilinear F, turn_bilinear F, F.dot_eq c b, F.dot_eq c a,
    F.dot_eq a d, F.dot_eq b d, ha, hb]
  ring

lemma curl_turn (A : Endo) {a b : V3} (ha : a ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0) :
    crossProduct x (A a) ⬝ᵥ b - crossProduct x (A b) ⬝ᵥ a =
    Screen.tr x A * (crossProduct x a ⬝ᵥ b) := by
  rw [turn_bilinear F, turn_bilinear F, turn_bilinear F, Screen.tr_eq F]
  have e (a : V3) (h : a ⬝ᵥ x = 0) :
      A a = (a ⬝ᵥ u) • A u + (a ⬝ᵥ v) • A v := by
    conv_lhs => rw [decompose F h, map_add, map_smul, map_smul]
  rw [e a ha, e b hb]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

end Turn

namespace Data

variable (D : Data)

lemma angular_turn {z : Base} {u v : V3} (F : Frame u v z.2) {a b c d : V3}
    (ha : a ⬝ᵥ z.2 = 0) (hb : b ⬝ᵥ z.2 = 0) (hc : c ⬝ᵥ z.2 = 0)
    (hd : d ⬝ᵥ z.2 = 0) :
    fderiv ℝ (fun y => (D.eta y b • crossProduct y.2 c) ⬝ᵥ d) z (0,a) =
      (crossProduct z.2 (angular D.H z a) ⬝ᵥ b) * (crossProduct z.2 c ⬝ᵥ d) := by
  have h : ContDiff ℝ 1 (fun y => (D.eta y b • crossProduct y.2 c) ⬝ᵥ d) :=
    contDiff_dot ((D.eta_C1 b).smul (cross_smooth contDiff_snd contDiff_const)) contDiff_const
  have hx : HasDerivAt (fun t => (axis z (0,a) t).2) a 0 := (axis_deriv z (0,a)).snd
  have hj := crossBL.hasFDerivAt.comp_hasDerivAt 0 hx
  have hη := hasDerivAt_dot (hj.clm_apply (along D.H_C1 z (0,a))) (hasDerivAt_const (0:ℝ) b)
  have hq := hj.clm_apply (hasDerivAt_const (0:ℝ) c)
  have hr := hasDerivAt_dot (hη.smul hq) (hasDerivAt_const (0:ℝ) d)
  apply along_unique h
  refine hr.congr_deriv ?_
  simp only [Function.comp_apply, axis_zero, crossBL_apply, map_zero, add_zero, dotProduct_zero,
    add_dotProduct, smul_dotProduct, smul_eq_mul, tangent_triple F ha hc hd,
    tangent_triple F ha (D.H_tan F.hxx) hb, zero_add, mul_zero]
  rfl

theorem angular_curvature {z : Base} {u v : V3} (F : Frame u v z.2) {a b c d : V3}
    (ha : a ⬝ᵥ z.2 = 0) (hb : b ⬝ᵥ z.2 = 0) (hc : c ⬝ᵥ z.2 = 0)
    (hd : d ⬝ᵥ z.2 = 0) :
    (D.curvature z (horizontal a) (horizontal b) (horizontal c)).2.2 ⬝ᵥ d =
      (skyDiv D.H z - 1) * (crossProduct z.2 a ⬝ᵥ b) * (crossProduct z.2 c ⬝ᵥ d) +
      (D.second z b ⬝ᵥ c) * (D.V z a ⬝ᵥ d) +
      (D.V z b ⬝ᵥ c) * (D.second z a ⬝ᵥ d) -
      (D.second z a ⬝ᵥ c) * (D.V z b ⬝ᵥ d) -
      (D.V z a ⬝ᵥ c) * (D.second z b ⬝ᵥ d) := by
  rw [D.read_screen F.hxx (tan_horizontal ha) (tan_horizontal hb) (tan_horizontal hc)
    rfl rfl hd]
  simp only [D.spin_screen_t, D.spin_screen]
  simp only [horizontal, foot]
  rw [D.angular_turn F ha hb hc hd, D.angular_turn F hb ha hc hd, round_turn F ha hb]
  simp only [second, ContinuousLinearMap.comp_apply, map_smul, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  unfold skyDiv
  linear_combination (crossProduct z.2 c ⬝ᵥ d) * (curl_turn F (angular D.H z) ha hb)

end Data

end Horizon

end

end NullPenrose.ShearedFit
