module

public import NullPenrose.Characteristic.MobiusObata

/-!
# Covariant Hessian and derivative of the scalar equation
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

namespace Gaussian

namespace Affine

namespace Mobius

namespace Dilation

variable (P : Dilation)

def g := tgrad P.p

def H := fderiv ℝ P.g

def d := Δ P.p

def w (x : V3) := P.g x ⬝ᵥ P.g x

lemma g_C4 : ContDiff ℝ 4 P.g := tg_smooth P.smooth (by norm_num)

lemma H_C3 : ContDiff ℝ 3 P.H := P.g_C4.fderiv_right (by norm_num)

lemma d_C3 : ContDiff ℝ 3 P.d := Screen.tr_smooth contDiff_id P.H_C3

lemma w_C4 : ContDiff ℝ 4 P.w := contDiff_dot P.g_C4 P.g_C4

variable {x a u : V3}

lemma pair (ha : a ⬝ᵥ x = 0) : P.g x ⬝ᵥ a = fderiv ℝ P.p x a := tgrad_dot_tan ha P.p

lemma tr (F : Frame a u x) : P.d x = P.H x a ⬝ᵥ a + P.H x u ⬝ᵥ u :=
  F.divA_eq P.g

lemma tangent (hx : x ∈ S2) : P.g x ⬝ᵥ x = 0 := tgrad_tan _ _ hx

lemma normal (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) :
    P.H x a ⬝ᵥ x = -(P.g x ⬝ᵥ a) := by
  obtain ⟨c⟩ := Curve.exists_curve hx ha
  have hh := (hasDerivAt_dot (c.derivative P.g_C4 (by norm_num)) c.deriv).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => P.tangent (c.unit t)))
  rw [c.zero] at hh
  exact eq_neg_of_add_eq_zero_left hh

lemma H_eq (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : u ⬝ᵥ x = 0) :
    P.H x a ⬝ᵥ u = fderiv ℝ (fderiv ℝ P.p) x a u - (u ⬝ᵥ a) * fderiv ℝ P.p x x := by
  obtain ⟨c⟩ := Curve.exists_curve hx ha
  have hp := c.projection hu
  have hf : ContDiff ℝ 4 (fderiv ℝ P.p) := P.smooth.fderiv_right (by norm_num)
  have he := (hasDerivAt_dot (c.derivative P.g_C4 (by norm_num)) hp).unique
    (((c.derivative hf (by norm_num)).clm_apply hp).congr_of_eventuallyEq
      (Eventually.of_forall fun t => P.pair (tproj_tangent (c.unit t) u)))
  rw [c.zero,Screen.proj_eq hu,dotProduct_smul,P.tangent hx,smul_zero,add_zero,
    map_smul,smul_eq_mul,neg_mul,← sub_eq_add_neg] at he
  exact he

lemma symmetric (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : u ⬝ᵥ x = 0) :
    P.H x a ⬝ᵥ u = P.H x u ⬝ᵥ a := by
  rw [P.H_eq hx ha hu,P.H_eq hx hu ha,dotProduct_comm u a,
    P.smooth.contDiffAt.isSymmSndFDerivAt (by norm_num) a u]

lemma scalar_derivative (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) :
    P.p x * fderiv ℝ P.d x a + (P.g x ⬝ᵥ a) * P.d x - 2 * (P.H x a ⬝ᵥ P.g x) +
      2 * P.p x * (P.g x ⬝ᵥ a) = 0 := by
  obtain ⟨c⟩ := Curve.exists_curve hx ha
  have hp := c.derivative P.smooth (by norm_num)
  have hg := c.derivative P.g_C4 (by norm_num)
  have hd := c.derivative P.d_C3 (by norm_num)
  have he := (((hp.mul hd).sub (hasDerivAt_dot hg hg)).add (hp.pow 2)).unique
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => P.scalar _ (c.unit t)))
  simp only [c.zero,← P.pair ha,show fderiv ℝ P.g = P.H from rfl,
    dotProduct_comm (P.g x) (P.H x a)] at he
  linear_combination he

end Dilation

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
