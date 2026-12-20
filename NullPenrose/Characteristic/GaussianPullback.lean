module

public import NullPenrose.Characteristic.GaussianCoordinates

/-!
# The metric in a centred product chart

Compute the first and second coordinate derivatives of the pullback.
The second derivative includes all four normal contributions.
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

open Gaussian.Normal

namespace Raw

variable (M : Raw)

def pull (y c e p : Event) := M.g (point y p) (J y p c) (J y p e)

def rate (y b c e p : Event) := M.d (point y p) (J y p b) (J y p c) (J y p e)

def normalPair (y e p : Event) := M.g (point y p) (N y) (J y p e)

def D (y a b c : Event) := fderiv ℝ (M.pull y b c) 0 a

def D2 (y a b c e : Event) := fderiv ℝ (fderiv ℝ (M.pull y c e)) 0 a b

lemma pull_C2 (y c e : Event) : ContDiff ℝ 2 (M.pull y c e) :=
  ((M.smooth.comp ((point_C3 y).of_le (by norm_num))).clm_apply (J_C2 y _)).clm_apply (J_C2 y _)

lemma point_path {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Event → F} (hf : ContDiff ℝ 1 f) (y p a : Event) :
    HasDerivAt (fun t => f (point y (affineLine p a t))) (fderiv ℝ f (point y p) (J y p a)) 0 :=
  (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (point_deriv y p a) (by rw [affine_zero])

lemma pull_rate (y p b c e : Event) :
    fderiv ℝ (M.pull y c e) p b = M.rate y b c e p +
      Gaussian.Normal.second p b c * M.normalPair y e p + Gaussian.Normal.second p b e * M.normalPair y c p := by
  have hg := point_path (M.smooth.of_le (by norm_num)) y p b
  have hh := (hg.clm_apply (J_deriv y p b c)).clm_apply (J_deriv y p b e)
  apply (derivative ((M.pull_C2 y c e).of_le (by norm_num)) p b).unique
  refine hh.congr_deriv ?_
  simp only [affine_zero, map_smul, smul_apply, smul_eq_mul, add_apply, rate, normalPair, d]
  rw [M.symm _ (J y p c) (N y)]

lemma pull_origin (y c e : Event) : M.pull y c e 0 = M.g y c e := by simp [pull,point_zero,J_zero]

lemma normal_origin {y : Event} (hx : y.2.2 ∈ S2) (e : Event) : M.normalPair y e 0 = 0 := by
  rw [normalPair, point_zero, J_zero]
  exact M.normal y hx e

lemma first_coordinate {y : Event} (hx : y.2.2 ∈ S2) (a b c : Event) :
    M.D y a b c = M.d y a b c := by
  simp [D, M.pull_rate, M.normal_origin hx, rate, point_zero, J_zero]

lemma normal_diff {y : Event} (hx : y.2.2 ∈ S2) {a : Event} (ha : Tan y.2.2 a) (e : Event) :
    HasDerivAt (fun t => M.normalPair y e (affineLine 0 a t))
      (-M.g y (horizontal a.2.2) e) 0 := by
  have hg := point_path (M.smooth.of_le (by norm_num)) y 0 a
  have hh := (hg.clm_apply (hasDerivAt_const (0:ℝ) (N y))).clm_apply (J_deriv y 0 a e)
  refine hh.congr_deriv ?_
  simp only [point_zero, affine_zero, J_zero, map_zero, add_zero, N, M.normal y hx]
  exact M.d_normal hx ha e

lemma rate_diff (y a b c e : Event) :
    HasDerivAt (fun t => M.rate y b c e (affineLine 0 a t))
      (M.G y a b c e - inner a c * M.d y b (N y) e - inner a e * M.d y b c (N y)) 0 := by
  have hd := point_path M.smooth_d y 0 a
  have hh := ((hd.clm_apply (J_deriv y 0 a b)).clm_apply
    (J_deriv y 0 a c)).clm_apply (J_deriv y 0 a e)
  refine hh.congr_deriv ?_
  simp only [point_zero, affine_zero, J_zero, second_zero, map_smul, add_apply, smul_apply,
    smul_eq_mul, G, N, dd, d]
  ring

lemma second_coordinate {y : Event} (hx : y.2.2 ∈ S2) {a b : Event} (ha : Tan y.2.2 a)
    (hb : Tan y.2.2 b) (c e : Event) :
    M.D2 y a b c e =
      M.G y a b c e + inner a c * M.g y (horizontal b.2.2) e +
        inner a e * M.g y (horizontal b.2.2) c +
        inner b c * M.g y (horizontal a.2.2) e +
        inner b e * M.g y (horizontal a.2.2) c := by
  have hf := (M.pull_C2 y c e).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
  have h := (derivative hf 0 a).clm_apply (hasDerivAt_const (0:ℝ) b)
  have h0 := h.congr_deriv (show _ = M.D2 y a b c e by simp [D2])
  have h₁ := (derivative (second_C1 b c) 0 a).mul (M.normal_diff hx ha e)
  have h₂ := (derivative (second_C1 b e) 0 a).mul (M.normal_diff hx ha c)
  have hh := ((M.rate_diff y a b c e).add h₁).add h₂
  apply h0.unique
  refine (hh.congr_of_eventuallyEq (Eventually.of_forall fun t => M.pull_rate y _ b c e)).congr_deriv ?_
  rw [affine_zero, M.normal_origin hx, M.normal_origin hx, second_zero, second_zero,
    M.d_symm y b c (N y), N, M.d_normal hx hb, M.d_normal hx hb]
  ring

end Raw

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
