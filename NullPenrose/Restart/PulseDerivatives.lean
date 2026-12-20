module

public import NullPenrose.Restart.PulsePotential

/-!
# Mixed derivatives and spherical divergence in the pulse variables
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

abbrev Scalar := Params → ℝ → ℝ

/-- Height derivative at fixed thickness and rescaled affine time. -/
def dx (f : Scalar) (p : Params) (y : ℝ) := fderiv ℝ f.uncurry (p,y) ((0,1),0)

def dy (f : Scalar) (p : Params) (y : ℝ) := fderiv ℝ f.uncurry (p,y) (0,1)

/-- Divergence of the one-form f dx on the round sphere. -/
def divergence (f : Scalar) (p : Params) (y : ℝ) :=
  (1-p.2^2) * dx f p y - 2*p.2 * f p y

section

variable {f g : Scalar} (hf : ContDiff ℝ ∞ f.uncurry)
include hf

theorem dx_smooth : ContDiff ℝ ∞ (dx f).uncurry :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem dy_smooth : ContDiff ℝ ∞ (dy f).uncurry :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem divergence_smooth : ContDiff ℝ ∞ (divergence f).uncurry :=
  ((contDiff_const.sub (contDiff_fst.snd.pow 2)).mul (dx_smooth hf)).sub
    ((contDiff_const.mul contDiff_fst.snd).mul hf)

theorem dx_spec (p : Params) (y : ℝ) :
    HasDerivAt (fun x => f (p.1,x) y) (dx f p y) p.2 := by
  have h := ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).prodMk
    (hasDerivAt_const p.2 y)
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ h

theorem dy_spec (p : Params) (y : ℝ) :
    HasDerivAt (f p) (dy f p y) y := by
  have h := (hasDerivAt_const y p).prodMk (hasDerivAt_id' y)
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ h

theorem dx_dy : dx (dy f) = dy (dx f) := by
  have hg := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  funext p y
  have hd (u : Params × ℝ) :=
    ((hg (p,y)).hasFDerivAt.clm_apply (hasFDerivAt_const u (p,y) (𝕜 := ℝ))).fderiv
  change fderiv ℝ (fun z => fderiv ℝ f.uncurry z (0,1)) (p,y) ((0,1),0) =
    fderiv ℝ (fun z => fderiv ℝ f.uncurry z ((0,1),0)) (p,y) (0,1)
  rw [hd,hd]
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _


theorem divergence_diff (h : ∀ p y, HasDerivAt (f p) (g p y) y) (p : Params) (y : ℝ) :
    HasDerivAt (divergence f p) (divergence g p y) y := by
  have he : g = dy f := by
    funext q t
    exact (h q t).unique (dy_spec hf _ _)
  have hx : HasDerivAt (dx f p) (dx g p y) y := by
    rw [he,dx_dy hf]
    exact dy_spec (dx_smooth hf) p y
  exact (hx.const_mul (1-p.2^2)).sub ((h p y).const_mul (2*p.2))

theorem dx_const (δ y c : ℝ) (h : ∀ x, f (δ,x) y = c) (x : ℝ) :
    dx f (δ,x) y = 0 := by
  exact (dx_spec hf (δ,x) y).unique
    ((hasDerivAt_const x c).congr_of_eventuallyEq (Eventually.of_forall h))

theorem divergence_zero (δ y : ℝ) (h : ∀ x, f (δ,x) y = 0) (x : ℝ) :
    divergence f (δ,x) y = 0 := by
  rw [divergence,dx_const hf δ y 0 h,h]
  ring

end


/-- Evaluate a rescaled profile on the physical sheet. -/
def atSheet (f : Scalar) (δ : ℝ) (z : Base) := f (δ,z.2 2) (z.1/δ)

/-- The meridional covector in ambient sky coordinates. -/
def meridianField (f : Scalar) (δ : ℝ) (z : Base) :=
  atSheet f δ z • tproj z.2 Amplitude.axis

section

variable {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry) (δ : ℝ)
include hf

theorem sheet_smooth : ContDiff ℝ ∞ (atSheet f δ) := by
  have h := hf.comp (show ContDiff ℝ ∞ (fun z : Base =>
    ((δ,z.2 2),z.1/δ)) by fun_prop)
  simpa only [Function.comp_def,uncurry,atSheet] using! h

theorem meridian_smooth : ContDiff ℝ ∞ (meridianField f δ) :=
  (sheet_smooth hf δ).smul (contDiff_tproj contDiff_snd contDiff_const)

theorem sheet_diff (u : V3) (s : ℝ) :
    HasDerivAt (fun t => atSheet f δ (t,u)) (dy f (δ,u 2) (s/δ) / δ) s := by
  have h := (dy_spec hf (δ,u 2) (s/δ)).comp s ((hasDerivAt_id' s).div_const δ)
  simpa only [mul_one_div,Function.comp_def,atSheet] using h

theorem sheet_sky (u : V3) (s : ℝ) (v : V3) :
    fderiv ℝ (fun x => atSheet f δ (s,x)) u v = dx f (δ,u 2) (s/δ) * v 2 := by
  have h := (dx_spec hf (δ,u 2) (s/δ)).hasFDerivAt.comp u
    ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) (φ := fun _ => ℝ)).hasFDerivAt (x := u))
  simpa only [Function.comp_def,atSheet,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm] using congrArg (· v) h.fderiv

end

end Pulse

end RN


end

end NullPenrose.ShearedFit
