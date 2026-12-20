module

public import NullPenrose.Restart.PulseCalculus

/-!
# Composing the transport profiles with the local chart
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

namespace Development

open RadialChart

namespace Component

/-- The passive parameter of a profile is fixed at zero in the extension. -/
def lift (f : Scalar) (X Y : Component) : Component where
  f p := f (0,X.f p) (Y.f p)
  v := f (0,X.v) Y.v
  d i := X.d i * dx f (0,X.v) Y.v + Y.d i * dy f (0,X.v) Y.v
  dd i j :=
    X.dd i j * dx f (0,X.v) Y.v +
      X.d j * (X.d i * dx (dx f) (0,X.v) Y.v + Y.d i * dx (dy f) (0,X.v) Y.v) +
    (Y.dd i j * dy f (0,X.v) Y.v +
      Y.d j * (X.d i * dx (dy f) (0,X.v) Y.v + Y.d i * dy (dy f) (0,X.v) Y.v))

section

variable {f : Scalar} {X Y : Component}
  (hf : ContDiff ℝ ∞ f.uncurry) (hX : ContDiff ℝ ∞ X.f) (hY : ContDiff ℝ ∞ Y.f)
include hf hX hY

theorem lift_smooth : ContDiff ℝ ∞ (lift f X Y).f :=
  hf.comp ((contDiff_const.prodMk hX).prodMk hY)

theorem pd_lift (i : Index) :
    pd i (lift f X Y).f = fun p =>
      pd i X.f p * (lift (dx f) X Y).f p + pd i Y.f p * (lift (dy f) X Y).f p := by
  funext p
  have h := ((hasDerivAt_const (p i) (0:ℝ)).prodMk (pd_spec hX p i)).prodMk (pd_spec hY p i)
  have hd := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ h
  have hv : (((0,pd i X.f p),pd i Y.f p) : Params × ℝ) =
      pd i X.f p • ((0,1),0) + pd i Y.f p • (0,1) := by
    ext <;> simp
  have hd' := hd.deriv
  rw [hv,map_add,map_smul,map_smul] at hd'
  simpa only [update_eq_self] using! hd'

end

theorem Valid.lifted {f : Scalar} {X Y : Component} {p : Coord}
    (hX : X.Valid p) (hY : Y.Valid p) (hf : ContDiff ℝ ∞ f.uncurry) :
    (lift f X Y).Valid p := by
  refine ⟨lift_smooth hf hX.smooth hY.smooth,?_,?_,?_⟩
  · simp only [lift,hX.value,hY.value]
  · intro i
    rw [pd_lift hf hX.smooth hY.smooth]
    simp only [lift,hX.value,hY.value,hX.first,hY.first]
  · intro i j
    rw [pd_lift hf hX.smooth hY.smooth]
    have hd := ((hX.dd i j).fun_mul
      (pd_spec (lift_smooth (dx_smooth hf) hX.smooth hY.smooth) p i)).fun_add
        ((hY.dd i j).fun_mul
          (pd_spec (lift_smooth (dy_smooth hf) hX.smooth hY.smooth) p i))
    have he := hd.deriv
    rw [pd_lift (dx_smooth hf) hX.smooth hY.smooth,
      pd_lift (dy_smooth hf) hX.smooth hY.smooth] at he
    simpa only [update_eq_self, lift, hX.first, hY.first, hX.value, hY.value, ← dx_dy hf]
      using! he

@[simp] theorem lift_v (f : Scalar) (X Y : Component) :
    (lift f X Y).v = f (0,X.v) Y.v := rfl

@[simp] theorem lift_d (f : Scalar) (X Y : Component) (i : Index) :
    (lift f X Y).d i = X.d i * dx f (0,X.v) Y.v + Y.d i * dy f (0,X.v) Y.v := rfl

@[simp] theorem lift_dd (f : Scalar) (X Y : Component) (i j : Index) :
    (lift f X Y).dd i j =
      X.dd i j * dx f (0,X.v) Y.v +
        X.d j * (X.d i * dx (dx f) (0,X.v) Y.v + Y.d i * dx (dy f) (0,X.v) Y.v) +
      (Y.dd i j * dy f (0,X.v) Y.v +
        Y.d j * (X.d i * dx (dy f) (0,X.v) Y.v + Y.d i * dy (dy f) (0,X.v) Y.v)) := rfl


theorem pd_mixed {f : Coord → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Index) (p : Coord) :
    pd i (pd j f) p = pd j (pd i f) p := by
  have hg := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hd (i j : Index) :
      pd i (pd j f) p = fderiv ℝ (fderiv ℝ f) p (Pi.single i 1) (Pi.single j 1) := by
    rw [pd_formula (pd_smooth hf _) p i,
      show pd j f = fun z => fderiv ℝ f z (Pi.single j 1) from
        funext fun z => pd_formula hf z j]
    rw [((hg p).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single j 1) p (𝕜 := ℝ))).fderiv]
    simp
  rw [hd,hd]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _

end Component

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
