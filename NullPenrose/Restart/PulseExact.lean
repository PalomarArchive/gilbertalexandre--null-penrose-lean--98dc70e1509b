module

public import NullPenrose.Restart.PulseDivergence

/-!
# The meridional connection admits a global smooth potential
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

open Amplitude (axis)

def primitiveX (f : Scalar) (p : Params) (y : ℝ) := ∫ t in (0:ℝ)..p.2, f (p.1,t) y

section

variable {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry)
include hf

lemma swap_smooth : ContDiff ℝ ∞ (fun z : Params × ℝ => f (z.1.1,z.2) z.1.2) := by
  have h := hf.comp (show ContDiff ℝ ∞ (fun z : Params × ℝ =>
    ((z.1.1,z.2),z.1.2)) by fun_prop)
  simpa only [uncurry,comp_def] using! h

theorem primitiveX_smooth : ContDiff ℝ ∞ (primitiveX f).uncurry := by
  have hc := primitive_smooth (f := fun z : Params => fun x => f (z.1,x) z.2)
    (swap_smooth hf) 0
  have h := hc.comp (show ContDiff ℝ ∞ (fun z : Params × ℝ =>
    ((z.1.1,z.2),z.1.2)) by fun_prop)
  simpa only [uncurry,comp_def,primitiveX] using! h

theorem primitiveX_dx : dx (primitiveX f) = f := by
  funext p y
  exact (dx_spec (primitiveX_smooth hf) p y).unique
    (primitive_diff (f := fun z : Params => fun x => f (z.1,x) z.2)
      (swap_smooth hf) 0 (p.1,y) p.2)

theorem meridian_exact (δ s : ℝ) :
    tgrad (fun x => atSheet (primitiveX f) δ (s,x)) =
      (fun x => meridianField f δ (s,x)) := by
  funext x
  have hh : grad (fun u => atSheet (primitiveX f) δ (s,u)) x =
      atSheet f δ (s,x) • axis := by
    ext i
    rw [grad,sheet_sky (primitiveX_smooth hf),primitiveX_dx hf]
    fin_cases i <;> simp [axis,atSheet]
  rw [tgrad,hh,tproj,smul_dotProduct,smul_eq_mul,mul_smul,← smul_sub]
  rfl

end

end Pulse

end RN


end

end NullPenrose.ShearedFit
