module

public import NullPenrose.Uniformization.SachsCylinderOptical

/-!
# Angular connection from the induced metric
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Foliation

open Jet
open Sachs.Metric (Dir Label)

variable {D : Cylinder} {a r : ℝ} {X : Fields} {L : D.Foliation a}

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma derivative_angular (x : Sph) (i j k : Idx) :
    d (dir (some i)) (L.gram (.axis j) (.axis k)) (r,pt x) =
      r ^ 2 * Sobolev.tangentD i (X.g.atRadius r j k) (pt x) := by
  have hf := (H.joint.gram_cont (.axis j) (.axis k)).differentiable one_ne_zero (r,pt x)
  have hd := ((X.g j k).regular r).differentiable (by simp) (pt x)
  have he : (fun y => L.gram (.axis j) (.axis k) (r,pt y)) =
      fun y => r^2 * (X.g j k).atRadius r (pt y) :=
    funext fun y => H.angular hr y j k
  rw [Jet.trace i r x hf,he,AngularFrame.D_trace i x (hd.const_mul (r^2)),
    fderiv_const_mul hd]
  rfl

lemma metric_angular (x : Sph) (i j k : Idx) :
    L.lowerFrame (some i) (.axis j) (.axis k) (r,pt x) +
      L.lowerFrame (some i) (.axis k) (.axis j) (r,pt x) =
      r^2 * Ambient.deriv (X.g.atRadius r) i j k (pt x) -
        pt x j * (r^2 * (X.g i k).atPoint r x) - pt x k * (r^2 * (X.g i j).atPoint r x) := by
  rw [← H.gram_rate,H.derivative_angular hr,Ambient.deriv]
  change _ = r^2 * (_ + pt x j * (X.g i k).atPoint r x + pt x k * (X.g j i).atPoint r x) - _ - _
  rw [H.symmetric hr x j i]
  ring

lemma commutator_angular (x : Sph) (i j k : Idx) :
    L.lowerFrame (some i) (.axis j) (.axis k) (r,pt x) -
      L.lowerFrame (some j) (.axis i) (.axis k) (r,pt x) =
      pt x i * (r^2 * (X.g j k).atPoint r x) - pt x j * (r^2 * (X.g i k).atPoint r x) := by
  rw [H.torsion_angular,gram,gram,H.angular hr,H.angular hr]

lemma lower_angular (x : Sph) (i j k : Idx) :
    L.lowerFrame (some i) (.axis j) (.axis k) (r,pt x) =
      (product X).lowered (Sachs.point r x) (Sachs.screen x i) (.axis j) (.axis k) := by
  let s := Sobolev.scale Sachs.exponent
  rw [H.screen.lowered_angular hr,product_slice,Ambient.lower]
  simp only [deriv_sub_sphere (X.g.sky_extends Sachs.exponent r)]
  have a₁ := H.metric_angular hr x i j k
  have a₂ := H.metric_angular hr x j i k
  have a₃ := H.metric_angular hr x k i j
  have b₁ := H.commutator_angular hr x i j k
  have b₂ := H.commutator_angular hr x i k j
  have b₃ := H.commutator_angular hr x j k i
  rw [H.symmetric hr x j i] at a₂ b₃
  rw [H.symmetric hr x k i] at a₃ b₃
  rw [H.symmetric hr x k j] at a₃ b₂
  linarith only [a₁,a₂,a₃,b₁,b₂,b₃]

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
