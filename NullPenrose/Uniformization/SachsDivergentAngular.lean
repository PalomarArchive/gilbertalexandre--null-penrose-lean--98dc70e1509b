module

public import NullPenrose.Uniformization.SachsDivergentRate

/-!
# Angular calculus of the polar direction

The height has round Hessian minus the height times the round
metric. These formulas are polynomial and hold at the poles.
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

namespace Divergent

open scoped ContDiff
open Sobolev.ContinuousGradient (coordinate_dot)

open Sobolev (tangentD tangentD_mul)
open GeometricPullback

lemma width_smooth : ContDiff ℝ ∞ width := by unfold width height; fun_prop
lemma height_smooth : ContDiff ℝ ∞ height := by unfold height; fun_prop
lemma axis_smooth (i : Idx) : ContDiff ℝ ∞ (fun y => axis y i) := by
  unfold axis sphere
  fun_prop

lemma tangent_congr (x : Sph) (k : Idx) {f g : V3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (he : ∀ y : Sph, f (pt y) = g (pt y)) :
    tangentD k f (pt x) = tangentD k g (pt x) := by
  rw [tangentD,tangentD,← AngularFrame.D_trace k x (hf.differentiable one_ne_zero _),
    ← AngularFrame.D_trace k x (hg.differentiable one_ne_zero _),
    show (fun y => f (pt y)) = fun y => g (pt y) from funext he]

lemma tangent_add (v : V3) (k : Idx) {f g : V3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) :
    tangentD k (f + g) v = tangentD k f v + tangentD k g v := by
  rw [tangentD,fderiv_add (hf.differentiable one_ne_zero _) (hg.differentiable one_ne_zero _)]
  rfl

lemma tangent_chain (v : V3) (k : Idx) {f : V3 → ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : HasDerivAt g c (f v)) :
    tangentD k (g ∘ f) v = c * tangentD k f v := by
  rw [tangentD,(hg.hasFDerivAt.comp v (hf.differentiable one_ne_zero v).hasFDerivAt).fderiv]
  simp [tangentD,mul_comm]

lemma dheight (y : V3) (k : Idx) : tangentD k height y = axis y k := by
  change fderiv ℝ (CK.coord 2) y (project y (basis k)) = _
  rw [(CK.coord 2).fderiv,project_apply,coordinate_dot]
  change (basis k - y k • y) 2 = axis y k
  simp [axis,sphere,basis,Pi.single_apply,eq_comm,mul_comm]

lemma daxis (y : V3) (k i : Idx) :
    tangentD k (fun z => axis z i) y = -(axis y k * y i + height y * sphere k i y) := by
  rw [show (fun z => axis z i) = sphere 2 i from rfl,tangentD_sphere,sphere_axis]
  rfl

lemma dwidth (y : V3) (k : Idx) : tangentD k width y = -2 * height y * axis y k := by
  change tangentD k ((fun u => 1-u^2) ∘ height) y = _
  rw [tangent_chain (g := fun u => 1-u^2) _ _ (height_smooth.of_le (by simp))
    ((hasDerivAt_const (height y) (1:ℝ)).sub ((hasDerivAt_id' (height y)).pow 2)),dheight]
  ring

end Divergent

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
