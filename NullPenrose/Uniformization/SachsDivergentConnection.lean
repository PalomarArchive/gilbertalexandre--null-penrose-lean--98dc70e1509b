module

public import NullPenrose.Uniformization.SachsDivergentTensor

/-!
# Polar connection with the first index lowered

The coefficient of the polar direction is kept as a smooth
divided difference. Its derivative enters only through a product
with the squared length of the projected axis.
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

open Sobolev (tangentD)

def slope (a s : ℝ) := _root_.deriv (factor a) s

lemma factor_regular (a : ℝ) : ContDiff ℝ ∞ (factor a) :=
  factor_smooth.comp (contDiff_const.prodMk contDiff_id)

lemma slope_identity (a s : ℝ) :
    slope a s * s = a * (Real.exp (a*s) + Real.exp (-a*s)) - factor a s := by
  have hd := (((factor_regular a).differentiable (by simp) s).hasDerivAt).mul
    (hasDerivAt_id' s)
  have ht : HasDerivAt (fun u => Real.exp (a*u) - Real.exp (-a*u))
      (slope a s * s + factor a s * 1) s :=
    hd.congr_of_eventuallyEq (Eventually.of_forall fun u => (factor_identity a u).symm)
  have he := ht.unique
    ((((hasDerivAt_id' s).const_mul a).exp).sub (((hasDerivAt_id' s).const_mul (-a)).exp))
  linear_combination he

lemma eigen_smooth (a : ℝ) : ContDiff ℝ ∞ (eigen a) :=
  (contDiff_const.mul width_smooth).exp

lemma deigen (a : ℝ) (v : V3) (k : Idx) :
    tangentD k (eigen a) v = -2 * a * height v * eigen a v * axis v k := by
  change tangentD k ((fun t => Real.exp (a*t)) ∘ width) v = _
  rw [tangent_chain (g := fun t => Real.exp (a*t)) _ _ (width_smooth.of_le (by simp))
    (((hasDerivAt_id' (width v)).const_mul a).exp),dwidth]
  unfold eigen
  ring

lemma dfactor (a : ℝ) (v : V3) (k : Idx) :
    tangentD k (fun z => factor a (width z)) v =
      -2 * height v * slope a (width v) * axis v k := by
  change tangentD k (factor a ∘ width) v = _
  rw [tangent_chain _ _ (width_smooth.of_le (by simp))
    (((factor_regular a).differentiable (by simp) (width v)).hasDerivAt),dwidth]
  unfold slope
  ring

lemma derivative_metric (a : ℝ) (k i j : Idx) (v : V3) :
    Ambient.deriv (metric a - sphere) k i j v =
      2*a*height v*eigen (-a) v*axis v k*sphere i j v -
      2*height v*slope a (width v)*axis v k*axis v i*axis v j -
      factor a (width v)*height v*(sphere k i v*axis v j + sphere k j v*axis v i) := by
  have hp : ContDiff ℝ 1 (sphere i j) := by unfold sphere;fun_prop
  have hm := (metric_smooth a i j).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have he : Ambient.deriv (metric a - sphere) k i j v =
      Ambient.deriv (metric a) k i j v := by
    simp only [Ambient.deriv,Pi.sub_apply]
    rw [tangentD_sub k hm hp,tangentD_sphere,sphere_symm v i k]
    ring
  rw [he]
  unfold metric
  rw [derivative_rank (A := eigen (-a)) (B := fun z => factor a (width z))
    _ _ _ _ ((eigen_smooth _).of_le (by simp))
    (((factor_regular a).comp width_smooth).of_le (by simp)),deigen,dfactor]
  ring

lemma lower_metric (a : ℝ) (l i j : Idx) (v : V3) :
    Ambient.lower (metric a - sphere) l i j v =
      a*height v*eigen (-a) v * (axis v i*sphere j l v + axis v j*sphere i l v) -
      height v*slope a (width v)*axis v i*axis v j*axis v l -
      height v*(factor a (width v)+a*eigen (-a) v)*sphere i j v*axis v l := by
  simp only [Ambient.lower,derivative_metric,sphere_symm v l j,sphere_symm v l i,
    sphere_symm v j i]
  ring

end Divergent

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
