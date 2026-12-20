module

public import NullPenrose.Uniformization.SachsDivergentAngular

/-!
# Tangential derivatives of the polar tensors

In the projected covariant derivative all terms involving the
normal index cancel. The remaining coefficients control both the
divergence of the trace-free Hessian and the angular connection.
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

lemma derivative_rank (k i j : Idx) (v : V3) {A B : V3 → ℝ} (ha : ContDiff ℝ 1 A)
    (hb : ContDiff ℝ 1 B) :
    Ambient.deriv (fun m n y => rank y (A y) (B y) m n) k i j v =
      tangentD k A v * sphere i j v + tangentD k B v * axis v i * axis v j -
      B v * height v * (sphere k i v * axis v j + sphere k j v * axis v i) := by
  have hp (l : Idx) : ContDiff ℝ 1 (fun y => axis y l) := (axis_smooth l).of_le (by simp)
  have hd : ContDiff ℝ 1 (sphere i j) := by unfold sphere;fun_prop
  have he : (fun y => rank y (A y) (B y) i j) =
      A * sphere i j + B * (fun y => axis y i) * (fun y => axis y j) := rfl
  have hi : ContDiff ℝ 1 (B * fun y => axis y i) := hb.mul (hp i)
  have hl : ContDiff ℝ 1 (A * sphere i j) := ha.mul hd
  have hr : ContDiff ℝ 1 (B * (fun y => axis y i) * fun y => axis y j) := hi.mul (hp j)
  rw [Ambient.deriv,he,tangent_add _ _ hl hr,
    tangentD_mul _ ha hd,tangentD_mul _ hi (hp j),tangentD_mul _ hb (hp i),
    tangentD_sphere,daxis,daxis]
  simp only [rank,Pi.mul_apply]
  rw [sphere_symm v i k]
  ring

lemma derivative_shape (k i j : Idx) (v : V3) :
    Ambient.deriv shape k i j v = 2 * height v *
      (axis v k * sphere i j v - sphere k i v * axis v j - sphere k j v * axis v i) := by
  have h : ContDiff ℝ 1 width := width_smooth.of_le (by simp)
  have hd : tangentD k (fun y => -width y) v = -(tangentD k width v) := by
    unfold tangentD
    rw [fderiv_fun_neg]
    rfl
  have hc : tangentD k (fun _ => (2:ℝ)) v = 0 := by simp [tangentD]
  unfold shape
  rw [derivative_rank (A := fun y => -width y) (B := fun _ => 2) _ _ _ _
    h.neg contDiff_const,hd,hc,dwidth]
  ring

lemma shape_div (x : Sph) (j : Idx) :
    ∑ i, Ambient.deriv shape i i j (pt x) = -4 * height (pt x) * axis (pt x) j := by
  have he (i : Idx) : Ambient.deriv shape i i j (pt x) =
      -2 * height (pt x) * (sphere i i (pt x) * axis (pt x) j) := by
    rw [derivative_shape]
    ring
  simp only [he,← Finset.mul_sum,← Finset.sum_mul,SkyChart.sphere_trace]
  ring

lemma metric_smooth (a : ℝ) (i j : Idx) : ContDiff ℝ ∞ (metric a i j) :=
  (profiles i j).regular a

lemma rate_smooth (a : ℝ) (i j : Idx) : ContDiff ℝ ∞ (rate a i j) := by
  have h : rate a i j = ((profiles i j).dot.atRadius a) :=
    funext fun y => (profiles_dot a i j y).symm
  rw [h]
  exact (profiles i j).dot.regular a

lemma shape_smooth (i j : Idx) : ContDiff ℝ ∞ (shape i j) := by
  rw [← rate_zero]
  exact rate_smooth _ _ _

end Divergent

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
