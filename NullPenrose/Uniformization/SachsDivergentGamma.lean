module

public import NullPenrose.Uniformization.SachsDivergentConnection

/-!
# Connection of the exponential quadrupole

The three invariant tensors built from the projected axis and
the round screen suffice. The coefficient relation expresses
the fixed area element.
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

def linear (a : ℝ) (y : V3) := a * height y
def cubic (a : ℝ) (y : V3) :=
  -height y * (2*a*factor a (width y) + slope a (width y)) * eigen (-a) y
def radial (a : ℝ) (y : V3) :=
  -height y * (factor a (width y)+a*eigen (-a) y) * eigen (-a) y

lemma cubic_width (a : ℝ) (y : V3) :
    cubic a y * width y = -3 * linear a y - radial a y := by
  have hs : slope a (width y) * width y =
      a * (eigen a y + eigen (-a) y) - factor a (width y) := slope_identity _ _
  unfold cubic linear radial
  linear_combination -height y * eigen (-a) y * hs -
    2 * a * height y * eigen (-a) y * eigen_add a y -
    3 * a * height y * eigen_mul a y

variable (x : Sph)
local notation "v" => pt x

lemma inverse_sphere (a : ℝ) (i j : Idx) :
    ∑ l, Ambient.inverse (metric a - sphere) i l v * sphere j l v = reciprocal a i j v := by
  have hn : ∑ l, v l * sphere j l v = 0 := by
    simpa only [fun l => sphere_symm v l j] using projection_normal x j
  simp only [inverse_eq,reciprocal,add_mul,Finset.sum_add_distrib,rank_project,mul_assoc,
    ← Finset.mul_sum,hn,mul_zero,add_zero]

lemma inverse_axis (a : ℝ) (i : Idx) :
    ∑ l, Ambient.inverse (metric a - sphere) i l v * axis v l =
      eigen (-a) v * axis v i := by
  simp only [inverse_eq,add_mul,Finset.sum_add_distrib,reciprocal_axis,mul_assoc,
    ← Finset.mul_sum,axis_normal,mul_zero,add_zero]

lemma gamma_formula (a : ℝ) (l i j : Idx) :
    Ambient.gamma (metric a - sphere) l i j v =
      linear a v * (axis v i*sphere j l v + axis v j*sphere i l v) +
      cubic a v * axis v i * axis v j * axis v l + radial a v * sphere i j v * axis v l := by
  let Q := Ambient.inverse (metric a - sphere)
  have he (b : Idx) : Q l b v * Ambient.lower (metric a - sphere) b i j v =
      a*height v*eigen (-a) v * (axis v i*(Q l b v*sphere j b v) +
        axis v j*(Q l b v*sphere i b v)) -
      height v*slope a (width v)*axis v i*axis v j*(Q l b v*axis v b) -
      height v*(factor a (width v)+a*eigen (-a) v)*sphere i j v*(Q l b v*axis v b) := by
    rw [lower_metric]
    ring
  unfold Q at he
  simp only [Ambient.gamma,he,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    inverse_sphere,inverse_axis,reciprocal,rank]
  rw [sphere_symm v l i,sphere_symm v l j]
  unfold linear cubic radial
  linear_combination a * height v * (axis v i * sphere j l v + axis v j * sphere i l v) *
    eigen_mul a v

end Divergent

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
