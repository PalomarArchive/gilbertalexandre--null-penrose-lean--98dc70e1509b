module

public import NullPenrose.Uniformization.SachsDivergentProduct

/-!
# The exponential quadrupole metric

In the direction of the projected axis the metric is multiplied
by exp(a·width), and in the perpendicular direction by its inverse.
The cofactor is obtained by reversing the sign of a.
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

def eigen (a : ℝ) (y : V3) := Real.exp (a*width y)

def metric (a : ℝ) : Two := fun i j y =>
  rank y (eigen (-a) y) (factor a (width y)) i j

def rate (a : ℝ) : Two := fun i j y =>
  rank y (-width y * eigen (-a) y) (eigen a y + eigen (-a) y) i j

def profiles (i j : Idx) : Coeff where
  val z := metric z.1 i j z.2
  smooth := by
    have hs : ContDiff ℝ ∞ (fun z : ℝ × V3 => width z.2) := by unfold width height;fun_prop
    have hf := factor_smooth.comp ((contDiff_fst (E := ℝ)).prodMk hs)
    exact ((contDiff_fst.neg.mul hs).exp.mul (by unfold sphere;fun_prop)).add
      ((hf.mul (by unfold axis sphere;fun_prop)).mul (by unfold axis sphere;fun_prop))

lemma metric_zero : metric 0 = sphere := by
  ext i j y
  simp [metric,rank,eigen,factor_zero]

lemma rate_zero : rate 0 = shape := by
  ext i j y
  simp [rate,shape,eigen,one_add_one_eq_two]

lemma metric_derivative (a : ℝ) (i j : Idx) (y : V3) :
    HasDerivAt (fun t => metric t i j y) (rate a i j y) a := by
  have hu := (((hasDerivAt_id' a).neg).mul_const (width y)).exp
  refine ((hu.mul_const (sphere i j y)).add (((factor_derivative a (width y)).mul_const
    (axis y i)).mul_const (axis y j))).congr_deriv ?_
  simp only [rate,rank,eigen,Pi.neg_apply]
  ring

lemma profiles_dot (a : ℝ) (i j : Idx) (y : V3) :
    (profiles i j).dot.val (a,y) = rate a i j y :=
  (Sobolev.slice_hasDeriv (profiles i j).smooth a y).unique (metric_derivative a i j y)

lemma eigen_add (a : ℝ) (y : V3) :
    eigen (-a) y + factor a (width y) * width y = eigen a y := by
  rw [factor_identity,eigen,eigen]
  ring

lemma eigen_mul (a : ℝ) (y : V3) : eigen (-a) y * eigen a y = 1 := by
  rw [eigen,eigen,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]

variable (x : Sph)
local notation "v" => pt x

lemma metric_symm (a : ℝ) (i j : Idx) : metric a i j v = metric a j i v :=
  rank_symmetric _ _ _ _ _

lemma metric_normal (a : ℝ) (j : Idx) : ∑ i, v i * metric a i j v = 0 :=
  rank_normal _ _ _ _

lemma metric_area (a : ℝ) : det2 (metric a) v = 2 := by
  rw [rank_det x (eigen (-a) v) (factor a (width v)) (fun _ _ => rfl),eigen_add,
    mul_assoc,eigen_mul,mul_one]

lemma metric_action (a : ℝ) (i : Idx) :
    ∑ j, metric a i j v * axis v j = eigen a v * axis v i := by
  unfold metric
  rw [rank_action,eigen_add]

lemma metric_trace (a : ℝ) : ∑ i, metric a i i v = eigen (-a) v + eigen a v := by
  unfold metric
  rw [rank_trace]
  linear_combination eigen_add a v

end Divergent

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
