module

public import NullPenrose.Uniformization.SachsDivergentMetric

/-!
# Optical tensor for the quadrupole

The metric inverse times the derivative with respect to the
amplitude is the fixed trace-free Hessian. The first variation
of the area vanishes at every amplitude.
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

def reciprocal (a : ℝ) : Two := fun i j y =>
  rank y (eigen a y) (-factor a (width y)) i j

variable (x : Sph)
local notation "v" => pt x

lemma reciprocal_axis (a : ℝ) (i : Idx) :
    ∑ j, reciprocal a i j v * axis v j = eigen (-a) v * axis v i := by
  unfold reciprocal
  rw [rank_action]
  linear_combination -axis v i * eigen_add a v

lemma inverse_eq (a : ℝ) (i j : Idx) :
    Ambient.inverse (metric a - sphere) i j v = reciprocal a i j v + v i * v j := by
  simp only [Ambient.inverse,Ambient.adj,Pi.sub_apply,Finset.sum_sub_distrib,
    metric_trace,SkyChart.sphere_trace]
  unfold metric reciprocal rank sphere
  ring

lemma rate_normal (a : ℝ) (j : Idx) : ∑ i, v i * rate a i j v = 0 :=
  rank_normal _ _ _ _

lemma rate_project (a : ℝ) (i j : Idx) :
    ∑ k, reciprocal a i k v * rate a j k v = shape i j v := by
  unfold reciprocal rate shape
  rw [rank_mul]
  congr 1
  · linear_combination -width v * (eigen_mul a v)
  linear_combination 2*(eigen_mul a v) - eigen a v * (eigen_add a v)

lemma rate_raised (a : ℝ) (i j : Idx) :
    Ambient.raise (metric a - sphere) (rate a) i j v = shape i j v := by
  have hr (l : Idx) : reciprocal a l i v = reciprocal a i l v := rank_symmetric _ _ _ _ _
  have hd (l : Idx) : v l * v i * rate a j l v = v i * (v l * rate a l j v) := by
    have he : rate a j l v = rate a l j v := rank_symmetric _ _ _ _ _
    rw [he]
    ring
  simp only [Ambient.raise,inverse_eq,add_mul,Finset.sum_add_distrib,hr,hd,
    ← Finset.mul_sum,rate_normal,mul_zero,add_zero,rate_project]

lemma evolution (a : ℝ) (i j : Idx) :
    ∑ k, metric a i k v * shape k j v = rate a i j v := by
  have he (k : Idx) : shape k j v = shape j k v := rank_symmetric _ _ _ _ _
  simp only [he]
  unfold metric shape rate
  rw [rank_mul]
  congr 1
  · ring
  linear_combination eigen_add a v

end Divergent

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
