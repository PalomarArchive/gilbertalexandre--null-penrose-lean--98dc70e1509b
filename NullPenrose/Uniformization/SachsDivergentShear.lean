module

public import NullPenrose.Uniformization.SachsDivergentTrace

/-!
# Shear and its angular divergence

A radial rate b times the amplitude derivative gives shape bH/2.
The Hessian and the connection contraction supply its divergence
at any positive or negative value of the amplitude.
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

def scaled (a b : ℝ) : Two := fun i j y => b * rate a i j y

lemma inverse_regular (a : ℝ) (i j : Idx) :
    ContDiff ℝ ∞ (Ambient.inverse (metric a - sphere) i j) := by
  have hs (k l : Idx) : ContDiff ℝ ∞ (sphere k l) := by unfold sphere;fun_prop
  have ht (k l : Idx) := (metric_smooth a k l).sub (hs k l)
  exact contDiff_const.add (((ContDiff.sum fun k _ => ht k k).mul (hs i j)).sub (ht i j))

lemma raised_regular (a b : ℝ) (i j : Idx) :
    ContDiff ℝ ∞ (Ambient.raise (metric a - sphere) (scaled a b) i j) :=
  ContDiff.sum fun k _ => (inverse_regular a k i).mul (contDiff_const.mul (rate_smooth a j k))

variable (x : Sph)
local notation "v" => pt x

lemma raised_scaled (a b : ℝ) (i j : Idx) :
    Ambient.raise (metric a - sphere) (scaled a b) i j v = b * shape i j v := by
  rw [← rate_raised x a i j,Ambient.raise,Ambient.raise,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma derivative_scaled (a b : ℝ) (k i j : Idx) :
    Ambient.deriv (Ambient.raise (metric a - sphere) (scaled a b)) k i j v =
      b * Ambient.deriv shape k i j v := by
  have hh : ContDiff ℝ 1 (shape i j) := (shape_smooth i j).of_le (by simp)
  have hd := tangent_congr x k ((raised_regular a b i j).of_le (by simp))
    (contDiff_const.mul hh) (fun y => raised_scaled y a b i j)
  have hm : tangentD k (fun y => b * shape i j y) v = b * tangentD k (shape i j) v := by
    unfold tangentD
    rw [fderiv_const_mul (hh.differentiable one_ne_zero _)]
    rfl
  simp only [Ambient.deriv,hd,hm,raised_scaled]
  ring

lemma shear_div (a b : ℝ) (j : Idx) :
    shearDiv (metric a) (scaled a b) j v =
      b * (-2 + a * width v) * height v * axis v j := by
  have ht (k : Idx) : ∑ i, Ambient.gamma (metric a - sphere) i i k v *
      (b * shape k j v) = 0 := by rw [← Finset.sum_mul,gamma_trace,zero_mul]
  have hγ : ∑ i, ∑ k, Ambient.gamma (metric a - sphere) i i k v * (b * shape k j v) = 0 := by
    rw [Finset.sum_comm]
    simp only [ht,Finset.sum_const_zero]
  simp only [shearDiv,shapeDerivative,derivative_scaled,raised_scaled,
    ← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,hγ,← Finset.mul_sum,
    shape_div]
  simp only [mul_left_comm (Ambient.gamma _ _ _ _ _) b,← Finset.mul_sum,gamma_contraction,linear]
  ring

lemma trace_norm (a b : ℝ) :
    traceSq (metric a) (scaled a b) v = b^2 * width v^2/2 := by
  have he (i j : Idx) : b * shape i j v / 2 * (b * shape j i v / 2) =
      b^2/4 * (shape i j v * shape j i v) := by ring
  simp only [traceSq,raised_scaled,he,← Finset.mul_sum,shape_square]
  ring

end Divergent

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
