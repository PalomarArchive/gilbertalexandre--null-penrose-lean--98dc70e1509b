module

public import NullPenrose.Uniformization.SachsDivergentProfile

/-!
# The quadrupole and its trace-free Hessian

The projected polar axis is a smooth tangent vector even at the
poles. Linear combinations of its tensor square and the round
projection are closed under composition and contraction.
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

def height (v : V3) := v 2
def width (v : V3) := 1 - height v^2
def harmonic (v : V3) := height v^2 - 1/3
def axis (v : V3) (i : Idx) := sphere 2 i v
def rank (v : V3) (a b : ℝ) (i j : Idx) :=
  a * sphere i j v + b * axis v i * axis v j

def shape : Two := fun i j v => rank v (-width v) 2 i j

lemma sphere_symm (v : V3) (i j : Idx) : sphere i j v = sphere j i v := by
  simp [sphere,eq_comm,mul_comm]

lemma sphere_axis (v : V3) (i : Idx) : sphere i 2 v = axis v i := sphere_symm _ _ _

lemma axis_axis (v : V3) : axis v 2 = width v := by
  simp [sphere,axis,width,height,sq]

lemma rank_symmetric (v : V3) (a b : ℝ) (i j : Idx) :
    rank v a b i j = rank v a b j i := by
  rw [rank,rank,sphere_symm v i j]
  ring

variable (x : Sph)
local notation "v" => pt x

lemma projection_normal (j : Idx) : ∑ i, v i * sphere i j v = 0 := by
  have h : ∑ i, v i * v i = 1 := pt_dot_self x
  simp only [sphere,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,← mul_assoc,← Finset.sum_mul,h,one_mul,sub_self]

lemma axis_normal : ∑ i, v i * axis v i = 0 := by
  simp only [← sphere_axis,projection_normal]

lemma rank_normal (a b : ℝ) (j : Idx) : ∑ i, v i * rank v a b i j = 0 := by
  have ht (i : Idx) : v i * (b * axis v i * axis v j) =
      b * (v i * axis v i) * axis v j := by ring
  simp only [rank,mul_add,ht,mul_left_comm (v _) a,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,axis_normal,projection_normal,mul_zero,zero_mul,add_zero]

lemma axis_sphere (i : Idx) : ∑ j, axis v j * sphere i j v = axis v i := by
  simp only [← sphere_axis,SkyChart.sphere_project]

lemma axis_length : ∑ i, axis v i * axis v i = width v :=
  (axis_sphere x 2).trans (axis_axis v)

lemma rank_action (a b : ℝ) (i : Idx) :
    ∑ j, rank v a b i j * axis v j = (a + b * width v) * axis v i := by
  have ht (j : Idx) : a * sphere i j v * axis v j = a * (axis v j * sphere i j v) := by ring
  simp only [rank,add_mul,ht,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    axis_sphere,axis_length]
  ring

lemma rank_trace (a b : ℝ) : ∑ i, rank v a b i i = 2*a + b * width v := by
  simp only [rank,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    SkyChart.sphere_trace,axis_length]
  ring

lemma shape_zero : ∑ i, shape i i v = 0 := by
  rw [show (fun i => shape i i v) = (fun i => rank v (-width v) 2 i i) from rfl,
    rank_trace]
  ring

end Divergent

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
