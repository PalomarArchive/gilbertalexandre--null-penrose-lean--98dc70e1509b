module

public import NullPenrose.Uniformization.SachsDivergentGamma

/-!
# Traces of the polar angular connection

The ordinary trace vanishes because the determinant is constant.
Contracting with the trace-free Hessian instead leaves a single
projected axial component.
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

variable (x : Sph)
local notation "v" => pt x

lemma gamma_trace (a : ℝ) (j : Idx) :
    ∑ i, Ambient.gamma (metric a - sphere) i i j v = 0 := by
  have he (i : Idx) : Ambient.gamma (metric a - sphere) i i j v =
      linear a v * (axis v i*sphere j i v + axis v j*sphere i i v) +
      cubic a v * axis v j * (axis v i * axis v i) +
      radial a v * (axis v i * sphere j i v) := by
    rw [gamma_formula,sphere_symm v i j]
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,axis_sphere,axis_length,SkyChart.sphere_trace]
  linear_combination axis v j * cubic_width a v

lemma gamma_normal (a : ℝ) (i j : Idx) :
    ∑ l, v l * Ambient.gamma (metric a - sphere) l i j v = 0 := by
  have he (l : Idx) : v l * Ambient.gamma (metric a - sphere) l i j v =
      linear a v * (axis v i*(v l*sphere l j v) + axis v j*(v l*sphere l i v)) +
      (cubic a v * axis v i * axis v j + radial a v * sphere i j v) * (v l * axis v l) := by
    rw [gamma_formula,sphere_symm v l j,sphere_symm v l i]
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,projection_normal,axis_normal,
    mul_zero,add_zero]

lemma gamma_project (a : ℝ) (i j : Idx) :
    ∑ l, Ambient.gamma (metric a - sphere) l i j v * sphere i l v =
      Ambient.gamma (metric a - sphere) i i j v := by
  have he (l : Idx) : Ambient.gamma (metric a - sphere) l i j v * (v i * v l) =
      v i * (v l * Ambient.gamma (metric a - sphere) l i j v) := by ring
  simp only [sphere,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,he,← Finset.mul_sum,gamma_normal,mul_zero,sub_zero]

lemma gamma_axis (a : ℝ) (i j : Idx) :
    ∑ l, Ambient.gamma (metric a - sphere) l i j v * axis v l =
      (-linear a v - radial a v) * axis v i * axis v j +
      radial a v * width v * sphere i j v := by
  have he (l : Idx) : Ambient.gamma (metric a - sphere) l i j v * axis v l =
      linear a v * (axis v i*(axis v l*sphere j l v) + axis v j*(axis v l*sphere i l v)) +
      (cubic a v * axis v i * axis v j + radial a v * sphere i j v) * (axis v l * axis v l) := by
    rw [gamma_formula]
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,axis_sphere,axis_length]
  linear_combination axis v i * axis v j * cubic_width a v

lemma gamma_contraction (a : ℝ) (j : Idx) :
    ∑ i, ∑ l, Ambient.gamma (metric a - sphere) l i j v * shape i l v =
      -2 * linear a v * width v * axis v j := by
  have he (i l : Idx) : Ambient.gamma (metric a - sphere) l i j v * shape i l v =
      -width v * (Ambient.gamma (metric a - sphere) l i j v * sphere i l v) +
      2 * axis v i * (Ambient.gamma (metric a - sphere) l i j v * axis v l) := by
    unfold shape rank
    ring
  have hf (i : Idx) : 2 * axis v i *
      ((-linear a v - radial a v) * axis v i * axis v j + radial a v * width v * sphere i j v) =
      2 * (-linear a v - radial a v) * axis v j * (axis v i * axis v i) +
      2 * radial a v * width v * (axis v i * sphere j i v) := by
    rw [sphere_symm v i j]
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,gamma_axis,gamma_project,hf,
    gamma_trace,axis_length,axis_sphere]
  ring

end Divergent

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
