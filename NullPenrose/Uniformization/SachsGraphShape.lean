module

public import NullPenrose.Uniformization.SachsGraphStrainJet

/-!
# Intrinsic derivative of the shear

Relate the connection derivative of the mixed optical tensor to the
indexed angular divergence in the luminosity constraints. All ambient
derivatives are evaluated on projected directions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.ShearedFit.Horizon.Gaussian
open Luminosity Ambient NullPenrose.Potential.Schauder

namespace SachsGraph

open Sobolev.ContinuousGradient

def covS (X : Fields) (r : ℝ) (y b c : V3) :=
  fderiv ℝ (strain X r) y (project y b) c +
    (strain X r y c ⬝ᵥ b) • y + (y ⬝ᵥ c) • strain X r y b +
    Γ X r y b (strain X r y c) - strain X r y (Γ X r y b c)

lemma covS_left (X : Fields) (r : ℝ) (y b c : V3) :
    covS X r y b c = ∑ i, b i • covS X r y (basis i) c := by
  apply expand_linear (fun v => covS X r y v c)
  · intro u v
    simp only [covS,map_add,add_apply,dotProduct_add,add_smul,smul_add]
    module
  intro t v
  simp only [covS,map_smul,smul_apply,dotProduct_smul,smul_eq_mul]
  module

lemma covS_right (X : Fields) (r : ℝ) (y b c : V3) :
    covS X r y b c = ∑ i, c i • covS X r y b (basis i) := by
  apply expand_linear (fun v => covS X r y b v)
  · intro u v
    simp only [covS,map_add,dotProduct_add,add_dotProduct,add_smul]
    module
  intro t v
  simp only [covS,map_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  module

variable {X : Fields} {p : Ex} {a r : ℝ} {x : Sph} {u v : V3}
    (Y : Smooth.Orders X) (h : X.Kinematics p a) (hr : a < r)

include h hr

lemma strain_diff_entry (x : Sph) (l i j : Idx) :
    fderiv ℝ (strain X r) (pt x) (project (pt x) (basis l)) (basis j) i =
      Sobolev.tangentD l (Ambient.raise (pert X r) (X.g.dot.atRadius r) i j) (pt x) / 2 := by
  let s := Sobolev.scale p
  have hd := (strain_slice X r (n := 1)).differentiable one_ne_zero (pt x)
  have hj := hd.clm_apply (differentiableAt_const (basis j))
  have hd' : DifferentiableAt ℝ (Ambient.raise (pert X r) (X.g.dot.atRadius r) i j) (pt x) :=
    (raise_cont ((X.g.sky_extends p r).sub extends_sphere)
      (X.g.dot.sky_extends p r).at_one i j).differentiable one_ne_zero _
  have he := tangent_congr (F := CK.coord i ∘ fun y => strain X r y (basis j))
    (G := fun y => (2:ℝ)⁻¹ * Ambient.raise (pert X r) (X.g.dot.atRadius r) i j y)
    (fun z => (strain_entry h hr z i j).trans (by ring))
    ((CK.coord i).differentiableAt.comp _ hj) (hd'.const_mul _)
    (dot_flip (project_tan x (basis l)))
  rw [fderiv_comp _ (CK.coord i).differentiableAt hj,(CK.coord i).fderiv,
    ContinuousLinearMap.comp_apply,applied_diff hd,fderiv_fun_mul
      (differentiableAt_const _) hd'] at he
  simp only [add_apply,smul_apply,smul_eq_mul,fderiv_const_apply,zero_apply,mul_zero,
    add_zero] at he
  rw [← div_eq_inv_mul] at he
  exact he

lemma covS_component (x : Sph) (l i j : Idx) :
    covS X r (pt x) (basis l) (basis j) i =
      shapeDerivative (X.g.atRadius r) (X.g.dot.atRadius r) l i j (pt x) := by
  have ha := sum_axes (Γ X r (pt x) (basis l)) (strain X r (pt x) (basis j))
  have hb := sum_axes (strain X r (pt x)) (Γ X r (pt x) (basis l) (basis j))
  rw [covS,ha,hb]
  simp only [shapeDerivative,Ambient.deriv,Finset.sum_apply,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,coordinate_dot,strain_diff_entry h hr,Γ_component,
    strain_entry h hr,pert,Finset.sum_sub_distrib,← mul_div_assoc,div_mul_eq_mul_div,
    mul_comm (Ambient.raise _ _ _ _ _) (Ambient.gamma _ _ _ _ _),← Finset.sum_div]
  ring

lemma shear_component (x : Sph) (c : V3) :
    (fun j => X.divShear r j (pt x)) ⬝ᵥ c =
      ∑ i, covS X r (pt x) (basis i) c i := by
  rw [dotProduct_comm]
  simp only [covS_right X r (pt x) _ c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    covS_component h hr,Fields.divShear,shearDiv,dotProduct,Finset.mul_sum]
  exact Finset.sum_comm

include Y

lemma covS_tan (x : Sph) (b c : V3) :
    covS X r (pt x) b c ⬝ᵥ pt x = 0 := by
  simp only [covS,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,pt_dot_self,
    Γ_tan h hr,strain_tan Y h hr,strain_deriv_tan Y h hr (dot_flip (project_tan x b))]
  simp only [project_apply,dotProduct_sub,dotProduct_smul,strain_tan Y h hr,smul_eq_mul]
  ring

lemma shear_trace (F : Dyad x (metric X r (pt x)) u v) (c : V3) :
    (fun j => X.divShear r j (pt x)) ⬝ᵥ c =
      covS X r (pt x) u c ⬝ᵥ metric X r (pt x) u +
      covS X r (pt x) v c ⬝ᵥ metric X r (pt x) v := by
  have he (d e : V3) : covS X r (pt x) d c ⬝ᵥ e =
      ∑ i, d i * (covS X r (pt x) (basis i) c ⬝ᵥ e) := by
    rw [covS_left]
    simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [shear_component h hr,F.diagonal (fun i => covS X r (pt x) (basis i) c)]
  rw [← he,← he,← he,covS_tan Y h hr,add_zero]

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
