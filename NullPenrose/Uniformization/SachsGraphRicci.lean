module

public import NullPenrose.Uniformization.SachsGraphRiemann

/-!
# Curvature contraction on the luminosity levels

Both appearances of the radial direction drop out of the Ricci
trace. The scalar curvature reduces to the two ordered sectional
curvatures of an orthonormal pair on the screen.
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

variable {X : Fields} {p : Ex} {a r : ℝ} (Y : Smooth.Orders X) (h : X.Kinematics p a) (hr : a < r)

lemma R_same (X : Fields) (r : ℝ) (y b c : V3) : R X r y b b c = 0 := by
  simp [R]

lemma ricci_contraction (X : Fields) (p : Ex) (r : ℝ) (x : Sph) (b c : V3) :
    ∑ i, ∑ j, b i * c j * Ambient.ricci (pert X r) i j (pt x) =
      ∑ l, R X r (pt x) (basis l) c b l := by
  simp_rw [← R_ricci X p]
  have he (l : Idx) :
      R X r (pt x) (basis l) c b l =
      ∑ i, ∑ j, b i * c j * R X r (pt x) (basis l) (basis j) (basis i) l := by
    rw [R_right]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [R_mid]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  simp only [he,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include h hr

lemma Γ_left_normal (x : Sph) (b : V3) :
    Γ X r (pt x) (pt x) b = 0 := by rw [Γ_symm h hr,Γ_normal h hr]

lemma covΓ_tan (x : Sph) (b c e : V3) :
    covΓ X r (pt x) b c e ⬝ᵥ pt x = 0 := by
  simp only [covΓ,add_dotProduct,smul_dotProduct,smul_eq_mul,pt_dot_self,Γ_tan h hr,
    Γ_deriv_tan h hr x (dot_flip (project_tan x b))]
  simp only [project_apply,dotProduct_sub,dotProduct_smul,Γ_tan h hr,smul_eq_mul]
  ring

lemma R_tan (x : Sph) (b c e : V3) :
    R X r (pt x) b c e ⬝ᵥ pt x = 0 := by
  have ht (d : V3) : project (pt x) d ⬝ᵥ pt x = 0 := dot_flip (project_tan x d)
  simp only [R,add_dotProduct,sub_dotProduct,smul_dotProduct,covΓ_tan h hr,
    Γ_tan h hr,ht,smul_zero,add_zero,sub_zero]

lemma R_radial (x : Sph) (b : V3) :
    R X r (pt x) b (pt x) (pt x) = 0 := by
  have ht : project (pt x) b ⬝ᵥ pt x = 0 := dot_flip (project_tan x b)
  simp only [R,covΓ,project_self,zero_dotProduct,ht,Γ_normal h hr,Γ_left_normal h hr,
    Γ_deriv_normal h hr x ht,map_zero,zero_apply,neg_zero,zero_smul,smul_zero,add_zero,sub_zero]

lemma R_trace {x : Sph} {u v : V3} (F : Dyad x (metric X r (pt x)) u v) (b c : V3) :
    ∑ l, R X r (pt x) (basis l) b c l =
      R X r (pt x) u b c ⬝ᵥ metric X r (pt x) u +
      R X r (pt x) v b c ⬝ᵥ metric X r (pt x) v := by
  have he (d e : V3) : R X r (pt x) d b c ⬝ᵥ e =
      ∑ i, d i * (R X r (pt x) (basis i) b c ⬝ᵥ e) := by
    rw [R_left]
    simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [F.diagonal (fun i => R X r (pt x) (basis i) b c)]
  rw [← he,← he,← he,R_tan h hr,add_zero]

include Y

lemma half_scalar {x : Sph} {u v : V3} (F : Dyad x (metric X r (pt x)) u v) :
    X.curvature r x =
      (R X r (pt x) v u u ⬝ᵥ metric X r (pt x) v +
        R X r (pt x) u v v ⬝ᵥ metric X r (pt x) u) / 2 := by
  change (∑ i, ∑ j, Ambient.inverse (pert X r) i j (pt x) *
    Ambient.ricci (pert X r) i j (pt x)) / 2 = _
  simp only [inv_components Y h hr F, add_mul, Finset.sum_add_distrib,
    ricci_contraction X p, R_trace h hr F,R_same,R_radial h hr,zero_dotProduct,
    zero_add,add_zero,Pi.zero_apply,Finset.sum_const_zero]

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
