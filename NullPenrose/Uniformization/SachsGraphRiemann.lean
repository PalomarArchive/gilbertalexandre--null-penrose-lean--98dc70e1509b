module

public import NullPenrose.Uniformization.SachsGraphCompatibility

/-!
# The angular Riemann tensor

Take the curvature of the round sphere plus the exterior covariant
derivative of the difference tensor and its quadratic commutator.
The projected ambient formula includes the correction from every
index. Its trace is the luminosity Ricci tensor.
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

def covΓ (X : Fields) (r : ℝ) (y a b c : V3) :=
  fderiv ℝ (Γ X r) y (project y a) b c +
    (Γ X r y b c ⬝ᵥ a) • y + (y ⬝ᵥ b) • Γ X r y a c + (y ⬝ᵥ c) • Γ X r y b a

def R (X : Fields) (r : ℝ) (y a b c : V3) :=
  (project y b ⬝ᵥ c) • project y a - (project y a ⬝ᵥ c) • project y b +
    covΓ X r y a c b - covΓ X r y b c a + Γ X r y a (Γ X r y c b) -
      Γ X r y b (Γ X r y c a)

lemma expand_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : V3 → E)
    (add : ∀ u v, F (u+v) = F u + F v)
    (mul : ∀ (t : ℝ) u, F (t • u) = t • F u) (a : V3) :
    F a = ∑ i, a i • F (basis i) := by
  let L : V3 →ₗ[ℝ] E := { toFun := F, map_add' := add, map_smul' := mul }
  exact sum_axes L.toContinuousLinearMap a

lemma R_left (X : Fields) (r : ℝ) (y a b c : V3) :
    R X r y a b c = ∑ i, a i • R X r y (basis i) b c := by
  apply expand_linear (fun v => R X r y v b c)
  · intro u v
    simp only [R,covΓ,map_add,add_apply,dotProduct_add,add_dotProduct,add_smul,smul_add]
    module
  intro t v
  simp only [R,covΓ,map_smul,smul_apply,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  module

lemma R_mid (X : Fields) (r : ℝ) (y a b c : V3) :
    R X r y a b c = ∑ i, b i • R X r y a (basis i) c := by
  apply expand_linear (fun v => R X r y a v c)
  · intro u v
    simp only [R,covΓ,map_add,add_apply,dotProduct_add,add_dotProduct,add_smul,smul_add]
    module
  intro t v
  simp only [R,covΓ,map_smul,smul_apply,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  module

lemma R_right (X : Fields) (r : ℝ) (y a b c : V3) :
    R X r y a b c = ∑ i, c i • R X r y a b (basis i) := by
  apply expand_linear (fun v => R X r y a b v)
  · intro u v
    simp only [R,covΓ,map_add,add_apply,dotProduct_add,add_dotProduct,add_smul,smul_add]
    module
  intro t v
  simp only [R,covΓ,map_smul,smul_apply,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  module

lemma covΓ_component (X : Fields) (p : Ex) (r : ℝ) (y : V3) (a b c l : Idx) :
    covΓ X r y (basis a) (basis b) (basis c) l =
      deriv3 (gamma (pert X r)) a l b c y := by
  simp only [covΓ,Γ_diff X r p,Pi.add_apply,Pi.smul_apply,smul_eq_mul,coordinate_dot,
    Γ_component,deriv3]
  ring

lemma ΓΓ (X : Fields) (r : ℝ) (y : V3) (a b c l : Idx) :
    Γ X r y (basis a) (Γ X r y (basis b) (basis c)) l =
      ∑ m, gamma (pert X r) l a m y * gamma (pert X r) m b c y := by
  rw [sum_axes (Γ X r y (basis a))]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Γ_component,mul_comm]

lemma sphere_component (y : V3) (i j : Idx) :
    project y (basis i) j = sphere i j y := by
  rw [project_apply,coordinate_dot]
  simp [sphere,basis,Pi.single_apply,eq_comm]

lemma sphere_self (x : Sph) : ∑ i, sphere i i (pt x) = 2 := by
  have he : ∑ i, pt x i * pt x i = 1 := pt_dot_self x
  simp [sphere,Finset.sum_sub_distrib,he,Idx]
  norm_num

lemma sphere_square (x : Sph) (i j : Idx) :
    ∑ l, sphere l i (pt x) * sphere j l (pt x) = sphere i j (pt x) := by
  have hs (l : Idx) : sphere l i (pt x) = sphere i l (pt x) := by
    simp [sphere,eq_comm,mul_comm]
  simp only [hs,← sphere_component]
  change project (pt x) (basis i) ⬝ᵥ project (pt x) (basis j) = _
  rw [project_symm,project_eq (project_tan x _),coordinate_dot,sphere_component,
    sphere_component,hs]

lemma R_ricci (X : Fields) (p : Ex) (r : ℝ) (x : Sph) (i j : Idx) :
    ∑ l, R X r (pt x) (basis l) (basis j) (basis i) l =
      Ambient.ricci (pert X r) i j (pt x) := by
  have hs : sphere j i (pt x) = sphere i j (pt x) := by
    simp [sphere,eq_comm,mul_comm]
  have hg (l : Idx) : Γ X r (pt x) (basis l) (Γ X r (pt x) (basis i) (basis j)) l -
      Γ X r (pt x) (basis j) (Γ X r (pt x) (basis i) (basis l)) l =
      ricciSquare (gamma (pert X r)) l i j (pt x) := by
    rw [ΓΓ,ΓΓ,ricciSquare,Finset.sum_sub_distrib]
  simp only [R,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coordinate_dot,
    sphere_component,covΓ_component X p,add_sub_assoc _ (Γ X r (pt x) _ _ _) _,hg]
  simp only [Ambient.ricci,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,sphere_self,sphere_square,hs]
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
