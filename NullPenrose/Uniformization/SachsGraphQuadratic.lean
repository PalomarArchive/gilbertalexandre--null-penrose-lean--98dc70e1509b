module

public import NullPenrose.Uniformization.SachsGraphShape

/-!
# Quadratic part of the angular graph correction

The difference of the products of lowered Christoffel symbols is
the contraction of the angular connection with the shear and the
raised radius gradient. Metric compatibility identifies it with
the connection contribution to the shear divergence.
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

def flux (X : Fields) (r : ℝ) (y b c : V3) :=
  fderiv ℝ (strain X r) y b c ⬝ᵥ metric X r y b -
    dQ (metric X r) b (strain X r y b) c y

variable {X : Fields} {p : Ex} {a r : ℝ} {x : Sph} {u v : V3}
    (Y : Smooth.Orders X) (h : X.Kinematics p a) (hr : a < r)

include Y h hr

lemma strain_adjoint (x : Sph) (b c : V3) :
    strain X r (pt x) c ⬝ᵥ metric X r (pt x) b =
      c ⬝ᵥ metric X r (pt x) (strain X r (pt x) b) := by
  rw [dotProduct_comm,strain_symm Y h hr,metric_symm h hr,dotProduct_comm]

lemma covS_pair {b c : V3} (hb : b ⬝ᵥ pt x = 0) (hc : c ⬝ᵥ pt x = 0) :
    covS X r (pt x) b c ⬝ᵥ metric X r (pt x) b =
      flux X r (pt x) b c + metric X r (pt x) c ⬝ᵥ Γ X r (pt x) b (strain X r (pt x) b) +
      Γ X r (pt x) b (strain X r (pt x) c) ⬝ᵥ metric X r (pt x) b := by
  have ht : pt x ⬝ᵥ metric X r (pt x) b = 0 := by
    rw [dotProduct_comm,metric_symm h hr,metric_kernel h hr,zero_dotProduct]
  rw [covS,project_eq (dot_flip hb),dot_flip hc,zero_smul,add_zero,sub_dotProduct,
    add_dotProduct,add_dotProduct,smul_dotProduct,ht,smul_zero,add_zero,flux,
    compatible h hr,strain_adjoint Y h hr,dotProduct_comm (Γ X r (pt x) b c)]
  ring

lemma divShear_pair (F : Dyad x (metric X r (pt x)) u v) {c : V3}
    (hc : c ⬝ᵥ pt x = 0) :
    (fun j => X.divShear r j (pt x)) ⬝ᵥ c =
      flux X r (pt x) u c + flux X r (pt x) v c +
      metric X r (pt x) c ⬝ᵥ Γ X r (pt x) u (strain X r (pt x) u) +
      metric X r (pt x) c ⬝ᵥ Γ X r (pt x) v (strain X r (pt x) v) := by
  have he := Γ_trace h hr x (strain X r (pt x) c)
  rw [F.trace,Γ_normal h hr,zero_dotProduct,add_zero,Γ_symm h hr x _ u,
    Γ_symm h hr x _ v] at he
  rw [shear_trace Y h hr F,covS_pair Y h hr F.hu hc,covS_pair Y h hr F.hv hc]
  linarith only [he]

omit hr in
lemma pull_pairTerm {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) (hr : ∀ z : Sph, a < f (pt z))
    (F : Dyad x (metric X (f (pt x)) (pt x)) u v) :
    pairTerm (pull (metric X) f) (pt x) u v =
      pairTerm (metric X (f (pt x))) (pt x) u v +
      (fun j => X.divShear (f (pt x)) j (pt x)) ⬝ᵥ grad X f (pt x) -
      (flux X (f (pt x)) (pt x) u (grad X f (pt x)) +
        flux X (f (pt x)) (pt x) v (grad X f (pt x))) := by
  have H := raised Y h hf hr
  obtain ⟨hs,ht⟩ := strain_columns Y h (hr x) F
  rw [divShear_pair Y h (hr x) F (H.tangent x),add_sub_assoc,add_sub_right_comm,
    add_sub_right_comm,sub_self,zero_add]
  rw [H.expand F,hs,ht]
  simp only [map_add,map_sub,map_smul,add_dotProduct,dotProduct_add,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,Γ_lower h (hr x)]
  simp only [pairTerm,lowerTerm,koszul,pull_dQ hf,velocity_symm h (hr x) x v u,
    velocity_trace Y h (hr x) F,(metric_angular h (hr x)).D_symm x u v u,
    (metric_angular h (hr x)).D_symm x v v u,metric_trace h (hr x) F]
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
