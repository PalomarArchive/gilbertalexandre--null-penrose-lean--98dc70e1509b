module

public import NullPenrose.Uniformization.SachsGraphQuadratic

/-!
# Principal part of the angular graph correction

The part containing second derivatives of the graph combines with
the divergence of the shear applied to the raised radius gradient.
The remaining first-order terms cancel those from the quadratic part.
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

def flow (X : Fields) (f : V3 → ℝ) (y : V3) :=
  strain X (f y) y (grad X f y)

lemma flow_smooth {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) (X : Fields) :
    ContDiff ℝ 1 (flow X f) :=
  (pull_smooth (F := strain X) (strain_smooth X) (hf.of_le (by norm_num))).clm_apply
    (grad_smooth hf X)

lemma dQ_arg2 (q : V3 → End3) (x a c u v : V3) (s t : ℝ) :
    dQ q a (s • u + t • v) c x = s * dQ q a u c x + t * dQ q a v c x := by
  simp only [dQ,map_add,map_smul,add_dotProduct,smul_dotProduct,dotProduct_add,
    dotProduct_smul,smul_eq_mul]
  ring

lemma dQ_arg2_sub (q : V3 → End3) (x a c u v : V3) (s t : ℝ) :
    dQ q a (s • u - t • v) c x = s * dQ q a u c x - t * dQ q a v c x := by
  rw [sub_eq_add_neg,← neg_smul,dQ_arg2,neg_mul,sub_eq_add_neg]

lemma dQ_arg3_sub (q : V3 → End3) (x a b u v : V3) (s t : ℝ) :
    dQ q a b (s • u - t • v) x = s * dQ q a b u x - t * dQ q a b v x := by
  rw [sub_eq_add_neg,← neg_smul,dQ_arg3,neg_mul,sub_eq_add_neg]

variable {X : Fields} {p : Ex} {a : ℝ} {x : Sph} {u v : V3} {f : V3 → ℝ}
    (Y : Smooth.Orders X) (h : X.Kinematics p a)
    (hf : ContDiff ℝ 2 f) (hr : ∀ z : Sph, a < f (pt z))

include Y h hf hr

lemma flow_diff {b : V3} (hb : b ⬝ᵥ pt x = 0) :
    fderiv ℝ (flow X f) (pt x) b ⬝ᵥ metric X (f (pt x)) (pt x) b =
      flux X (f (pt x)) (pt x) b (grad X f (pt x)) +
      Hess f (pt x) b (strain X (f (pt x)) (pt x) b) +
      (tgrad f (pt x) ⬝ᵥ b) *
        (strainDot X (f (pt x)) (pt x) (grad X f (pt x)) ⬝ᵥ metric X (f (pt x)) (pt x) b -
          velocity X (f (pt x)) (pt x) (strain X (f (pt x)) (pt x) b) ⬝ᵥ grad X f (pt x)) := by
  have H := raised Y h hf hr
  have hS := (pull_smooth (F := strain X) (strain_smooth X)
    (hf.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num))).differentiable one_ne_zero (pt x)
  have hG := H.diff.differentiable one_ne_zero (pt x)
  have hi := H.derivative hb (strain_tan Y h (hr x) x b)
  rw [pull_dQ hf,pull] at hi
  rw [show flow X f = (fun y => pull (strain X) f y (grad X f y)) from rfl,
    fderiv_clm_apply hS hG,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,
    pull_deriv ((strain_smooth X (n := 1)).differentiable one_ne_zero _)
      (hf.differentiable (by norm_num) _) (strain_radial X _ _),tangent_at f hb]
  simp only [pull,add_apply,smul_apply,add_dotProduct,smul_dotProduct,smul_eq_mul,
    strain_adjoint Y h (hr x),hi,flux]
  ring

lemma pull_principal (F : Dyad x (metric X (f (pt x)) (pt x)) u v) :
    principal (pull (metric X) f) (pt x) u v =
      principal (metric X (f (pt x))) (pt x) u v +
      Rest.divergence (flow X f) (pt x) +
      (flux X (f (pt x)) (pt x) u (grad X f (pt x)) +
        flux X (f (pt x)) (pt x) v (grad X f (pt x))) := by
  have H := raised Y h hf hr
  obtain ⟨hs,ht⟩ := strain_columns Y h (hr x) F
  have hv := velocity_angular h (hr x)
  rw [F.div,flow_diff Y h hf hr F.hu,flow_diff Y h hf hr F.hv,H.expand F]
  simp only [principal,pull_ddQ X hf F.hu F.hv F.hu,pull_ddQ X hf F.hv F.hu F.hv,
    pull_ddQ X hf F.hu F.hv F.hv,pull_ddQ X hf F.hv F.hu F.hu,
    hv.D_symm x v u v,hv.D_symm x u v u,acceleration_pair Y h (hr x)]
  simp only [velocity_deriv Y h (hr x) F.hv F.hv F.hu,velocity_deriv Y h (hr x) F.hu F.hu F.hv,
    velocity_deriv Y h (hr x) F.hu F.hv F.hv,velocity_deriv Y h (hr x) F.hv F.hu F.hu]
  simp only [flux,Hess,hs,ht,map_add,map_sub,map_smul,dotProduct_add,dotProduct_sub,
    dotProduct_smul,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,dQ_arg2,
    dQ_arg2_sub,dQ_arg3,dQ_arg3_sub,velocity_symm h (hr x) x v u,velocity_trace Y h (hr x) F,
    (metric_angular h (hr x)).D_symm x u v u,(metric_angular h (hr x)).D_symm x v v u,
    metric_trace h (hr x) F,strainDot_trace h (hr x) F,
    strain_deriv_trace Y h (hr x) F F.hu,strain_deriv_trace Y h (hr x) F F.hv]
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
