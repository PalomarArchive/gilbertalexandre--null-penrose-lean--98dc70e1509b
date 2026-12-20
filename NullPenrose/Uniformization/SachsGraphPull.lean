module

public import NullPenrose.Uniformization.SachsGraphConformal
public import NullPenrose.Uniformization.SachsGraphSectional

/-!
# Luminosity data on a tilted cut

The derivative of the pullback splits into an angular derivative
at constant radius and a derivative along a generator. The reciprocal
of the normalized metric raises the angular gradient on the cut.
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

def pull {E : Type*} (F : ℝ → V3 → E) (f : V3 → ℝ) (y : V3) := F (f y) y

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → V3 → E} {f : V3 → ℝ} {y : V3}

lemma pull_smooth {n : WithTop ℕ∞} (h : ContDiff ℝ n (fun z : Base3 => F z.1 z.2))
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (pull F f) :=
  h.comp (f := fun y => (f y,y)) (hf.prodMk contDiff_id)

lemma pull_deriv (h : DifferentiableAt ℝ (fun z : Base3 => F z.1 z.2) (f y,y))
    (hf : DifferentiableAt ℝ f y) {v : E} (hv : HasDerivAt (fun t => F t y) v (f y))
    (a : V3) : fderiv ℝ (pull F f) y a =
      fderiv ℝ (F (f y)) y a + (fderiv ℝ f y a) • v := by
  have hd := h.hasFDerivAt.comp (f := fun w => (f w,id w)) y (hf.hasFDerivAt.prodMk (hasFDerivAt_id _))
  have he : (fderiv ℝ f y a,a) = (0,a) + fderiv ℝ f y a • ((1,0) : Base3) := by
    simp
  rw [show pull F f = (fun z : Base3 => F z.1 z.2) ∘ (fun w => (f w,id w)) from rfl,
    hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,he,map_add,map_smul,← fderiv_slice h a,
    ← (radial_deriv h).unique hv]
  rfl

end

def grad (X : Fields) (f : V3 → ℝ) (y : V3) :=
  inv X (f y) y (tgrad f y)

variable {X : Fields} {p : Ex} {a : ℝ} {f : V3 → ℝ}
    (Y : Smooth.Orders X) (h : X.Kinematics p a)
    (hf : ContDiff ℝ 2 f) (hr : ∀ x : Sph, a < f (pt x))

include hf in
lemma grad_smooth (X : Fields) : ContDiff ℝ 1 (grad X f) :=
  (pull_smooth (F := inv X) (inv_smooth X) (hf.of_le (by norm_num))).clm_apply
    (contDiff_tgrad hf)

include h hf hr in
lemma pull_angular : Angular (pull (metric X) f) :=
  ⟨pull_smooth (metric_smooth X) hf,fun x => metric_kernel h (hr x) x,
    fun x => metric_symm h (hr x) x⟩

include Y h hf hr in
lemma raised : Raised (pull (metric X) f) f (grad X f) :=
  ⟨pull_angular h hf hr,hf,grad_smooth hf X,
    fun x => (h.geometry Y x (hr x)).dual_tangent (tgrad_tan f _ (pt_dot_self x)),
    fun x => (h.geometry Y x (hr x)).inverse (tgrad_tan f _ (pt_dot_self x))⟩

include hf in
lemma pull_dQ (X : Fields) (b c e y : V3) :
    dQ (pull (metric X) f) b c e y =
      dQ (metric X (f y)) b c e y + (tgrad f y ⬝ᵥ b) * (velocity X (f y) y c ⬝ᵥ e) := by
  rw [dQ,pull_deriv ((metric_smooth X (n := 2)).differentiable (by norm_num) _)
    (hf.differentiable (by norm_num) _) (metric_radial X _ _),add_apply,smul_apply,
    add_dotProduct,smul_dotProduct,smul_eq_mul,tangent_pair,dQ,pull]
  ring

include Y h hf hr in
lemma pull_trace {x : Sph} {u v : V3} (F : Dyad x (metric X (f (pt x)) (pt x)) u v) (b : V3) :
    dQ (pull (metric X) f) b v v (pt x) = -dQ (pull (metric X) f) b u u (pt x) := by
  rw [pull_dQ hf,pull_dQ hf,metric_trace h (hr x) F,velocity_trace Y h (hr x) F]
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
