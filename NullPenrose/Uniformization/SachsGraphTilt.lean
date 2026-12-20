module

public import NullPenrose.Uniformization.SachsGraphConstraints

/-!
# Pullback of the normal connection

The divergence of a vector evaluated on a graph differs from the
fixed-radius divergence by a radial derivative paired with the slope.
Differentiating the metric duality identity supplies that derivative
for the normal connection.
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

lemma pull_div {F : ℝ → V3 → V3} {f : V3 → ℝ} {y : V3}
    (h : DifferentiableAt ℝ (fun z : Base3 => F z.1 z.2) (f y,y))
    (hf : DifferentiableAt ℝ f y) {v : V3} (hv : HasDerivAt (fun t => F t y) v (f y)) :
    Rest.divergence (pull F f) y =
      Rest.divergence (F (f y)) y + tgrad f y ⬝ᵥ v := by
  simp only [Rest.divergence,tangentialTrace,trace3_apply,ContinuousLinearMap.comp_apply,
    pull_deriv h hf hv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,tangent_pair,
    dotProduct_single_one,Finset.sum_add_distrib]
  rfl

def WDot (X : Fields) (r : ℝ) (y : V3) :=
  ShearedFit.radial (fun z : Base3 => W X z.1 z.2) (r,y)

lemma W_radial (X : Fields) (r : ℝ) (y : V3) :
    HasDerivAt (fun t => W X t y) (WDot X r y) r :=
  radial_deriv ((W_smooth X (n := 1)).differentiable one_ne_zero _)

variable {X : Fields} {p : Ex} {a r : ℝ} {x : Sph} {f : V3 → ℝ}
    (Y : Smooth.Orders X) (h : X.Kinematics p a)

include Y h

lemma WDot_lower (hr : a < r) (x : Sph) :
    metric X r (pt x) (WDot X r (pt x)) + velocity X r (pt x) (W X r (pt x)) =
      wDot X r (pt x) := by
  have hd := (metric_radial X r (pt x)).clm_apply (W_radial X r (pt x))
  rw [add_comm]
  refine hd.unique ((w_radial X r (pt x)).congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact W_lower Y h ht x

lemma WDot_pair (hr : a < r) (x : Sph) (b : V3) :
    metric X r (pt x) b ⬝ᵥ WDot X r (pt x) =
      wDot X r (pt x) ⬝ᵥ b - 2 * (w X r (pt x) ⬝ᵥ strain X r (pt x) b) := by
  rw [metric_symm h hr,← WDot_lower Y h hr x,add_dotProduct,
    ← W_lower Y h hr x,strain_pair Y h hr]
  ring

lemma W_pull_div (hf : ContDiff ℝ 2 f) (hr : ∀ z : Sph, a < f (pt z)) (x : Sph) :
    Rest.divergence (pull (W X) f) (pt x) =
      X.div (f (pt x)) x + wDot X (f (pt x)) (pt x) ⬝ᵥ grad X f (pt x) -
        2 * (w X (f (pt x)) (pt x) ⬝ᵥ flow X f (pt x)) := by
  have H := raised Y h hf hr
  rw [pull_div ((W_smooth X (n := 1)).differentiable one_ne_zero _)
    (hf.differentiable (by norm_num) _) (W_radial X _ _),W_div Y h (hr x),← H.lower x,
    pull,WDot_pair Y h (hr x),flow]
  ring

def κDot (X : Fields) (r : ℝ) (y : V3) :=
  ShearedFit.radial (fun z : Base3 => X.kappa z.1 z.2) (r,y)

def drift (X : Fields) (r : ℝ) (y : V3) := X.kappa r y - r⁻¹

omit Y h in
lemma κ_radial (X : Fields) (r : ℝ) (y : V3) :
    HasDerivAt (fun t => X.kappa t y) (κDot X r y) r :=
  radial_deriv ((SkyFamily.smooth_kappa X).differentiable one_ne_zero _)

omit Y h in
lemma drift_radial (X : Fields) (y : V3) (hr : 0 < r) :
    HasDerivAt (fun t => drift X t y) (κDot X r y + (r^2)⁻¹) r := by
  simpa only [drift,sub_neg_eq_add] using!
    (κ_radial X r y).fun_sub (hasDerivAt_inv hr.ne')

lemma drift_div (hf : ContDiff ℝ 2 f) (hr : ∀ z : Sph, a < f (pt z)) (x : Sph) :
    Rest.divergence (fun y => pull X.kappa f y • grad X f y) (pt x) =
      X.kappa (f (pt x)) (pt x) * Rest.divergence (grad X f) (pt x) +
      tgrad (X.kappa (f (pt x))) (pt x) ⬝ᵥ grad X f (pt x) +
      κDot X (f (pt x)) (pt x) * (tgrad f (pt x) ⬝ᵥ grad X f (pt x)) := by
  have H := raised Y h hf hr
  have hd := SkyFamily.smooth_kappa X
  have hk := pull_smooth (F := X.kappa) hd (hf.of_le (by norm_num))
  rw [div_smul (hk.differentiable one_ne_zero _) (H.diff.differentiable one_ne_zero _)
      (H.tangent x),pull_deriv (hd.differentiable one_ne_zero _)
      (hf.differentiable (by norm_num) _) (κ_radial X _ _),tangent_at _ (H.tangent x),
      tangent_at f (H.tangent x),smul_eq_mul,pull]
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
