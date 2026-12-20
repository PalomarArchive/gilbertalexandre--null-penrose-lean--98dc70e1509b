module

public import NullPenrose.Uniformization.SachsGraphPull

/-!
# First and second jets on the graph

Commutation of ambient partial derivatives gives a formula for the
second angular derivative of the pulled back metric. The terms
contain a radial acceleration, two angular derivatives of velocity
and the Hessian of the radius.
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

variable (X : Fields)

def acceleration (r : ℝ) (y : V3) :=
  ShearedFit.radial (fun z : Base3 => velocity X z.1 z.2) (r,y)

def strainDot (r : ℝ) (y : V3) :=
  ShearedFit.radial (fun z : Base3 => strain X z.1 z.2) (r,y)

lemma velocity_radial (r : ℝ) (y : V3) :
    HasDerivAt (fun t => velocity X t y) (acceleration X r y) r :=
  radial_deriv ((velocity_smooth X (n := 1)).differentiable one_ne_zero _)

lemma strain_radial (r : ℝ) (y : V3) :
    HasDerivAt (fun t => strain X t y) (strainDot X r y) r :=
  radial_deriv ((strain_smooth X (n := 1)).differentiable one_ne_zero _)

lemma dQ_joint (b c e : V3) :
    ContDiff ℝ 1 (fun z : Base3 => dQ (metric X z.1) b c e z.2) := by
  let G : Base3 → End3 := fun z => metric X z.1 z.2
  have hg : ContDiff ℝ 1 G := metric_smooth X
  have hd := (metric_smooth X (n := 2)).fderiv_right (m := 1) (by norm_num)
  have he (z : Base3) :
      fderiv ℝ (metric X z.1) z.2 (project z.2 b) =
      fderiv ℝ G z (0,project z.2 b) :=
    fderiv_slice (hg.differentiable one_ne_zero (z.1,z.2)) _
  simp only [dQ,he]
  have hp : ContDiff ℝ 1 (fun z : Base3 => ((0,project z.2 b) : Base3)) :=
    contDiff_const.prodMk ((projection.comp contDiff_snd).clm_apply contDiff_const)
  exact ((contDiff_dot ((hd.clm_apply hp).clm_apply contDiff_const) contDiff_const).add
    ((contDiff_dot contDiff_snd contDiff_const).mul (contDiff_dot
      (hg.clm_apply contDiff_const) contDiff_const))).add
        ((contDiff_dot contDiff_snd contDiff_const).mul
          (contDiff_dot (hg.clm_apply contDiff_const) contDiff_const))

lemma dQ_radial (r : ℝ) (y b c e : V3) :
    HasDerivAt (fun t => dQ (metric X t) b c e y) (dQ (velocity X r) b c e y) r := by
  let G : Base3 → End3 := fun z => metric X z.1 z.2
  have hd : ContDiff ℝ 2 G := metric_smooth X
  have h := mixed_gradient (hd.contDiffAt (x := (r,y))) (project y b)
  have he : (fun z => ShearedFit.radial G (r,z)) = velocity X r :=
    funext fun z => (radial_deriv (hd.differentiable (by norm_num) (r,z))).unique
      (metric_radial X r z)
  rw [he] at h
  have h₁ := hasDerivAt_dot (h.clm_apply (hasDerivAt_const r c)) (hasDerivAt_const r e)
  have h₂ (a d : V3) := hasDerivAt_dot
    ((metric_radial X r y).clm_apply (hasDerivAt_const r a)) (hasDerivAt_const r d)
  simpa only [dQ,G,map_zero,add_zero,dotProduct_zero] using!
    ((h₁.add ((h₂ b e).const_mul (y ⬝ᵥ c))).add ((h₂ c b).const_mul (y ⬝ᵥ e)))

lemma pull_ddQ {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) {x : Sph} {a b c e : V3}
    (ha : a ⬝ᵥ pt x = 0) (hc : c ⬝ᵥ pt x = 0) (he : e ⬝ᵥ pt x = 0) :
    ddQ (pull (metric X) f) (pt x) a b c e =
      ddQ (metric X (f (pt x))) (pt x) a b c e +
      (tgrad f (pt x) ⬝ᵥ a) * dQ (velocity X (f (pt x))) b c e (pt x) +
      (tgrad f (pt x) ⬝ᵥ b) * dQ (velocity X (f (pt x))) a c e (pt x) +
      Hess f (pt x) a b * (velocity X (f (pt x)) (pt x) c ⬝ᵥ e) +
      (tgrad f (pt x) ⬝ᵥ a) * (tgrad f (pt x) ⬝ᵥ b) *
        (acceleration X (f (pt x)) (pt x) c ⬝ᵥ e) := by
  let P : ℝ → V3 → ℝ := fun r y => dQ (metric X r) b c e y
  have hd := hf.differentiable (by norm_num) (pt x)
  have hf₁ := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hp := (pull_smooth (F := P) (dQ_joint X b c e) hf₁).differentiable one_ne_zero (pt x)
  have hv := (pull_smooth (F := velocity X) (velocity_smooth X) hf₁).differentiable
    one_ne_zero (pt x)
  have hg := (contDiff_tgrad hf).differentiable one_ne_zero (pt x)
  have h₁ : DifferentiableAt ℝ (fun y => tgrad f y ⬝ᵥ b) (pt x) := by
    unfold dotProduct
    fun_prop
  have h₂ : DifferentiableAt ℝ (fun y => pull (velocity X) f y c ⬝ᵥ e) (pt x) := by
    unfold dotProduct
    fun_prop
  have hi : dQ (pull (metric X) f) b c e =
      (fun z => pull P f z + (tgrad f z ⬝ᵥ b) * (pull (velocity X) f z c ⬝ᵥ e)) :=
    funext (pull_dQ hf X b c e)
  rw [ddQ,hi,fderiv_fun_add hp (h₁.fun_mul h₂),fderiv_fun_mul h₁ h₂]
  simp only [add_apply,smul_apply,smul_eq_mul,dot_const_diff hg,
    dot_const_diff (hv.clm_apply (differentiableAt_const c)),applied_diff hv]
  rw [pull_deriv (F := P) ((dQ_joint X b c e).differentiable one_ne_zero _) hd
      (dQ_radial X _ _ _ _ _),
    pull_deriv ((velocity_smooth X (n := 1)).differentiable one_ne_zero _) hd
      (velocity_radial X _ _),tangent_at f ha,dQ_tan _ ha hc he]
  simp only [P,pull,Hess,ddQ,add_apply,smul_apply,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
