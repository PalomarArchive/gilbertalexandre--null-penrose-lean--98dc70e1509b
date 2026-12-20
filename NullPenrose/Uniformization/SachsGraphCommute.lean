module

public import NullPenrose.Uniformization.SachsGraphTilt
public import NullPenrose.Uniformization.BondiMixedTransport

/-!
# Interchange of angular divergence and affine differentiation

The full affine chart gives the two derivatives required of the
raised gradient in the interior. Only sphere values of the variation
are needed because the trace projects its input onto the tangent plane.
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

lemma divergence_deriv {F : ℝ → V3 → V3} {G : V3 → V3} {s : ℝ} {x : Sph}
    (h : ∀ y, ContDiffAt ℝ 2 (fun z : Base3 => F z.1 z.2) (s,y))
    (hd : DifferentiableAt ℝ G (pt x))
    (he : ∀ z : Sph, HasDerivAt (fun t => F t (pt z)) (G (pt z)) s) :
    HasDerivAt (fun t => Rest.divergence (F t) (pt x)) (Rest.divergence G (pt x)) s := by
  let P := fun z : Base3 => F z.1 z.2
  let M := fun y => ShearedFit.radial P (s,y)
  have hm : DifferentiableAt ℝ M (pt x) := by
    have hf := (h (pt x)).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hr : DifferentiableAt ℝ (ShearedFit.radial P) (s,pt x) :=
      (hf.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
    exact hr.comp (pt x) (f := fun y => (s,y))
      ((differentiableAt_const s).prodMk differentiableAt_id)
  have hi : ∀ z : Sph, M (pt z) = G (pt z) := fun z =>
    (radial_deriv ((h (pt z)).differentiableAt (by norm_num))).unique (he z)
  rw [← divergence_congr hi hm hd]
  obtain ⟨u,v,T⟩ := frame_at (pt_dot_self x)
  have ht (U : V3 → V3) : Rest.divergence U (pt x) =
      fderiv ℝ U (pt x) u ⬝ᵥ u + fderiv ℝ U (pt x) v ⬝ᵥ v := by
    rw [Rest.divergence,tangentialTrace,trace3_frame T (by rw [ContinuousLinearMap.comp_apply,
      project_self,map_zero]),ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      project_eq (dot_flip T.hux),project_eq (dot_flip T.hvx)]
  simp only [ht]
  have hu := hasDerivAt_dot (mixed_gradient (h (pt x)) u) (hasDerivAt_const s u)
  have hv := hasDerivAt_dot (mixed_gradient (h (pt x)) v) (hasDerivAt_const s v)
  simpa only [M,P,dotProduct_zero,add_zero] using! hu.fun_add hv

lemma grad_joint {R : Base3 → ℝ} (h : ContDiff ℝ 3 R) (X : Fields) :
    ContDiff ℝ 2 (fun z : Base3 => grad X (fun y => R (z.1,y)) z.2) := by
  have hi : ContDiff ℝ 2 (fun z : Base3 => inv X (R z) z.2) :=
    (inv_smooth X).comp (f := fun z : Base3 => (R z,z.2))
      ((h.of_le (by norm_num)).prodMk contDiff_snd)
  refine hi.clm_apply (g := fun z : Base3 => tgrad (fun y => R (z.1,y)) z.2) ?_
  refine contDiff_pi.mpr fun i => ?_
  have he (z : Base3) : tgrad (fun y => R (z.1,y)) z.2 i =
      fderiv ℝ R z (0,project z.2 (basis i)) := by
    rw [← coordinate_dot (tgrad (fun y => R (z.1,y)) z.2) i,← tangent_pair,fderiv_slice (h.differentiable (by norm_num) _)]
  simp only [he]
  exact (h.fderiv_right (by norm_num)).clm_apply
    (contDiff_const.prodMk ((projection.comp contDiff_snd).clm_apply contDiff_const))

lemma tilted_grad_joint {D : Gauge} (O : Observer) (X : Fields) {s : ℝ}
    (hc : ContDiff ℝ 4 D.chart) (hs : 0 < s) (y : V3) :
    ContDiffAt ℝ 2 (fun z : Base3 => grad X (D.tilted O z.1) z.2) (s,y) := by
  refine (grad_joint ((D.raw_smooth O hc).of_le (by norm_num)) X).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto (s,y)).eventually (lt_mem_nhds hs)] with z hz
  have he : (fun v => D.rawRadius O (z.1,v)) = D.tilted O z.1 :=
    funext fun v => D.raw_eq O (z := (z.1,v)) (le_of_lt hz)
  rw [he]

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
