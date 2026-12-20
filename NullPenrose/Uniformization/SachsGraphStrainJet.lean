module

public import NullPenrose.Uniformization.SachsGraphPullJet

/-!
# Differentiating the shape operator

The trace-free identity holds along every generator and on each sphere.
Taking the two derivatives separately accounts for the variation of the
metric in the identities between the lower and mixed shape tensors.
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

lemma strain_slice (X : Fields) (r : ℝ) {n : ℕ∞} : ContDiff ℝ n (strain X r) :=
  (strain_smooth X).comp (f := fun y => (r,y)) (contDiff_const.prodMk contDiff_id)

variable {X : Fields} {p : Ex} {a r : ℝ} {x : Sph} {u v : V3}
    (Y : Smooth.Orders X) (h : X.Kinematics p a) (hr : a < r)

include h hr

lemma strain_deriv_normal {b : V3} (hb : b ⬝ᵥ pt x = 0) :
    fderiv ℝ (strain X r) (pt x) b (pt x) = -strain X r (pt x) b := by
  have hd := (strain_slice X r (n := 1)).differentiable one_ne_zero (pt x)
  have he := tangent_congr (F := fun y => strain X r y (id y)) (G := fun _ => (0:V3))
    (fun z => strain_kernel h hr z) (hd.clm_apply differentiableAt_id)
    (differentiableAt_const _) hb
  rw [fderiv_clm_apply hd differentiableAt_id,fderiv_id,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply,fderiv_const_apply,zero_apply] at he
  exact eq_neg_of_add_eq_zero_right he

lemma strainDot_kernel (x : Sph) : strainDot X r (pt x) (pt x) = 0 := by
  have hd := (strain_radial X r (pt x)).clm_apply (hasDerivAt_const r (pt x))
  rw [map_zero,add_zero] at hd
  refine hd.unique ((hasDerivAt_const _ (0:V3)).congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact strain_kernel h ht x

lemma strainDot_trace (F : Dyad x (metric X r (pt x)) u v) :
    strainDot X r (pt x) v ⬝ᵥ metric X r (pt x) v =
      -(strainDot X r (pt x) u ⬝ᵥ metric X r (pt x) u) := by
  have hd := trace3.hasFDerivAt.comp_hasDerivAt r (strain_radial X r (pt x))
  have hz : trace3 (strainDot X r (pt x)) = 0 := by
    refine hd.unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact strain_trace h ht x
  rw [F.trace,strainDot_kernel h hr,zero_dotProduct,add_zero] at hz
  exact eq_neg_of_add_eq_zero_right hz

include Y

lemma strain_deriv_tan {b : V3} (hb : b ⬝ᵥ pt x = 0) (c : V3) :
    fderiv ℝ (strain X r) (pt x) b c ⬝ᵥ pt x = -(strain X r (pt x) c ⬝ᵥ b) := by
  have hd := (strain_slice X r (n := 1)).differentiable one_ne_zero (pt x)
  have hc := hd.clm_apply (differentiableAt_const c)
  have he := tangent_congr (F := fun y => strain X r y c ⬝ᵥ id y) (G := fun _ => (0:ℝ))
    (fun z => strain_tan Y h hr z c) (by unfold dotProduct; fun_prop)
    (differentiableAt_const _) hb
  rw [dot_diff hc differentiableAt_id,applied_diff hd,fderiv_id,ContinuousLinearMap.id_apply,
    fderiv_const_apply,zero_apply] at he
  exact eq_neg_of_add_eq_zero_left he

lemma strain_deriv_trace (F : Dyad x (metric X r (pt x)) u v) {b : V3}
    (hb : b ⬝ᵥ pt x = 0) :
    fderiv ℝ (strain X r) (pt x) b v ⬝ᵥ metric X r (pt x) v =
      -(fderiv ℝ (strain X r) (pt x) b u ⬝ᵥ metric X r (pt x) u) := by
  have hd := (strain_slice X r (n := 1)).differentiable one_ne_zero (pt x)
  have he := tangent_congr (F := trace3 ∘ (strain X r)) (G := fun _ => (0:ℝ))
    (fun z => strain_trace h hr z) (trace3.differentiableAt.comp _ hd)
    (differentiableAt_const _) hb
  rw [fderiv_comp _ trace3.differentiableAt hd,trace3.fderiv,
    ContinuousLinearMap.comp_apply,F.trace,strain_deriv_normal h hr hb,neg_dotProduct,
    strain_tan Y h hr,neg_zero,add_zero,fderiv_const_apply,zero_apply] at he
  exact eq_neg_of_add_eq_zero_right he

lemma velocity_deriv {b c d : V3} (hb : b ⬝ᵥ pt x = 0) (hc : c ⬝ᵥ pt x = 0)
    (hd : d ⬝ᵥ pt x = 0) :
    dQ (velocity X r) b c d (pt x) =
      2 * (dQ (metric X r) b c (strain X r (pt x) d) (pt x) +
        fderiv ℝ (strain X r) (pt x) b d ⬝ᵥ metric X r (pt x) c) := by
  have hm := (metric_slice X r (n := 1)).differentiable one_ne_zero (pt x)
  have hs := (strain_slice X r (n := 1)).differentiable one_ne_zero (pt x)
  have hv := (velocity_slice X r (n := 1)).differentiable one_ne_zero (pt x)
  have hc' := differentiableAt_const (𝕜 := ℝ) (x := pt x) c
  have hd' := differentiableAt_const (𝕜 := ℝ) (x := pt x) d
  have hi : DifferentiableAt ℝ (fun y => velocity X r y c ⬝ᵥ d) (pt x) := by
    unfold dotProduct
    fun_prop
  have he := tangent_congr (F := fun y => metric X r y c ⬝ᵥ strain X r y d)
    (G := fun y => (velocity X r y c ⬝ᵥ d) / 2) (fun z => strain_pair Y h hr z c d)
    (by unfold dotProduct;fun_prop) (by simp_rw [div_eq_mul_inv];exact hi.fun_mul (differentiableAt_const _)) hb
  simp only [div_eq_mul_inv] at he
  rw [dot_diff (hm.clm_apply hc') (hs.clm_apply hd'),applied_diff hm,applied_diff hs,
    fderiv_fun_mul hi (differentiableAt_const _),dotProduct_comm (metric X r (pt x) c)] at he
  simp only [add_apply,smul_apply,smul_eq_mul,fderiv_const_apply,zero_apply,
    dot_const_diff (hv.clm_apply hc'),applied_diff hv] at he
  rw [dQ_tan _ hb hc hd,dQ_tan _ hb hc (strain_tan Y h hr x d)]
  linarith only [he]

lemma acceleration_pair (x : Sph) (c d : V3) :
    acceleration X r (pt x) c ⬝ᵥ d =
      2 * (velocity X r (pt x) c ⬝ᵥ strain X r (pt x) d +
        strainDot X r (pt x) d ⬝ᵥ metric X r (pt x) c) := by
  have ha := hasDerivAt_dot ((metric_radial X r (pt x)).clm_apply (hasDerivAt_const r c))
    ((strain_radial X r (pt x)).clm_apply (hasDerivAt_const r d))
  have hb := (hasDerivAt_dot ((velocity_radial X r (pt x)).clm_apply (hasDerivAt_const r c))
    (hasDerivAt_const r d)).div_const 2
  have hi := ha.unique (hb.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact strain_pair Y h ht x c d))
  simp only [map_zero,add_zero,dotProduct_zero,dotProduct_comm (metric X r (pt x) c)] at hi
  linarith only [hi]

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
