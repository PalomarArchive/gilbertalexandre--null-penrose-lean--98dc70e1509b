module

public import NullPenrose.Uniformization.BondiSpin

/-!
# The intercept of the normalized coframe

The spin angle is of order two, so it contributes neither to the
intercept nor to the first-order cancellation in the radial
derivative. The trace-free metric coefficient gives the symmetric
part of the intercept.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit
open scoped ContDiff

open Asymptotics

variable {A : Base3 → End3} {H : End3} {x : V3}

lemma small_limit (ht : trace3 H = 0)
    (h : Tendsto (fun r : ℝ => r • A (r,x)) atTop (𝓝 H)) :
    Tendsto (fun r : ℝ => r • small A (r,x)) atTop (𝓝 ((1/2:ℝ) • H)) := by
  have hf := (deviation_smooth.differentiable (by simp) 0).hasFDerivAt
  have hp := hf.isLittleO.comp_tendsto (unscale h)
  simp only [Function.comp_def,sub_zero,deviation_zero] at hp
  have he := ((isBigO_refl (fun r : ℝ => r) atTop).smul_isLittleO hp).trans_isBigO
    (h.isBigO_one ℝ)
  have hv := he.tendsto_zero_of_tendsto tendsto_const_nhds
  have hd := ((fderiv ℝ deviation 0).continuous.tendsto _).comp h
  rw [deviation_differential ht] at hd
  have hh := hv.add hd
  simp only [Function.comp_apply,map_smul,smul_sub,sub_add_cancel,zero_add] at hh
  exact hh

lemma derivative_limit (hA : Differentiable ℝ A) (ht : trace3 H = 0)
    (h : Tendsto (fun r : ℝ => r • A (r,x)) atTop (𝓝 H))
    (hd : Tendsto (fun r : ℝ => r^2 • rate A (r,x)) atTop (𝓝 (-H))) :
    Tendsto (fun r : ℝ => r^2 • rate (small A) (r,x)) atTop (𝓝 (-((1/2:ℝ) • H))) := by
  have hf := deviation_smooth.differentiable (by simp)
  have he := (deviation_smooth.continuous_fderiv (by simp)).continuousAt.tendsto.comp (unscale h)
  have hc : Continuous (fun p : (End3 →L[ℝ] End3) × End3 => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hh := (hc.tendsto _).comp (he.prodMk_nhds hd)
  rw [map_neg,deviation_differential ht] at hh
  refine hh.congr fun r => ?_
  simp only [Function.comp_apply,small,rate,fderiv_comp _ (hf _) (hA _),
    ContinuousLinearMap.comp_apply,map_smul]

variable (hA : ScaledOrder 1 5 A)
include hA

lemma remainder_limit (y : V3) :
    Tendsto (fun r : ℝ => r • remainder A (r,y)) atTop (𝓝 0) :=
  (remainder_order hA).value.one_order y

lemma rate_remainder_limit (y : V3) :
    Tendsto (fun r : ℝ => r^2 • rate (remainder A) (r,y)) atTop (𝓝 0) := by
  have h := (remainder_order hA).radial_derivative.radius.radius.value.zero y
  have ht := h.comp (tendsto_id.prodMk (tendsto_const_nhds (x := y)))
  simpa only [Function.comp_def,id_eq,smul_smul,sq,rate] using ht

theorem residual_limit (ht : trace3 H = 0)
    (h : Tendsto (fun r : ℝ => r • A (r,x)) atTop (𝓝 H)) :
    Tendsto (fun r : ℝ => r • residual A (r,x)) atTop (𝓝 ((1/2:ℝ) • H)) := by
  simpa only [add_zero,residual,smul_add] using
    (small_limit ht h).add (remainder_limit hA x)

theorem velocity_limit (ht : trace3 H = 0)
    (h : Tendsto (fun r : ℝ => r • A (r,x)) atTop (𝓝 H))
    (hd : Tendsto (fun r : ℝ => r^2 • rate A (r,x)) atTop (𝓝 (-H))) :
    Tendsto (fun r : ℝ => r^2 • rate (residual A) (r,x)) atTop (𝓝 (-((1/2:ℝ) • H))) := by
  have h₁ := derivative_limit hA.diff ht h hd
  have h₂ := rate_remainder_limit hA x
  rw [← add_zero (-((1/2:ℝ) • H))]
  refine (h₁.add h₂).congr fun r => ?_
  have h' := (((small_order hA).diff (r,x)).hasFDerivAt.add
    ((remainder_order hA).diff (r,x)).hasFDerivAt).fderiv
  have h'' : residual A = small A + remainder A := rfl
  simp only [rate,h'',h',add_apply,smul_add]

def coframeOffset (A : Base3 → End3) (z : Base3) := z.1 • residual A z

theorem coframeOffset_order : ScaledOrder 0 4 (coframeOffset A) := (residual_order hA).radius

theorem coframeOffset_derivative_limit (ht : trace3 H = 0)
    (h : Tendsto (fun r : ℝ => r • A (r,x)) atTop (𝓝 H))
    (hd : Tendsto (fun r : ℝ => r^2 • rate A (r,x)) atTop (𝓝 (-H))) :
    Tendsto (fun r : ℝ => r • rate (coframeOffset A) (r,x)) atTop (𝓝 0) := by
  have hh := (velocity_limit hA ht h hd).add (residual_limit hA ht h)
  rw [neg_add_cancel] at hh
  refine hh.congr fun r => ?_
  change _ = r • fderiv ℝ (amplitude (residual A)) (r,x) (1,0)
  rw [amplitude_derivative ((residual_order hA).diff _),one_smul,smul_add,smul_smul,sq]
  rfl

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
