module

public import NullPenrose.Uniformization.BondiCoframeVelocity

/-!
# Normalization at null infinity

The trace-free part of the first metric coefficient fixes the finite
shear intercept. Both complex velocity channels converge at the
weighted rate required by the complete comparison theorem.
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

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

lemma plus_identity : plus (1 : M2) = 1 := by
  apply Complex.ext <;> norm_num [plus]

lemma minus_identity : minus (1 : M2) = 0 := by
  apply Complex.ext <;> norm_num [minus]

lemma blockPlus_cont (U : Fin 2 → V3) :
    Continuous (fun B : End3 => plus (block U B)) := by
  simp only [plus,block,Matrix.of_apply,Complex.mk_eq_add_mul_I]
  fun_prop

lemma blockMinus_cont (U : Fin 2 → V3) :
    Continuous (fun B : End3 => minus (block U B)) := by
  simp only [minus,block,Matrix.of_apply,Complex.mk_eq_add_mul_I]
  fun_prop

lemma limit_symm {x : Sph} {H : End3} {A : Base3 → End3}
    (h : Tendsto (fun r : ℝ => r • A (r,pt x)) atTop (𝓝 H))
    (hg : ∀ᶠ r in atTop, Riemannian x (A (r,pt x))) (u v : V3) :
    H u ⬝ᵥ v = H v ⬝ᵥ u := by
  have hm (a b : V3) : Continuous (fun B : End3 => B a ⬝ᵥ b) :=
    (continuous_id.clm_apply continuous_const).dotProduct continuous_const
  refine tendsto_nhds_unique (((hm u v).tendsto _).comp h) ?_
  refine (((hm v u).tendsto _).comp h).congr' ?_
  filter_upwards [hg] with r hr
  simp only [Function.comp_apply,_root_.smul_apply,smul_dotProduct,hr.symm v u]

lemma radial_limit {S : Expansion} (ha : ScaledOrder 1 5 S.A) (x : Sph) :
    Tendsto (fun r : ℝ => r^2 • rate S.A (r,pt x)) atTop (𝓝 (-S.H (pt x))) := by
  have hl := (S.tensor x).radial.sub (S.tensor x).value
  rw [zero_sub] at hl
  refine hl.congr fun r => ?_
  rw [amplitude_derivative (ha.diff _),one_smul,amplitude,smul_add,
    add_sub_cancel_right,smul_smul,_root_.sq]
  rfl

variable (O : Observer) (D : Gauge) (A : Base3 → End3) (ω : RN.Angle)

lemma radius_escape : Tendsto (radius O D ω) atTop atTop :=
  (level_tendsto O _).comp (D.rays _).radius_tendsto

lemma distance_shift :
    Tendsto (fun s => distance O D ω s - s) atTop (𝓝 (delay O D (RN.sky ω))) := by
  rw [delay,D.intercept_eq]
  exact (D.rays _).radius_shift

lemma slope_limit : Tendsto (slope O D ω) atTop (𝓝 1) :=
  (D.rays _).speed_limit

lemma slope_shift : Tendsto (fun s => s * (slope O D ω s - 1)) atTop (𝓝 0) := by
  simpa only [pow_one,slope] using (D.rays (pt (sourceAt O ω))).speed_order.lower

lemma matrix_shift (s : ℝ) :
    matrix O D A ω s = distance O D ω s • (1 : M2) +
      factor O (sourceAt O ω) • block (frameAt O ω) (coframeOffset A (position O D ω s)) := by
  rw [matrix,normalized,block_add,block_identity (frameAt_frame O ω),smul_add,
    coframeOffset,block_smul,smul_smul]
  change _ = _ + (factor O (sourceAt O ω) * radius O D ω s) • _
  rw [rescale_radius]

variable {A} (ha : ScaledOrder 1 5 A)
include ha

lemma velocity_shift (s : ℝ) :
    affineVelocity O D A ω s = slope O D ω s • (1 : M2) + slope O D ω s •
      block (frameAt O ω) (rate (coframeOffset A) (position O D ω s)) := by
  have hd := (residual_order ha).diff (position O D ω s)
  have he : rate (normalized A) (position O D ω s) = rate (residual A) (position O D ω s) := by
    unfold rate normalized
    simp [fderiv_fun_add (differentiableAt_const _) hd]
  have hf : rate (coframeOffset A) (position O D ω s) =
      radius O D ω s • rate (residual A) (position O D ω s) + residual A (position O D ω s) := by
    change fderiv ℝ (amplitude (residual A)) (position O D ω s) (1,0) = _
    rw [position,amplitude_derivative hd,one_smul]
    rfl
  rw [affineVelocity,unitMatrix,unitVelocity,← show position O D ω s =
    (radius O D ω s,pt (sourceAt O ω)) from rfl,he,hf,normalized,block_add,block_add,
    block_smul,block_identity (frameAt_frame O ω),products_eq]
  module

omit ha

variable (S : Expansion)

def interceptShear :=
  (factor O (sourceAt O ω) : ℂ) *
    minus (block (frameAt O ω) ((1/2:ℝ) • S.H (pt (sourceAt O ω))))

lemma plus_tracefree
    (h : ∀ᶠ r in atTop, Riemannian (sourceAt O ω) (S.A (r,pt (sourceAt O ω)))) :
    plus (block (frameAt O ω) ((1/2:ℝ) • S.H (pt (sourceAt O ω)))) = 0 := by
  rw [block_smul]
  apply no_atom
  constructor
  · exact limit_symm (A := S.A) (S.tensor _).value h _ _
  · have he := S.tf (sourceAt O ω)
    rw [trace3_frame (frameAt_frame O ω) (S.tangent _)] at he
    exact he

variable (hS : ScaledOrder 1 5 S.A)
include hS

lemma offset_limit :
    Tendsto (fun s => coframeOffset S.A (position O D ω s)) atTop
      (𝓝 ((1/2:ℝ) • S.H (pt (sourceAt O ω)))) :=
  (residual_limit hS (S.tf _) (S.tensor _).value).comp (radius_escape O D ω)

lemma offset_rate_limit :
    Tendsto (fun s => s • rate (coframeOffset S.A) (position O D ω s)) atTop (𝓝 0) := by
  have hh := (coframeOffset_derivative_limit hS (S.tf (sourceAt O ω))
    (S.tensor _).value (radial_limit hS _)).comp (radius_escape O D ω)
  have hf : Tendsto (fun s => s / distance O D ω s) atTop (𝓝 1) := (D.rays _).affine_ratio
  have ht := (hf.mul_const (factor O (sourceAt O ω))).smul hh
  rw [smul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [Function.comp_apply,smul_smul,mul_assoc,rescale_radius,
    div_mul_cancel₀ _ (distance_pos O D ω hs).ne']
  rfl

theorem alpha_limit
    (h : ∀ᶠ r in atTop, Riemannian (sourceAt O ω) (S.A (r,pt (sourceAt O ω)))) :
    Tendsto (fun s => plus (matrix O D S.A ω s) - (s:ℂ)) atTop
      (𝓝 (delay O D (RN.sky ω) : ℂ)) := by
  have hl := ((blockPlus_cont (frameAt O ω)).tendsto _).comp (offset_limit O D ω S hS)
  have ht := (distance_shift O D ω).ofReal.add (hl.const_mul (factor O (sourceAt O ω) : ℂ))
  rw [plus_tracefree O ω S h,mul_zero,add_zero] at ht
  refine ht.congr fun s => ?_
  rw [Function.comp_apply,matrix_shift,plus_add,plus_smul,plus_smul,plus_identity,mul_one,
    Complex.ofReal_sub]
  ring

theorem beta_limit :
    Tendsto (fun s => minus (matrix O D S.A ω s)) atTop (𝓝 (interceptShear O ω S)) := by
  have hl := ((blockMinus_cont (frameAt O ω)).tendsto _).comp (offset_limit O D ω S hS)
  refine (hl.const_mul (factor O (sourceAt O ω) : ℂ)).congr fun s => ?_
  rw [Function.comp_apply,matrix_shift,minus_add,minus_smul,minus_smul,minus_identity,mul_zero,
    zero_add]

theorem alpha_slope_limit :
    Tendsto (fun s : ℝ => (s:ℂ) * (plus (affineVelocity O D S.A ω s) - 1)) atTop (𝓝 0) := by
  have hl := ((blockPlus_cont (frameAt O ω)).tendsto _).comp (offset_rate_limit O D ω S hS)
  have ht := (slope_shift O D ω).ofReal.add ((slope_limit O D ω).ofReal.mul hl)
  have hz : plus (block (frameAt O ω) 0) = 0 := by
    apply Complex.ext <;> simp [plus,block]
  rw [hz,mul_zero,Complex.ofReal_zero,add_zero] at ht
  refine ht.congr fun s => ?_
  rw [Function.comp_apply,velocity_shift O D ω hS,plus_add,plus_smul,plus_smul,
    plus_identity,block_smul,plus_smul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem beta_slope_limit :
    Tendsto (fun s : ℝ => (s:ℂ) * minus (affineVelocity O D S.A ω s)) atTop (𝓝 0) := by
  have hl := ((blockMinus_cont (frameAt O ω)).tendsto _).comp (offset_rate_limit O D ω S hS)
  have ht := (slope_limit O D ω).ofReal.mul hl
  have hz : minus (block (frameAt O ω) 0) = 0 := by
    apply Complex.ext <;> simp [minus,block]
  rw [hz,mul_zero] at ht
  refine ht.congr fun s => ?_
  rw [Function.comp_apply,velocity_shift O D ω hS,minus_add,minus_smul,minus_smul,
    minus_identity,block_smul,minus_smul]
  ring

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
