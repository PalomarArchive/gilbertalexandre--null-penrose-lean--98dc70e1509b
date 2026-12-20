module

public import NullPenrose.Uniformization.BondiJointJets

/-!
# Uniform control on moving tilted cuts

The normalized first-derivative expansion in the original radius
induces joint convergence on each observer's affine levels. The
radial derivative is always paired with a logarithmic derivative
of the graph radius, which stays bounded.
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

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure FirstJet (A : Base3 → Y) (H : V3 → Y) (x : V3) : Prop where
  regular : ∀ᶠ z in skyEnd x, DifferentiableAt ℝ A z
  limit_regular : DifferentiableAt ℝ H x
  value : Tendsto A (skyEnd x) (𝓝 (H x))
  angular : Tendsto (fun z => (fderiv ℝ A z).comp Gauge.angle) (skyEnd x)
    (𝓝 (fderiv ℝ H x))
  radial : Tendsto (fun z => z.1 • fderiv ℝ A z (1,0)) (skyEnd x) (𝓝 0)

structure UniformExpansion (S : Expansion) : Prop where
  tensor : ∀ x : Sph, FirstJet (amplitude S.A) S.H (pt x)
  connection : ∀ x : Sph, Tendsto (amplitude S.w) (skyEnd (pt x)) (𝓝 (S.W (pt x)))
  lapse : ∀ x : Sph, Tendsto (fun z => z.1 ^ 2 * S.κ z) (skyEnd (pt x)) (𝓝 0)
  pressure : ∀ x : Sph, Tendsto (fun z => z.1 ^ 2 * S.p z + z.1)
    (skyEnd (pt x)) (𝓝 (2 * S.m x))

namespace Gauge
variable (D : Gauge) (O : Observer)

lemma radius_positive {t : ℝ} (ht : 0 ≤ t) (y : V3) :
    0 < D.R t y := (D.positive y).trans_le ((D.rays y).radius_ge ht)

lemma inverse_joint (x : V3) :
    Joint (fun t y => (D.R t y)⁻¹) (fun _ => 0) x := by
  have hr := (D.radial_escape x).inv_tendsto_atTop
  refine ⟨?_,differentiableAt_const _,hr,?_⟩
  · filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
    exact ((D.radius_smooth hz).differentiable (by norm_num) _).inv (D.radius_positive hz _).ne'
  have h := (hr.pow 2).neg.smul (D.derivative_limit x)
  rw [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_smul] at h
  rw [(hasFDerivAt_const (0:ℝ) x).fderiv]
  refine h.congr' ?_
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  have hd := (D.radius_smooth hz).differentiable (by norm_num) z.2
  ext1 u
  rw [inverse_derivative hd (D.radius_positive hz _).ne', smul_apply, smul_eq_mul,
    Pi.inv_apply, inv_pow, mul_comm]

def tilted (t : ℝ) (y : V3) := level O (D.R t y) y

lemma tilted_smooth {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 2 (D.tilted O t) :=
  (D.radius_smooth ht).div (Boost.fac_C2 _ _) (fun y => (O.fpos y).ne')

lemma tilted_positive {t : ℝ} (ht : 0 ≤ t) (y : V3) : 0 < D.tilted O t y :=
  level_positive O (D.radius_positive ht _) _

lemma tilted_limit (x : V3) :
    Tendsto (fun z : Base3 => D.tilted O z.1 z.2) (skyEnd x) atTop :=
  by
    have h : Tendsto (fun z : Base3 => O.f z.2) (skyEnd x) (𝓝 (O.f x)) :=
      ((Boost.fac_C2 _ _).continuous.tendsto x).comp (sky_limit x)
    simp only [tilted, level, div_eq_mul_inv]
    exact (D.radial_escape x).atTop_mul_pos (inv_pos.mpr (O.fpos x)) (h.inv₀ (O.fpos x).ne')

lemma tilted_escape (x : V3) :
    Tendsto (fun z : Base3 => (D.tilted O z.1 z.2,z.2)) (skyEnd x) (skyEnd x) :=
  (D.tilted_limit O x).prodMk (sky_limit x)

def logDerivative (t : ℝ) (y : V3) :=
  (D.tilted O t y)⁻¹ • fderiv ℝ (D.tilted O t) y

lemma logDerivative_eq {t : ℝ} (ht : 0 ≤ t) (x : V3) :
    D.logDerivative O t x = (D.R t x)⁻¹ • fderiv ℝ (D.R t) x -
      (O.f x)⁻¹ • fderiv ℝ O.f x := by
  have he : D.tilted O t * O.f = D.R t :=
    funext fun y => div_mul_cancel₀ _ (O.fpos _).ne'
  have hd := ((D.tilted_smooth O ht).differentiable (by norm_num) x).hasFDerivAt.mul
    ((Boost.fac_C2 O.v O.t).differentiable (by norm_num) x).hasFDerivAt
  change HasFDerivAt (D.tilted O t * O.f) _ x at hd
  rw [he] at hd
  ext1 u
  rw [logDerivative, hd.fderiv, smul_apply, sub_apply, smul_apply, smul_apply,
    add_apply, smul_apply, smul_apply]
  have hr := D.radius_positive ht x
  have hf := O.fpos x
  simp only [smul_eq_mul, tilted, level, Observer.f] at *
  field_simp
  ring

lemma logDerivative_limit (x : V3) :
    Tendsto (fun z : Base3 => D.logDerivative O z.1 z.2) (skyEnd x)
      (𝓝 (-((O.f x)⁻¹ • fderiv ℝ O.f x))) := by
  have hf : ContDiff ℝ 2 O.f := Boost.fac_C2 _ _
  have hi := ((hf.continuous.tendsto x).comp (sky_limit x)).inv₀ (O.fpos x).ne'
  have hd := ((hf.continuous_fderiv (by norm_num)).tendsto x).comp (sky_limit x)
  have h := ((D.inverse_joint x).value.smul (D.derivative_limit x)).sub (hi.smul hd)
  rw [zero_smul, zero_sub] at h
  refine h.congr' ?_
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  exact (D.logDerivative_eq O hz z.2).symm

variable {A : Base3 → Y} {H : V3 → Y}

lemma follows_derivative {x : V3} {t : ℝ} (ht : 0 ≤ t)
    (ha : DifferentiableAt ℝ A (D.tilted O t x,x)) :
    fderiv ℝ (follows O D.R A t) x =
      (fderiv ℝ A (D.tilted O t x,x)).comp angle +
      (D.logDerivative O t x).smulRight
        (D.tilted O t x • fderiv ℝ A (D.tilted O t x,x) (1,0)) := by
  have hd := ha.hasFDerivAt.comp (f := fun y => (D.tilted O t y,y)) x
    (((D.tilted_smooth O ht).differentiable (by norm_num) x).hasFDerivAt.prodMk
      (hasFDerivAt_id x))
  ext1 u
  change fderiv ℝ (A ∘ fun y => (D.tilted O t y,y)) x u = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, logDerivative, smul_apply, smul_eq_mul,
    smul_smul, mul_comm (D.tilted O t x)⁻¹, inv_mul_cancel_right₀ (D.tilted_positive O ht _).ne',
    ← map_smul, ← map_add]
  simp [angle]

theorem follows_joint {x : V3} (h : FirstJet A H x) : Joint (follows O D.R A) H x := by
  have he := D.tilted_escape O x
  have hr := he.eventually h.regular
  have ht := (radius_limit x).eventually (eventually_ge_atTop 0)
  refine ⟨?_,h.limit_regular,h.value.comp he,?_⟩
  · filter_upwards [ht,hr] with z hz ha
    exact ha.comp (f := fun y => (D.tilted O z.1 y,y)) z.2
      (((D.tilted_smooth O hz).differentiable (by norm_num) _).prodMk differentiableAt_id)
  have hc : Continuous (fun p : Jet.Form3 × Y => p.1.smulRight p.2) :=
    ((ContinuousLinearMap.smulRightL ℝ V3 Y).continuous.comp continuous_fst).clm_apply
      continuous_snd
  have hi := (h.angular.comp he).add (hc.continuousAt.tendsto.comp
    ((D.logDerivative_limit O x).prodMk_nhds (h.radial.comp he)))
  simp only [ContinuousLinearMap.smulRight_zero, add_zero] at hi
  refine hi.congr' ?_
  filter_upwards [ht,hr] with z hz ha
  exact (D.follows_derivative O hz ha).symm

lemma follows_zero {x : V3} (h : FirstJet (amplitude A) H x) :
    Joint (follows O D.R A) (fun _ => 0) x := by
  have hd : ContDiff ℝ 1 O.f := (Boost.fac_C2 _ _).of_le (by norm_num)
  have h₁ := (D.inverse_joint x).smul ((Joint.fixed hd x).smul (D.follows_joint O h))
  simp only [zero_smul] at h₁
  refine h₁.congr ?_
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  refine Eventually.of_forall fun y => ?_
  have he : (D.R z.1 y)⁻¹ * O.f y * level O (D.R z.1 y) y = 1 := by
    rw [level]
    field_simp [(O.fpos y).ne', (D.radius_positive hz y).ne']
  simp only [follows, amplitude]
  rw [smul_smul, smul_smul, he, one_smul]

lemma gradient_joint (x : V3) :
    Joint (fun t => tgrad (D.R t)) (tgrad D.intercept) x :=
  ((Joint.fixed contDiff_id x).prod ((D.second_order x).chain Jet.raise_smooth)).chain
    (L := fun p => tproj p.1 p.2) (contDiff_tproj contDiff_fst contDiff_snd)

lemma source_joint {S : Expansion} (h : UniformExpansion S) (x : Sph) :
    Joint (source O S D.R) (force O (correction ∘ S.H) + tgrad D.intercept) (pt x) := by
  have hd : ContDiff ℝ 1 (driving O) :=
    ((show ContDiff ℝ 1 (fun _ : V3 => sinh O.t) from contDiff_const).smul
      ((Boost.field_C2 O.v).of_le (by norm_num : (1:WithTop ℕ∞)≤2)))
  have h₁ := ((D.follows_joint O (h.tensor x)).chain correction.contDiff).apply
    (Joint.fixed hd _)
  have hr : ContDiff ℝ 1 reciprocal := by
    unfold reciprocal
    fun_prop
  have h₂ := ((D.follows_zero O (h.tensor x)).chain hr).apply (D.gradient_joint _)
  have he : (fun y => reciprocal 0 (tgrad D.intercept y)) = tgrad D.intercept := by
    funext y
    rw [reciprocal_apply, map_zero, zero_apply, sub_zero]
  simp only [Function.comp_apply, he] at h₂
  exact h₁.add h₂

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
