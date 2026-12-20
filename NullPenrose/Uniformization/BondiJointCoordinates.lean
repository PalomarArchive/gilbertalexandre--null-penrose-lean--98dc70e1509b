module

public import NullPenrose.Uniformization.BondiJointDecay
public import NullPenrose.Uniformization.BondiAffinePressure

/-!
# Smooth dependence of the affine levels

The affine coordinate is the radius minus the intercept plus the
remaining lapse tail. Its positive radial derivative makes the joint
radius–angle map locally invertible. Uniqueness on each ray identifies
the local inverse with the actual family of affine cuts.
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

structure Gauge where
  origin : V3 → ℝ
  positive : ∀ x, 0 < origin x
  smooth : ContDiff ℝ 2 origin
  κ : Base3 → ℝ
  order : Uniform2 3 κ

namespace Gauge
variable (D : Gauge)

def rays (x : V3) : Ray where
  origin := D.origin x
  positive := D.positive x
  κ := along D.κ x
  continuous := (D.order.smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  order := D.order.value.along x

def d := delta (primitive D.κ)

lemma decay : Uniform2 2 D.d := (D.order.integrate (by decide : 0 < 2)).delta

def remaining := primitive D.d

lemma remaining_decay : Uniform2 1 D.remaining := D.decay.integrate (by decide : 0 < 1)

lemma d_eq {x : V3} {r : ℝ} (hr : D.origin x ≤ r) : D.d (r,x) = (D.rays x).deficit r := by
  rw [Ray.deficit, Ray.lapse_eq _ hr]
  rfl

lemma remaining_eq {x : V3} {r : ℝ} (hr : D.origin x ≤ r) :
    D.remaining (r,x) = tail (D.rays x).deficit r := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact D.d_eq (hr.trans (le_of_lt ht))

def intercept (x : V3) := D.origin x + D.remaining (D.origin x,x)

lemma intercept_eq : D.intercept = Bundle.offset D.rays := by
  funext x
  rw [intercept, remaining_eq _ le_rfl]
  rfl

lemma intercept_smooth : ContDiff ℝ 2 D.intercept :=
  D.smooth.add (D.remaining_decay.smooth.comp (D.smooth.prodMk contDiff_id))

def coord (z : Base3) := z.1 - D.intercept z.2 + D.remaining z

lemma coord_smooth : ContDiff ℝ 2 D.coord :=
  (contDiff_fst.sub (D.intercept_smooth.comp contDiff_snd)).add D.remaining_decay.smooth

lemma coord_eq {x : V3} {r : ℝ} (hr : D.origin x ≤ r) :
    D.coord (r,x) = (D.rays x).coordinate r := by
  rw [Ray.coordinate_right _ hr, coord, D.intercept_eq]
  dsimp only
  rw [D.remaining_eq hr]
  rfl

lemma remaining_radial (z : Base3) : fderiv ℝ D.remaining z (1,0) = -D.d z :=
  primitive_radial (by decide : 0 < 1) (D.decay.smooth.of_le (by norm_num))
    D.decay.value D.decay.first _

lemma coord_derivative (z : Base3) (u : Base3) :
    fderiv ℝ D.coord z u =
      u.1 - fderiv ℝ D.intercept z.2 u.2 + fderiv ℝ D.remaining z u := by
  have hh := (D.intercept_smooth.differentiable (by norm_num) z.2).hasFDerivAt.comp z
    hasFDerivAt_snd
  have hd := (hasFDerivAt_fst.sub hh).add
    (D.remaining_decay.smooth.differentiable (by norm_num) z).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv u

lemma coord_radial (z : Base3) :
    fderiv ℝ D.coord z (1,0) = exp (-primitive D.κ z) := by
  rw [coord_derivative, remaining_radial, d, delta]
  simp

lemma coord_strict (x : V3) : StrictMono (fun r => D.coord (r,x)) := by
  refine strictMono_of_hasDerivAt_pos (f' := fun r => fderiv ℝ D.coord (r,x) (1,0))
    (fun r => ?_) (fun _ => ?_)
  · exact (D.coord_smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x))
  · rw [D.coord_radial]
    exact exp_pos _

def chart (z : Base3) := (D.coord z, z.2)

lemma chart_smooth : ContDiff ℝ 2 D.chart := D.coord_smooth.prodMk contDiff_snd

lemma chart_injective : Function.Injective D.chart := by
  rintro ⟨r,x⟩ ⟨s,y⟩ h
  obtain ⟨h₁,rfl⟩ := Prod.mk.inj h
  exact Prod.ext ((D.coord_strict x).injective h₁) rfl

lemma chart_derivative (z u : Base3) :
    fderiv ℝ D.chart z u = (fderiv ℝ D.coord z u, u.2) :=
  DFunLike.congr_fun ((D.coord_smooth.differentiable (by norm_num) z).hasFDerivAt.prodMk
    hasFDerivAt_snd).fderiv u

lemma chart_derivative_injective (z : Base3) :
    Function.Injective (fderiv ℝ D.chart z) := by
  change Function.Injective (fderiv ℝ D.chart z).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨t,u⟩ h
  change fderiv ℝ D.chart z (t,u) = (0,0) at h
  rw [D.chart_derivative] at h
  obtain ⟨ht,hu⟩ := Prod.mk.inj h
  change u = 0 at hu
  subst u
  rw [show ((t,0):Base3) = t • ((1,0):Base3) by simp, map_smul,
    coord_radial, smul_eq_mul] at ht
  rw [(mul_eq_zero.mp ht).resolve_right (Real.exp_pos _).ne']
  rfl

def linearization (z : Base3) : Base3 ≃L[ℝ] Base3 :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ D.chart z).toLinearMap
    (D.chart_derivative_injective z)).toContinuousLinearEquiv

lemma local_inverse (z : Base3) : ∃ g : Base3 → Base3,
    ContDiffAt ℝ 2 g (D.chart z) ∧ ∀ᶠ y in 𝓝 (D.chart z), D.chart (g y) = y := by
  have hd : HasFDerivAt D.chart (D.linearization z : Base3 →L[ℝ] Base3) z :=
    (D.chart_smooth.differentiable (by norm_num) _).hasFDerivAt
  have hc := D.chart_smooth.contDiffAt (x := z)
  exact ⟨_, hc.to_localInverse hd (by norm_num),
    (hc.hasStrictFDerivAt hd (by norm_num)).eventually_right_inverse⟩

def R := Bundle.sectionRadius D.rays

lemma coord_radius {t : ℝ} (ht : 0 ≤ t) (x : V3) :
    D.coord (D.R t x,x) = t := by
  exact (D.coord_eq ((D.rays x).radius_ge ht)).trans ((D.rays x).coord_radius t)

lemma chart_radius {t : ℝ} (ht : 0 ≤ t) (x : V3) :
    D.chart (D.R t x,x) = (t,x) := Prod.ext (D.coord_radius ht x) rfl

lemma radius_smooth {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 2 (D.R t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨g,hg,he⟩ := D.local_inverse (D.R t x,x)
  rw [D.chart_radius ht] at hg he
  have hi : ContDiff ℝ 2 (fun y : V3 => (t,y)) := contDiff_const.prodMk contDiff_id
  refine ((hg.comp (f := fun y => (t,y)) x hi.contDiffAt).fst).congr_of_eventuallyEq ?_
  filter_upwards [(hi.continuous.tendsto x).eventually he] with y hy
  exact congrArg Prod.fst (D.chart_injective ((D.chart_radius ht y).trans hy.symm))

def angle : V3 →L[ℝ] Base3 := ContinuousLinearMap.inr ℝ ℝ V3

def radialGraph (t : ℝ) (x : V3) := (D.R t x,x)

lemma graph_smooth {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 2 (D.radialGraph t) :=
  (D.radius_smooth ht).prodMk contDiff_id

lemma graph_deriv {t : ℝ} (ht : 0 ≤ t) (x u : V3) :
    fderiv ℝ (D.radialGraph t) x u = (fderiv ℝ (D.R t) x u,u) :=
  DFunLike.congr_fun
    (((D.radius_smooth ht).differentiable (by norm_num) x).hasFDerivAt.prodMk
      (hasFDerivAt_id _)).fderiv u

theorem radius_differential {t : ℝ} (ht : 0 ≤ t) (x : V3) :
    fderiv ℝ (D.R t) x = exp (primitive D.κ (D.radialGraph t x)) •
      (fderiv ℝ D.intercept x - (fderiv ℝ D.remaining (D.radialGraph t x)).comp angle) := by
  have he : D.coord ∘ D.radialGraph t = fun _ => t := funext (D.coord_radius ht)
  have hd := (D.coord_smooth.differentiable (by norm_num) (D.radialGraph t x)).hasFDerivAt.comp x
    ((D.graph_smooth ht).differentiable (by norm_num) x).hasFDerivAt
  rw [he] at hd
  ext1 u
  have hi := DFunLike.congr_fun (hd.unique (hasFDerivAt_const _ _)) u
  rw [ContinuousLinearMap.comp_apply, zero_apply, D.graph_deriv ht,
    show (fderiv ℝ (D.R t) x u,u) =
      fderiv ℝ (D.R t) x u • ((1,0):Base3) + angle u by simp [angle],
    map_add, map_smul, D.coord_radial, D.coord_derivative _ (angle u),
    smul_eq_mul, exp_neg] at hi
  change fderiv ℝ (D.R t) x u * (exp (primitive D.κ (D.radialGraph t x)))⁻¹ +
    (0 - fderiv ℝ D.intercept x u + fderiv ℝ D.remaining (D.radialGraph t x) (angle u)) = 0 at hi
  rw [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  field_simp at hi
  linarith

theorem radial_escape (x : V3) :
    Tendsto (fun z : Base3 => D.R z.1 z.2) (skyEnd x) atTop := by
  rw [tendsto_atTop]
  intro r
  have hc : Continuous (fun y => D.coord (r,y)) :=
    D.coord_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have h := (hc.tendsto x).comp (sky_limit x)
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0),
    (radius_limit x).eventually (eventually_ge_atTop (D.coord (r,x)+1)),
    h.eventually (gt_mem_nhds (show D.coord (r,x) < D.coord (r,x)+1 by linarith))]
    with z hz hp hr
  apply (D.coord_strict z.2).le_iff_le.mp
  rw [D.coord_radius hz]
  exact (le_of_lt hr).trans hp

theorem graph_escape (x : V3) :
    Tendsto (fun z : Base3 => D.radialGraph z.1 z.2) (skyEnd x) (skyEnd x) :=
  (D.radial_escape x).prodMk (sky_limit x)

theorem shift_limit (x : V3) :
    Tendsto (fun z : Base3 => D.R z.1 z.2 - z.1) (skyEnd x) (𝓝 (D.intercept x)) := by
  have hu := (D.intercept_smooth.continuous.tendsto x).comp (sky_limit x)
  have hr := (D.remaining_decay.value.zero x).comp (D.graph_escape x)
  have h := hu.sub hr
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  have he := D.coord_radius hz z.2
  unfold coord at he
  change D.intercept z.2 - D.remaining (D.R z.1 z.2,z.2) = _
  dsimp only at he
  linarith

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
