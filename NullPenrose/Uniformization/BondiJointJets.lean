module

public import NullPenrose.Uniformization.BondiJointCoordinates

/-!
# Joint angular jets along the affine foliation

The derivative of a translated graph is the derivative of its
intercept in the limit. The same statement holds for the Hessian,
uniformly on compact angular patches. This supplies the angular
hypotheses of the affine pressure formula.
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

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Joint (F : ℝ → V3 → Y) (H : V3 → Y) (x : V3) : Prop where
  regular : ∀ᶠ z in skyEnd x, DifferentiableAt ℝ (F z.1) z.2
  limit_regular : DifferentiableAt ℝ H x
  value : Tendsto (fun z : Base3 => F z.1 z.2) (skyEnd x) (𝓝 (H x))
  differential : Tendsto (fun z : Base3 => fderiv ℝ (F z.1) z.2) (skyEnd x) (𝓝 (fderiv ℝ H x))

namespace Joint

variable {F G : ℝ → V3 → Y} {H : V3 → Y} {x : V3}

lemma ordinary (h : Joint F H x) : Jet F H x := by
  have hx : Tendsto (fun t => (t,x)) atTop (skyEnd x) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine ⟨hx.eventually h.regular, h.limit_regular, h.value.comp hx, fun u _ => ?_⟩
  exact ((ContinuousLinearMap.apply ℝ Y u).continuous.continuousAt.tendsto).comp
    (h.differential.comp hx)

lemma fixed (h : ContDiff ℝ 1 H) (x : V3) : Joint (fun _ => H) H x :=
  ⟨Eventually.of_forall (fun _ => h.differentiable one_ne_zero _),
    h.differentiable one_ne_zero x,
    (h.continuous.tendsto x).comp (sky_limit x),
    ((h.continuous_fderiv one_ne_zero).tendsto x).comp (sky_limit x)⟩

lemma congr (h : Joint F H x)
    (he : ∀ᶠ z in skyEnd x, F z.1 =ᶠ[𝓝 z.2] G z.1) : Joint G H x := by
  refine ⟨?_, h.limit_regular, h.value.congr' ?_, h.differential.congr' ?_⟩
  · filter_upwards [h.regular, he] with t ht hh
    exact ht.congr_of_eventuallyEq hh.symm
  · exact he.mono fun _ ht => ht.eq_of_nhds
  · exact he.mono fun _ ht => ht.fderiv_eq

lemma prod {A : ℝ → V3 → Z} {K : V3 → Z} (h : Joint F H x) (k : Joint A K x) :
    Joint (fun t y => (F t y,A t y)) (fun y => (H y,K y)) x := by
  refine ⟨?_, h.limit_regular.prodMk k.limit_regular, h.value.prodMk_nhds k.value, ?_⟩
  · filter_upwards [h.regular,k.regular] with z hz ha
    exact hz.prodMk ha
  have hc : Continuous (fun p : (V3 →L[ℝ] Y) × (V3 →L[ℝ] Z) => p.1.prod p.2) := by
    apply continuous_clm_apply.mpr
    intro u
    exact (continuous_fst.clm_apply continuous_const).prodMk
      (continuous_snd.clm_apply continuous_const)
  rw [(h.limit_regular.hasFDerivAt.prodMk k.limit_regular.hasFDerivAt).fderiv]
  refine (hc.continuousAt.tendsto.comp (h.differential.prodMk_nhds k.differential)).congr' ?_
  filter_upwards [h.regular,k.regular] with z hz ha
  exact (hz.hasFDerivAt.prodMk ha.hasFDerivAt).fderiv.symm

lemma chain (h : Joint F H x) {L : Y → Z} (hL : ContDiff ℝ 1 L) :
    Joint (fun t => L ∘ F t) (L ∘ H) x := by
  have hd := hL.differentiable one_ne_zero
  refine ⟨h.regular.mono fun t ht => (hd _).comp _ ht, (hd _).comp _ h.limit_regular,
    hL.continuous.continuousAt.tendsto.comp h.value, ?_⟩
  have hc : Continuous (fun p : Y × (V3 →L[ℝ] Y) => (fderiv ℝ L p.1).comp p.2) :=
    ((hL.continuous_fderiv one_ne_zero).comp continuous_fst).clm_comp continuous_snd
  rw [fderiv_comp _ (hd _) h.limit_regular]
  refine (hc.continuousAt.tendsto.comp (h.value.prodMk_nhds h.differential)).congr' ?_
  filter_upwards [h.regular] with z hz
  exact (fderiv_comp _ (hd _) hz).symm

lemma apply {A : ℝ → V3 → (Y →L[ℝ] Z)} {B : V3 → (Y →L[ℝ] Z)}
    (h : Joint A B x) (k : Joint F H x) :
    Joint (fun t y => A t y (F t y)) (fun y => B y (H y)) x :=
  (h.prod k).chain (L := fun p => p.1 p.2) (contDiff_fst.clm_apply contDiff_snd)

lemma smul {a : ℝ → V3 → ℝ} {c : V3 → ℝ} (h : Joint a c x) (k : Joint F H x) :
    Joint (fun t y => a t y • F t y) (fun y => c y • H y) x :=
  (h.prod k).chain (L := fun p => p.1 • p.2) (contDiff_fst.smul contDiff_snd)

lemma add {K : V3 → Y} (h : Joint F H x) (k : Joint G K x) :
    Joint (fun t => F t + G t) (H+K) x :=
  (h.prod k).chain (L := fun p => p.1 + p.2) (contDiff_fst.add contDiff_snd)

lemma sub {K : V3 → Y} (h : Joint F H x) (k : Joint G K x) :
    Joint (fun t => F t - G t) (H-K) x :=
  (h.prod k).chain (L := fun p => p.1 - p.2) (contDiff_fst.sub contDiff_snd)

end Joint

namespace Gauge
variable (D : Gauge)

lemma derivative_limit (x : V3) :
    Tendsto (fun z : Base3 => fderiv ℝ (D.R z.1) z.2) (skyEnd x)
      (𝓝 (fderiv ℝ D.intercept x)) := by
  have hs := D.graph_escape x
  have ha := ((D.order.integrate (by decide : 0 < 2)).value.zero x).comp hs
  have hb := (Real.continuous_exp.tendsto 0).comp ha
  have hc := ((D.intercept_smooth.continuous_fderiv (by norm_num)).tendsto x).comp (sky_limit x)
  have hc' : Continuous (fun A : Base3 →L[ℝ] ℝ => A.comp angle) :=
    continuous_id.clm_comp continuous_const
  have hd := (hc'.tendsto 0).comp ((D.remaining_decay.first.zero x).comp hs)
  have h := hb.smul (hc.sub hd)
  rw [exp_zero, ContinuousLinearMap.zero_comp, sub_zero, one_smul] at h
  refine h.congr' ?_
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  exact (D.radius_differential hz z.2).symm

lemma graph_differential (x : V3) :
    Tendsto (fun z : Base3 => fderiv ℝ (D.radialGraph z.1) z.2) (skyEnd x)
      (𝓝 ((fderiv ℝ D.intercept x).prod (ContinuousLinearMap.id ℝ V3))) := by
  have hc : Continuous (fun A : V3 →L[ℝ] ℝ => A.prod (ContinuousLinearMap.id ℝ V3)) := by
    apply continuous_clm_apply.mpr
    intro u
    exact (continuous_id.clm_apply continuous_const).prodMk continuous_const
  refine (hc.continuousAt.tendsto.comp (D.derivative_limit x)).congr' ?_
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  ext1 u
  exact (D.graph_deriv hz z.2 u).symm

lemma vanish {n : ℕ} {F : Base3 → Y} (hc : ContDiff ℝ 1 F)
    (h : Uniform (n+1) F) (hd : Uniform (n+1) (fderiv ℝ F)) (x : V3) :
    Joint (fun t => F ∘ D.radialGraph t) (fun _ => 0) x := by
  have hs := D.graph_escape x
  have hf := hc.differentiable one_ne_zero
  refine ⟨?_,differentiableAt_const _,(h.zero x).comp hs,?_⟩
  · filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
    exact (hf _).comp _ ((D.graph_smooth hz).differentiable (by norm_num) _)
  have hL : Continuous (fun p : (Base3 →L[ℝ] Y) × (V3 →L[ℝ] Base3) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  have ht := hL.continuousAt.tendsto.comp (((hd.zero x).comp hs).prodMk_nhds
    (D.graph_differential x))
  rw [ContinuousLinearMap.zero_comp] at ht
  rw [(hasFDerivAt_const (0:Y) x).fderiv]
  refine ht.congr' ?_
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  exact (fderiv_comp _ (hf _) ((D.graph_smooth hz).differentiable (by norm_num) _)).symm

lemma remaining_joint (x : V3) :
    Joint (fun t => (fderiv ℝ D.remaining) ∘ D.radialGraph t) (fun _ => 0) x :=
  D.vanish (D.remaining_decay.smooth.fderiv_right (by norm_num))
    D.remaining_decay.first D.remaining_decay.second x

lemma primitive_joint (x : V3) :
    Joint (fun t => primitive D.κ ∘ D.radialGraph t) (fun _ => 0) x := by
  have h := D.order.integrate (by decide : 0 < 2)
  exact D.vanish (h.smooth.of_le (by norm_num)) h.value h.first x

theorem second_order (x : V3) :
    Joint (fun t => fderiv ℝ (D.R t)) (fderiv ℝ D.intercept) x := by
  have he := (D.primitive_joint x).chain Real.contDiff_exp
  have hu := Joint.fixed (D.intercept_smooth.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2)) x
  have hr : ContDiff ℝ 1 (fun A : Base3 →L[ℝ] ℝ => A.comp angle) :=
    contDiff_id.clm_comp contDiff_const
  have hh := he.smul (hu.sub ((D.remaining_joint x).chain hr))
  simp only [Function.comp_def, Real.exp_zero, ContinuousLinearMap.zero_comp,
    Pi.sub_apply, sub_zero, one_smul] at hh
  refine hh.congr ?_
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  exact Eventually.of_forall fun y => (D.radius_differential hz y).symm

theorem levels (x : V3) :
    Levels (Bundle.sectionRadius D.rays) (Bundle.offset D.rays) x := by
  rw [← D.intercept_eq]
  refine ⟨?_, ?_, (D.second_order x).ordinary⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (D.radius_smooth ht).differentiable (by norm_num) x
  rw [D.intercept_eq]
  exact (D.rays x).radius_shift

theorem pressure_limit (O : Observer) (S : Expansion) (x : Sph) :
    Tendsto (fun s => Bundle.mass O S D.rays s x) atTop
      (𝓝 (Bundle.terminal O S D.rays x)) :=
  Bundle.affine_limit O S D.rays (D.levels _)

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
