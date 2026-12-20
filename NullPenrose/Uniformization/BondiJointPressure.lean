module

public import NullPenrose.Uniformization.BondiJointProfiles

/-!
# Uniform convergence of the pressure density

The weighted angular divergence contains no unbounded term after
the leading drift is removed. The original pressure and the lapse
estimates give joint convergence of the measured density on the
compact sky.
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

lemma trace_continuous :
    Continuous (fun z : V3 × End3 => tangentialTrace z.1 z.2) := by
  have hp : Continuous project := by
    apply continuous_clm_apply.mpr
    intro u
    simp only [project_apply, dotProduct]
    fun_prop
  exact trace3.continuous.comp (continuous_snd.clm_comp (hp.comp continuous_fst))

lemma divergence_scaled {x : V3} {F G : V3 → V3}
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) (r : ℝ) :
    r * (divergence F x + divergence G x) =
      tangentialTrace x (r • fderiv ℝ (F+G) x) := by
  unfold divergence tangentialTrace
  rw [fderiv_add hf hg, ContinuousLinearMap.smul_comp, ContinuousLinearMap.add_comp,
    map_smul, map_add, smul_eq_mul]

namespace Gauge
variable (D : Gauge) (O : Observer)

variable {S : Expansion}

lemma scaled_source {t : ℝ} (ht : 0 ≤ t) (x : V3)
    (hs : DifferentiableAt ℝ (source O S D.R t) x) :
    D.R t x * (divergence (flux O S D.R t) x + divergence O.b x) =
      tangentialTrace x (fderiv ℝ (source O S D.R t) x +
        (-(D.R t x)⁻¹ • fderiv ℝ (D.R t) x).smulRight (source O S D.R t x)) := by
  have he : flux O S D.R t = -O.b + (D.R t)⁻¹ • source O S D.R t :=
    funext fun y => flux_exact O S (D.radius_positive ht y)
  have hb : DifferentiableAt ℝ O.b x :=
    (Boost.drift_C2 _ _).differentiable (by norm_num) _
  have hr := (D.radius_smooth ht).differentiable (by norm_num) x
  have hp := D.radius_positive ht x
  have hi : DifferentiableAt ℝ (D.R t)⁻¹ x := hr.inv hp.ne'
  rw [he, divergence_scaled (hb.neg.add (hi.smul hs)) hb, neg_add_cancel_comm,
    (hi.hasFDerivAt.smul hs.hasFDerivAt).fderiv]
  congr 1
  ext1 u
  rw [smul_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Pi.inv_apply, smul_add, smul_inv_smul₀ hp.ne', add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_smul, smul_eq_mul]
  have hh : fderiv ℝ (D.R t)⁻¹ x u =
      fderiv ℝ (D.R t) x u * -(D.R t x ^ 2)⁻¹ :=
    inverse_derivative hr hp.ne' _
  rw [hh]
  congr 2
  field_simp

lemma source_limit (h : UniformExpansion S) (x : Sph) :
    Tendsto (fun z : Base3 => D.R z.1 z.2 *
      (divergence (flux O S D.R z.1) z.2 + divergence O.b z.2))
      (skyEnd (pt x)) (𝓝 (divergence
        (force O (correction ∘ S.H) + tgrad D.intercept) (pt x))) := by
  have hs := D.source_joint O h x
  have hc : Continuous (fun p : Jet.Form3 × V3 => p.1.smulRight p.2) :=
    ((ContinuousLinearMap.smulRightL ℝ V3 V3).continuous.comp continuous_fst).clm_apply
      continuous_snd
  have hr := (D.inverse_joint (pt x)).value.neg.smul (D.derivative_limit (pt x))
  have ht := hs.differential.add (hc.continuousAt.tendsto.comp (hr.prodMk_nhds hs.value))
  simp only [neg_zero, zero_smul, ContinuousLinearMap.zero_smulRight, add_zero] at ht
  refine (trace_continuous.continuousAt.tendsto.comp
    ((sky_limit (pt x)).prodMk_nhds ht)).congr' ?_
  filter_upwards [(radius_limit (pt x)).eventually (eventually_ge_atTop 0), hs.regular]
    with z hz hs'
  exact (D.scaled_source O hz _ hs').symm

lemma logSlope_joint (x : V3) :
    Tendsto (fun z : Base3 => logSlope O D.R z.1 z.2) (skyEnd x) (𝓝 (-O.b x)) := by
  have hb : Continuous O.b := (Boost.drift_C2 _ _).continuous
  have hl := ((hb.tendsto x).comp (sky_limit x)).neg.add
    ((D.inverse_joint x).value.smul (D.gradient_joint x).value)
  rw [zero_smul, add_zero] at hl
  exact hl

lemma flux_joint (h : UniformExpansion S) (x : Sph) :
    Tendsto (fun z : Base3 => flux O S D.R z.1 z.2) (skyEnd (pt x)) (𝓝 (-O.b (pt x))) := by
  have hb : Continuous O.b := (Boost.drift_C2 _ _).continuous
  have hl := ((hb.tendsto (pt x)).comp (sky_limit _)).neg.add
    ((D.inverse_joint _).value.smul (D.source_joint O h x).value)
  rw [zero_smul, add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [(radius_limit (pt x)).eventually (eventually_ge_atTop 0)] with z hz
  exact (flux_exact O S (D.radius_positive hz z.2)).symm

lemma graph_joint (h : UniformExpansion S) (x : Sph) :
    Tendsto (fun z : Base3 => D.tilted O z.1 z.2 ^ 2 * graphPressure O S D.R z.1 z.2 +
      D.tilted O z.1 z.2 * (1 + divergence O.b z.2)) (skyEnd (pt x))
      (𝓝 (2 * S.m x + laplacian D.intercept x / O.f (pt x))) := by
  have he := D.tilted_escape O (pt x)
  have hF := D.flux_joint O h x
  have hf : ContDiff ℝ 2 O.f := Boost.fac_C2 _ _
  have hw := (tendsto_dot ((h.connection x).comp he) hF).const_mul 2
  have hκ := ((h.lapse x).comp he).mul (tendsto_dot (D.logSlope_joint O (pt x)) hF)
  have hd := (D.source_limit O h x).div
    ((hf.continuous.tendsto _).comp (sky_limit (pt x))) (O.fpos _).ne'
  have h₁ := ((((h.pressure x).comp he).add hd).add hw).add hκ
  have hD : DifferentiableAt ℝ (force O (correction ∘ S.H)) (pt x) :=
    (correction.differentiableAt.comp _ (S.tensor x).limit_regular).clm_apply
      (driving_diff O _)
  rw [divergence_add hD (D.gradient_joint _).limit_regular, divergence_force,
    dotProduct_neg, mul_neg, zero_mul, add_zero, add_div,
    mul_div_cancel_left₀ _ (O.fpos _).ne', add_left_comm, add_assoc,
    show ∀ z q : ℝ, z + (q + -z) = q by intros; ring] at h₁
  refine h₁.congr' ?_
  filter_upwards [(radius_limit (pt x)).eventually (eventually_ge_atTop 0)] with z ht
  simp only [Pi.div_apply, Function.comp_apply, amplitude, graphPressure, smul_dotProduct, smul_eq_mul, tilted]
  have hh : D.R z.1 z.2 = level O (D.R z.1 z.2) z.2 * O.f z.2 :=
    (div_mul_cancel₀ _ (O.fpos _).ne').symm
  generalize hv : level O (D.R z.1 z.2) z.2 = v
  rw [hv] at hh
  have hp : 0 < v := hv ▸ level_positive O (D.radius_positive ht _) _
  rw [hh]
  field_simp [(O.fpos _).ne']
  ring

lemma joint_deficit (x : V3) :
    Tendsto (fun z : Base3 => D.R z.1 z.2 * D.d (D.radialGraph z.1 z.2)) (skyEnd x)
      (𝓝 0) := by
  have hi : Uniform 1 (fun z => z.1 * D.d z) := by
    intro y
    obtain ⟨U,hU,C,hC,R,hR,hb⟩ := D.decay.value y
    refine ⟨U,hU,C,hC,R,hR,fun u hu r hr => ?_⟩
    have hp := lt_of_lt_of_le zero_lt_one (hR.trans hr)
    rw [norm_mul, Real.norm_of_nonneg hp.le]
    refine (mul_le_mul_of_nonneg_left (hb u hu r hr) hp.le).trans_eq ?_
    norm_num [Real.rpow_neg hp.le]
    field_simp
  exact (hi.zero x).comp (D.graph_escape x)

def atSky (x : Sph) : Filter (ℝ × Sph) := atTop ×ˢ 𝓝 x

lemma skyEnd_pt (x : Sph) :
    Tendsto (fun z : ℝ × Sph => (z.1,pt z.2)) (atSky x) (skyEnd (pt x)) :=
  tendsto_fst.prodMk ((continuous_pt.tendsto x).comp tendsto_snd)

lemma observed_joint (h : UniformExpansion S) (x : Sph) :
    Tendsto (fun z : ℝ × Sph => D.R z.1 (pt z.2)^2 *
      (O.f (pt z.2) * graphPressure O S D.R z.1 (pt z.2)) + D.R z.1 (pt z.2))
      (atSky x) (𝓝 (2 * S.boostedMass O (sky O x) +
        factor O x ^ 2 * laplacian D.intercept x)) := by
  have hf : Continuous O.f := (Boost.fac_C2 _ _).continuous
  have h₁ := ((((hf.tendsto (pt x)).comp (sky_limit (pt x))).pow 3).mul
    (D.graph_joint O h x)).comp (skyEnd_pt x)
  rw [S.boosted_eq, transformed_apply, factor]
  rw [show O.f (pt x)^3 * (2 * S.m x + laplacian D.intercept x / O.f (pt x)) =
      2 * (O.f (pt x)^3 * S.m x) + O.f (pt x)^2 * laplacian D.intercept x by
      field_simp [(O.fpos _).ne']] at h₁
  refine h₁.congr fun z => ?_
  simp only [Function.comp_apply, tilted, level, Expansion.div_b]
  field_simp [(O.fpos _).ne']
  ring

theorem pressure_joint (h : UniformExpansion S) (x : Sph) :
    Tendsto (fun z : ℝ × Sph => Bundle.mass O S D.rays z.1 z.2) (atSky x)
      (𝓝 (Bundle.terminal O S D.rays x)) := by
  have hh := ((D.decay.value.zero (pt x)).comp (D.graph_escape _)).comp (skyEnd_pt x)
  have hf := ((hh.const_sub 1).mul (D.observed_joint O h x)).add
    ((D.joint_deficit _).comp (skyEnd_pt x))
  have hi := hf.sub ((D.shift_limit _).comp (skyEnd_pt x))
  rw [sub_zero, one_mul, add_zero, D.intercept_eq] at hi
  refine hi.congr' ?_
  have ht : Tendsto (fun z : ℝ × Sph => z.1) (atSky x) atTop := tendsto_fst
  filter_upwards [ht.eventually (eventually_ge_atTop 0)] with z hz
  simp only [Function.comp_apply, radialGraph, R, Bundle.mass, Bundle.pressure, Bundle.sectionRadius]
  rw [D.d_eq ((D.rays (pt z.2)).radius_ge hz)]
  unfold Ray.deficit
  ring

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
