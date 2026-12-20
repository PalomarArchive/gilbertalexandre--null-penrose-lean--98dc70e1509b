module

public import NullPenrose.Uniformization.BondiAffineFlat

/-!
# The normal connection on complete rays

The scaled derivative of the lapse tends to zero. The leading normal
connection includes the correction from the anisotropic shear and
the derivative of the affine intercept. This yields a bounded scaled
connection square on each entire ray.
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

lemma Uniform.one_order {F : Base3 → Y} (h : Uniform 2 F) (x : V3) :
    Tendsto (fun r : ℝ => r • F (r,x)) atTop (𝓝 0) := by
  obtain ⟨U,hU,C,_,R,hR,hb⟩ := h x
  have ht : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop R] with r hr
  have hp := lt_of_lt_of_le zero_lt_one (hR.trans hr)
  have hf := hb x (mem_of_mem_nhds hU) r hr
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv] at hf
  rw [norm_smul, Real.norm_of_nonneg hp.le]
  exact (mul_le_mul_of_nonneg_left hf hp.le).trans_eq (by field_simp)

namespace Gauge
variable (D : Gauge) (O : Observer) (S : Expansion)

lemma logLapse_eq {s : ℝ} (hs : 0 ≤ s) :
    D.logLapse s = fun y => -((primitive D.κ ∘ D.radialGraph s) y) := by
  funext y
  rw [logLapse, R,Bundle.sectionRadius,Ray.lapse_eq _ ((D.rays y).radius_ge hs),Real.log_exp]
  rfl

lemma logLapse_limit (x : V3) :
    Tendsto (fun s : ℝ => s • fderiv ℝ (D.logLapse s) x) atTop (𝓝 0) := by
  have h := D.order.integrate (by decide : 0 < 2)
  have hh := (h.first.one_order x).comp (D.rays x).radius_tendsto
  have hg := (D.graph_differential x).comp
    (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  have hh' := ((D.rays x).affine_ratio.smul hh).neg
  rw [one_smul,neg_zero] at hh'
  have hL : Continuous (fun p : (Base3 →L[ℝ] ℝ) × (V3 →L[ℝ] Base3) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  have ht := hL.continuousAt.tendsto.comp (hh'.prodMk_nhds hg)
  rw [ContinuousLinearMap.zero_comp] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  have hp := D.radius_positive hs x
  rw [D.logLapse_eq hs, fderiv_fun_neg, fderiv_comp _
    (h.smooth.differentiable (by norm_num) _)
    ((D.graph_smooth hs).differentiable (by norm_num) _)]
  ext1 u
  simp only [Function.comp_apply,id_eq,ContinuousLinearMap.comp_apply,neg_apply,smul_apply,
    smul_eq_mul,radialGraph, R,Bundle.sectionRadius]
  change 0 < (D.rays x).radius s at hp
  field_simp

lemma tends_radius (x : V3) :
    Tendsto (fun s => D.tilted O s x) atTop atTop :=
  (level_tendsto O x).comp (D.rays x).radius_tendsto

lemma radius_ratio (x : V3) :
    Tendsto (fun s => s / D.tilted O s x) atTop (𝓝 (O.f x)) := by
  have h := ((D.rays x).affine_ratio).mul_const (O.f x)
  rw [one_mul] at h
  refine h.congr (fun s => ?_)
  rw [tilted,level,div_div_eq_mul_div,div_mul_eq_mul_div]
  rfl

def connectionLimit (x u : V3) :=
  O.f x * ((S.W x ⬝ᵥ u) - (O.b x ⬝ᵥ S.H x u) / 2) - (tgrad D.intercept x ⬝ᵥ u)

theorem connection_limit {x : Sph} {u : V3} (hu : u ⬝ᵥ pt x = 0) :
    Tendsto (fun s : ℝ => s * (D.connection O S s (pt x) ⬝ᵥ u))
      atTop (𝓝 (D.connectionLimit O S (pt x) u)) := by
  have hr := D.tends_radius O (pt x)
  have hs := logSlope_limit O (D.levels (pt x))
  have hw := tendsto_dot ((S.connection x).comp hr) (tendsto_const_nhds (x := u))
  have hκ := ((S.lapse x).comp hr).mul (tendsto_dot hs (tendsto_const_nhds (x := u)))
  have hσ := tendsto_dot hs (tendsto_eval ((S.optical_limit x).comp hr) u)
  have hR := (D.rays (pt x)).affine_ratio
  have hU := tendsto_dot (D.gradient_joint (pt x)).ordinary.value (tendsto_const_nhds (x := u))
  have he : Continuous (fun L : V3 →L[ℝ] ℝ => L u) := continuous_id.clm_apply continuous_const
  have hl := (he.tendsto _).comp (D.logLapse_limit (pt x))
  have ht := (((D.radius_ratio O (pt x)).mul ((hw.add hκ).sub hσ)).sub (hR.mul hU)).sub hl
  simp only [zero_mul, add_zero, smul_apply, dotProduct_smul, neg_dotProduct,
    smul_eq_mul, one_mul, zero_apply, sub_zero,
    show ∀ b : ℝ, (-1/2 : ℝ) * -b = b / 2 by intros; ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s ht
  have hp := D.tilted_positive O ht (pt x)
  have h₀ := D.radius_positive ht (pt x)
  change 0 < (D.rays (pt x)).radius s at h₀
  simp only [Function.comp_apply,D.connection_pair O S s hu,Expansion.shape,
    logSlope,add_dotProduct,neg_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
    smul_apply,smul_eq_mul]
  simp only [R,Bundle.sectionRadius]
  field_simp
  ring

theorem connection_vector_limit (x : Sph) :
    ∃ w : V3, Tendsto (fun s : ℝ => s • D.connection O S s (pt x)) atTop (𝓝 w) := by
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  have h₁ := (D.connection_limit O S F.hux).smul (tendsto_const_nhds (x := u))
  have h₂ := (D.connection_limit O S F.hvx).smul (tendsto_const_nhds (x := v))
  refine ⟨_,(h₁.add h₂).congr fun s => ?_⟩
  conv => rhs; rw [F.decomp (D.connection O S s (pt x))]
  rw [D.connection_tan O S s x,zero_smul,add_zero,smul_add,smul_smul,smul_smul]

lemma cometric_limit (x : Sph) :
    Tendsto (fun s => D.cometric O S s (pt x)) atTop (𝓝 (ContinuousLinearMap.id ℝ V3)) := by
  have hh := unscale (S.tensor x).value
  have hg := (correction.continuous.tendsto _).comp (hh.comp (D.tends_radius O (pt x)))
  rw [map_zero] at hg
  have he := hg.const_sub (ContinuousLinearMap.id ℝ V3)
  rw [sub_zero] at he
  exact he

lemma charge_limit_along (x : Sph) :
    ∃ c, Tendsto (fun s : ℝ => s^2 *
      Matter.charge (D.cometric O S s (pt x)) (D.connection O S s (pt x))) atTop (𝓝 c) := by
  obtain ⟨w,hw⟩ := D.connection_vector_limit O S x
  have hc : Continuous (fun p : End3 × V3 => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have ht := (hc.tendsto _).comp ((D.cometric_limit O S x).prodMk_nhds hw)
  refine ⟨_,(tendsto_dot ht hw).congr (fun s => ?_)⟩
  simp only [Function.comp_apply, Matter.charge, map_smul, smul_dotProduct,
    dotProduct_smul,smul_eq_mul]
  ring

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
