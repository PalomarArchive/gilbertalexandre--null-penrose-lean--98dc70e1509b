module

public import NullPenrose.Uniformization.BondiScaledOrder

/-!
# Smooth profiles in inverse luminosity radius

A single smooth extension in the reciprocal radius controls every
finite number of differentiated and scale-invariant derivatives. The
same formulas give the leading terms of angular and radial derivatives.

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

open NullPenrose.ShearedFit
open scoped ContDiff

namespace Compact

open Asymptotics

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {F G : Base3 → Y}

structure Profile (n : ℕ) (F G : Base3 → Y) : Prop where
  smooth : ContDiff ℝ ∞ F
  regular : ContDiff ℝ ∞ G
  tail : ∀ᶠ r : ℝ in atTop, ∀ x : V3, F (r,x) = (r⁻¹)^n • G (r⁻¹,x)

namespace Profile
variable (h : Profile n F G)

def chart (z : Base3) : Base3 := (z.1⁻¹,z.2)

def chartD (z : Base3) : Base3 →L[ℝ] Base3 :=
  (-(z.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ V3).prod (ContinuousLinearMap.snd ℝ ℝ V3)

def ambient (n : ℕ) (G : Base3 → Y) (z : Base3) : Base3 →L[ℝ] Y :=
  (fderiv ℝ G z).comp (chartD z) -
    (ContinuousLinearMap.fst ℝ ℝ V3).smulRight (((n:ℝ)*z.1) • G z)

def radialPart (n : ℕ) (G : Base3 → Y) (z : Base3) :=
  fderiv ℝ G z (-z.1,0) - (n:ℝ) • G z

lemma limit_chart (x : V3) :
    Tendsto chart (skyEnd x) (𝓝 (0,x)) :=
  (tendsto_inv_atTop_zero.comp (radius_limit x)).prodMk_nhds (sky_limit x)

lemma chartD_smooth : ContDiff ℝ ∞ chartD := by
  refine contDiff_clm_apply_iff.mpr fun v => ?_
  exact (((contDiff_fst.pow 2).neg).smul contDiff_const).prodMk contDiff_const

include h

lemma asymptotic (x : V3) :
    Tendsto (fun z : Base3 => z.1 ^ n • F z) (skyEnd x) (𝓝 (G (0,x))) := by
  refine ((h.regular.continuous.tendsto _).comp (limit_chart x)).congr' ?_
  filter_upwards [(radius_limit x).eventually h.tail,
    (radius_limit x).eventually (eventually_gt_atTop 0)] with z hz hp
  rw [show F z = _ from hz z.2,smul_smul,← mul_pow,mul_inv_cancel₀ hp.ne',one_pow,one_smul]
  rfl

lemma atPoint (x : V3) :
    Tendsto (fun r : ℝ => r ^ n • F (r,x)) atTop (𝓝 (G (0,x))) :=
  (h.asymptotic x).comp (tendsto_id.prodMk tendsto_const_nhds)

lemma uniform : Uniform n F := by
  apply uniform_iff.mpr
  intro x
  refine ((h.asymptotic x).norm.isBigO_one ℝ).congr' ?_ EventuallyEq.rfl
  filter_upwards [(radius_limit x).eventually (eventually_gt_atTop 0)] with z hp
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]

lemma derivative : Profile n (fderiv ℝ F) (ambient n G) := by
  refine ⟨h.smooth.fderiv_right (by simp),?_,?_⟩
  · refine contDiff_clm_apply_iff.mpr fun v => ?_
    exact ((h.regular.fderiv_right (by simp)).clm_apply
      (chartD_smooth.clm_apply contDiff_const)).sub
        (contDiff_const.smul ((contDiff_const.mul contDiff_fst).smul h.regular))
  obtain ⟨R,hR⟩ := eventually_atTop.mp h.tail
  filter_upwards [eventually_gt_atTop R,eventually_gt_atTop 0] with r hr hp
  intro x
  have he : F =ᶠ[𝓝 (r,x)] (fun z => (z.1⁻¹)^n • G (chart z)) := by
    filter_upwards [(continuous_fst.tendsto (r,x)).eventually (lt_mem_nhds hr)] with y hy
    exact hR _ (le_of_lt hy) _
  have hi := (hasFDerivAt_inv hp.ne').comp (r,x) (hasFDerivAt_fst (𝕜 := ℝ))
  have hc : HasFDerivAt chart (chartD (r⁻¹,x)) (r,x) := by
    have hd := hi.prodMk (hasFDerivAt_snd (𝕜 := ℝ))
    convert hd using 1 <;> first | rfl | ext v <;> simp [chartD, inv_pow, mul_comm]
  have hd := (hi.pow n).smul
    (((h.regular.differentiable (by simp)) _).hasFDerivAt.comp (r,x) hc)
  rw [he.fderiv_eq]
  change fderiv ℝ ((fun z : Base3 => z.1⁻¹ ^ n) • (G ∘ chart)) (r,x) = _
  refine hd.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Function.comp_apply,
    ambient,chart,smul_sub,smul_smul,nsmul_eq_mul,smul_eq_mul]
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  rw [sub_eq_add_neg,← neg_smul]
  congr 2
  cases n <;> simp [pow_succ]
  ring

lemma derivative_r :
    Profile (n+1) (fun z => fderiv ℝ F z (1,0)) (radialPart n G) := by
  refine ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const,
    ((h.regular.fderiv_right (by simp)).clm_apply (contDiff_fst.neg.prodMk contDiff_const)).sub
      (contDiff_const.smul h.regular),?_⟩
  filter_upwards [h.derivative.tail] with r hr
  intro x
  rw [hr x,pow_succ, mul_smul]
  rw [smul_apply]
  congr 1
  have he : chartD (r⁻¹,x) (1,0) = r⁻¹ • (-r⁻¹,(0:V3)) := by
    ext v <;> simp [chartD,smul_eq_mul]
    ring
  simp only [ambient,sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.coe_fst',he,radialPart,
    smul_sub,map_smul,smul_smul,mul_comm (n:ℝ),one_mul]

lemma dilation : Profile n (radial F) (radialPart n G) := by
  refine ⟨contDiff_fst.smul h.derivative_r.smooth, h.derivative_r.regular, ?_⟩
  filter_upwards [h.derivative_r.tail,eventually_gt_atTop 0] with r hr hp
  intro x
  dsimp only [radial]
  rw [hr x,pow_succ',smul_smul,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

lemma scaled (k : ℕ) : ScaledOrder n k F := by
  induction k generalizing Y with
  | zero => exact ⟨h.smooth.continuous,h.uniform⟩
  | succ k ih => exact ⟨h.smooth.differentiable (by simp),h.uniform,
      ih h.derivative,ih h.dilation⟩

lemma derivative_limit (x : V3) :
    Tendsto (fun r : ℝ => r^(n+1) • fderiv ℝ F (r,x) (1,0)) atTop
      (𝓝 (- (n:ℝ) • G (0,x))) := by
  simpa [radialPart,show ((0:ℝ),(0:V3)) = (0:Base3) from rfl] using h.derivative_r.atPoint x

end Profile

lemma Profile.leading_smooth (h : Profile n F G) :
    ContDiff ℝ ∞ (fun x : V3 => G (0,x)) :=
  h.regular.comp (contDiff_const.prodMk contDiff_id)

lemma Profile.angular (h : Profile n F G) (x u : V3) :
    Tendsto (fun r : ℝ => r^n • fderiv ℝ F (r,x) (0,u)) atTop
      (𝓝 (fderiv ℝ (fun y : V3 => G (0,y)) x u)) := by
  have h₀ : HasFDerivAt (fun y : V3 => ((0:ℝ),y)) (ContinuousLinearMap.inr ℝ ℝ V3) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have he := ((h.regular.differentiable (by simp) (0,x)).hasFDerivAt.comp x h₀).fderiv
  have ha := ((ContinuousLinearMap.apply ℝ Y ((0:ℝ),u)).continuous.tendsto _).comp
    (h.derivative.atPoint x)
  change fderiv ℝ (fun y : V3 => G (0,y)) x = _ at he
  rw [he]
  simpa [Profile.ambient,Profile.chartD,Function.comp_def] using ha

end Compact

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
