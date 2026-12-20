module

public import NullPenrose.Uniformization.GlobalCovering

/-!
# Smoothness at the missing pole

The reciprocal of the exterior holomorphic coordinate extends
holomorphically over zero. Its derivative there is the reciprocal
of the asymptotic coefficient and is nonzero.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Bornology Complex

def reciprocal (f : ℂ → ℂ) (w : ℂ) := if w = 0 then 0 else (f w⁻¹)⁻¹

@[simp] lemma reciprocal_zero (f : ℂ → ℂ) : reciprocal f 0 = 0 := by simp [reciprocal]

lemma reciprocal_at {w : ℂ} (hw : w ≠ 0) (f : ℂ → ℂ) :
    reciprocal f w = (f w⁻¹)⁻¹ := by simp [reciprocal,hw]

lemma reciprocal_deriv {f : ℂ → ℂ} {a : ℂ}
    (h : Tendsto (fun z => f z / z) (cobounded ℂ) (𝓝 a)) (ha : a ≠ 0) :
    HasDerivAt (reciprocal f) a⁻¹ 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((h.comp tendsto_inv₀_nhdsNE_zero).inv₀ ha).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [comp_apply,zero_add,reciprocal_zero,sub_zero,reciprocal_at hw,smul_eq_mul]
  rw [inv_div,div_eq_mul_inv]


theorem reciprocal_analytic {f : ℂ → ℂ} {a : ℂ}
    (h : Tendsto (fun z => f z / z) (cobounded ℂ) (𝓝 a)) (ha : a ≠ 0)
    (hf : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ f z) :
    AnalyticAt ℂ (reciprocal f) 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have he : ∀ᶠ z in cobounded ℂ, f z ≠ 0 := by
    filter_upwards [h.eventually_ne ha] with z hz
    exact fun h₀ => hz (by rw [h₀,zero_div])
  have hg : ∀ᶠ w in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ (reciprocal f) w := by
    filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually hf,
      tendsto_inv₀_nhdsNE_zero.eventually he,self_mem_nhdsWithin] with w h₁ h₂ hw
    have h₃ : DifferentiableAt ℂ Inv.inv w := differentiableAt_id.inv hw
    refine ((h₁.comp w h₃).inv h₂).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds (show w ≠ 0 from hw)] with z hz
    exact reciprocal_at hz f
  rw [eventually_nhdsWithin_iff] at hg
  filter_upwards [hg] with w hw
  by_cases h₀ : w = 0
  · rw [h₀]
    exact (reciprocal_deriv h ha).differentiableAt
  exact hw h₀

open CK.Chart (point point_unit)

def flip (x : V3) : V3 := ![x 0,-x 1,-x 2]

lemma flip_smooth : ContDiff ℝ ∞ flip := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [flip] <;> fun_prop

lemma flip_dot (x y : V3) : flip x ⬝ᵥ flip y = x ⬝ᵥ y := by
  simp only [dot3]
  simp [flip]

lemma flip_flip (x : V3) : flip (flip x) = x := by
  ext i; fin_cases i <;> simp [flip]

def northLabel (x : V3) := label (flip x)

lemma northLabel_other (z : ℂ) : northLabel (other z) = z := by
  change label (flip (flip (point z))) = z
  rw [flip_flip,label_point]

lemma northLabel_north : northLabel (pt north) = 0 := by
  rw [← other_zero,northLabel_other]

lemma other_northLabel {x : V3} (hx : x ⬝ᵥ x = 1) (ha : away (flip x)) :
    other (northLabel x) = x := by
  change flip (point (label (flip x))) = x
  rw [point_label ((flip_dot x x).trans hx) ha,flip_flip]

lemma north_away : away (flip (pt north)) := by
  rw [show pt north = ![0,0,1] from north_coe]
  norm_num [away,flip]

lemma northLabel_smooth : ContDiffAt ℝ ∞ northLabel (pt north) :=
  (label_smooth north_away).comp _ flip_smooth.contDiffAt

lemma reciprocal_linear {f : ℂ → ℂ} {a : ℂ}
    (h : Tendsto (fun z => f z / z) (cobounded ℂ) (𝓝 a)) (ha : a ≠ 0) (u : ℂ) :
    fderiv ℝ (reciprocal f) 0 u = u * a⁻¹ := by
  rw [((reciprocal_deriv h ha).hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

end

end NullPenrose.Uniformization.Global
