module

public import NullPenrose.Uniformization.BondiJointBounds

/-!
# An angular retraction for differentiated limits

Only the tangent derivatives at a unit direction enter the pressure.
Compose the metric coefficients with a smooth map equal to radial
projection near the sky. This supplies ambient first derivatives with
joint limits without prescribing the unused transverse derivative of
an extension of the metric.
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
open scoped ContDiff
open NullPenrose.Potential.Schauder

def retract (y : V3) := (Real.sqrt (Fid (y ⬝ᵥ y)))⁻¹ • y

lemma smooth_retract {k : ℕ∞} : ContDiff ℝ k retract := by
  have hf : ContDiff ℝ k Fid := smooth_Fid
  have hg : ContDiff ℝ k (fun y : V3 => Fid (y ⬝ᵥ y)) :=
    hf.comp (contDiff_dot contDiff_id contDiff_id)
  exact ((hg.sqrt (fun _ => (Fid_pos _).ne')).inv
    (fun _ => (sqrt_pos.mpr (Fid_pos _)).ne')).smul contDiff_id

lemma retract_near (x : Sph) : retract =ᶠ[𝓝 (pt x)] CK.radial := by
  have hx : lift (pt x) ≠ 0 := sph_ne_zero x
  have hh : Continuous (fun y : V3 => y ⬝ᵥ y) := continuous_id.dotProduct continuous_id
  have ht : (1:ℝ) / 2 < pt x ⬝ᵥ pt x := by rw [pt_dot_self]; norm_num
  filter_upwards [radial_near hx,(hh.tendsto (pt x)).eventually (eventually_gt_nhds ht)]
    with y hy hy'
  rw [retract,Fid_eq hy'.le,hy,Function.comp_apply,Function.comp_apply,nrmE,
    map_smul,ofLpL_lift]
  congr 2
  rw [← Real.sqrt_sq (norm_nonneg (lift y)), ← real_inner_self_eq_norm_sq]
  rfl

lemma retract_pt (x : Sph) : retract (pt x) = pt x :=
  (retract_near x).self_of_nhds.trans (radial_pt x)

lemma retract_derivative (x : Sph) : fderiv ℝ retract (pt x) = project (pt x) :=
  (retract_near x).fderiv_eq.trans (fderiv_radial_pt x)

def retractSky (z : Base3) := (z.1,retract z.2)

lemma retractSky_smooth {k : ℕ∞} : ContDiff ℝ k retractSky :=
  contDiff_fst.prodMk (smooth_retract.comp contDiff_snd)

def retraction (x : V3) : Base3 →L[ℝ] Base3 :=
  (ContinuousLinearMap.fst ℝ ℝ V3).prod
    ((fderiv ℝ retract x).comp (ContinuousLinearMap.snd ℝ ℝ V3))

lemma smooth_retraction (k : ℕ) : ContDiff ℝ k retraction := by
  have hi : ContDiff ℝ (k+1) retract := by simpa using smooth_retract (k := k+1)
  exact contDiff_clm_apply_iff.mpr fun _ =>
    contDiff_const.prodMk ((hi.fderiv_right le_rfl).clm_apply contDiff_const)

lemma retraction_eq (z : Base3) : fderiv ℝ retractSky z = retraction z.2 := by
  have hd := (smooth_retract (k := 1)).differentiable (by simp) z.2
  exact (hasFDerivAt_fst.prodMk (hd.hasFDerivAt.comp z hasFDerivAt_snd)).fderiv

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n k : ℕ} {F : Base3 → Y}

lemma chain (h : Differentiable ℝ F) :
    fderiv ℝ (F ∘ retractSky) = fun z =>
      (fderiv ℝ F (retractSky z)).comp (retraction z.2) := by
  funext z
  rw [fderiv_comp _ (h _) ((retractSky_smooth (k := 1)).differentiable (by simp) _),
    retraction_eq]

lemma radial_chain (h : Differentiable ℝ F) :
    radial (F ∘ retractSky) = radial F ∘ retractSky := by
  funext z
  rw [radial,chain h,ContinuousLinearMap.comp_apply,Function.comp_apply,radial]
  have he : retraction z.2 (1,0) = (1,0) := by
    change ((1:ℝ),fderiv ℝ retract z.2 0) = _
    rw [map_zero]
  rw [he]
  rfl

lemma ScaledOrder.retracted (h : ScaledOrder n k F) : ScaledOrder n k (F ∘ retractSky) := by
  induction k generalizing Y with
  | zero =>
    refine ⟨h.continuous.comp (retractSky_smooth (k := 1)).continuous,?_⟩
    intro x
    obtain ⟨U,hU,C,hC,R,hR,hb⟩ := h.value (Affine.retract x)
    exact ⟨_,(smooth_retract (k := 1)).continuous.continuousAt.preimage_mem_nhds hU,
      C,hC,R,hR,fun y hy => hb _ hy⟩
  | succ k ih =>
    have hd := (retractSky_smooth (k := 1)).differentiable (by simp)
    refine ⟨h.diff.comp hd,(ih h.lower).value,?_,?_⟩
    · rw [chain h.diff]
      exact (ih h.ambient).bilinear (ScaledOrder.fixed (smooth_retraction k))
        (ContinuousLinearMap.compL ℝ Base3 Base3 Y)
    rw [radial_chain h.diff]
    exact ih h.dilation

lemma angle_chain {x : Sph} (hf : Differentiable ℝ F) (r : ℝ) (u : V3) :
    fderiv ℝ (F ∘ retractSky) (r,pt x) (0,u) =
      fderiv ℝ F (r,pt x) (0,project (pt x) u) := by
  rw [chain hf,ContinuousLinearMap.comp_apply]
  simp only [retractSky,retract_pt,retraction,retract_derivative,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply]
  rfl

lemma angular_joint {H : V3 → Y} {x : Sph} (h : FirstOrder F H (pt x))
    (hf : ScaledOrder 0 2 F) :
    FirstJet (F ∘ retractSky) (H ∘ retract) (pt x) := by
  have hg := (smooth_retract (k := 1)).differentiable (by simp) (pt x)
  have hh : DifferentiableAt ℝ H (retract (pt x)) := by
    rw [retract_pt]
    exact h.limit_regular
  have hv := hf.retracted
  refine ⟨Eventually.of_forall hv.diff,hh.comp _ hg, hv.lower.joint ?_,?_,hv.dilation.joint ?_⟩
  · simpa only [Function.comp_apply,retractSky,retract_pt] using h.value
  · apply tendsto_linear
    intro u
    let v := project (pt x) u
    have ht : v ⬝ᵥ pt x = 0 := (dotProduct_comm _ _).trans (project_tan x u)
    have hb := hv.ambient.linear (ContinuousLinearMap.apply ℝ Y ((0:ℝ),u))
    refine hb.joint ?_
    change Tendsto (fun r : ℝ => fderiv ℝ (F ∘ retractSky) (r,pt x) (0,u)) atTop
      (𝓝 (fderiv ℝ (H ∘ retract) (pt x) u))
    simp only [angle_chain hf.diff, fderiv_comp _ hh hg,ContinuousLinearMap.comp_apply,
      retract_derivative,retract_pt]
    exact h.angular _ ht
  rw [radial_chain hf.diff]
  simpa only [Function.comp_apply,retractSky,retract_pt,radial] using h.radial

lemma FirstJet.ordinary {H : V3 → Y} {x : V3} (h : FirstJet F H x) : FirstOrder F H x := by
  have ht : Tendsto (fun r : ℝ => (r,x)) atTop (skyEnd x) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine ⟨ht.eventually h.regular,h.limit_regular,h.value.comp ht,fun u _ => ?_,h.radial.comp ht⟩
  have he : Continuous (fun L : V3 →L[ℝ] Y => L u) := continuous_id.clm_apply continuous_const
  exact (he.tendsto _).comp (h.angular.comp ht)

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
