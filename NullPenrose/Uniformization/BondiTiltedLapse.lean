module

public import NullPenrose.Uniformization.BondiCompleteEnergy

/-!
# Angular derivatives of the affine lapse and tilted radius

Commuting radial and angular differentiation in the interior avoids
extending the calibrated relation away from the round sky. Only tangent
derivatives use that relation.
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

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {k : WithTop ℕ∞} {s : ℝ} {y : V3}

lemma SectionAt.joint {F : ℝ → V3 → Y} (h : SectionAt k F (s,y)) (hs : 0 < s) :
    ContDiffAt ℝ k (fun z : Base3 => F z.1 z.2) (s,y) := by
  obtain ⟨f,hf,he⟩ := h
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [he, (continuous_fst.tendsto (s,y)).eventually (lt_mem_nhds hs)] with z hz hz'
  exact hz (le_of_lt hz')

lemma mixed_gradient {F : Base3 → Y} (h : ContDiffAt ℝ 2 F (s,y)) (u : V3) :
    HasDerivAt (fun t => fderiv ℝ (fun x => F (t,x)) y u)
      (fderiv ℝ (fun x => ShearedFit.radial F (s,x)) y u) s := by
  have hf := h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd := (radial_deriv (hf.differentiableAt one_ne_zero)).clm_apply
    (hasDerivAt_const s ((0,u) : Base3))
  rw [map_zero,add_zero] at hd
  have hr : DifferentiableAt ℝ (ShearedFit.radial F) (s,y) :=
    (hf.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  have he : fderiv ℝ (ShearedFit.radial F) (s,y) (0,u) =
      fderiv ℝ (fderiv ℝ F) (s,y) (1,0) (0,u) := by
    rw [show ShearedFit.radial F =
        (fun p => fderiv ℝ F p ((fun _ : Base3 => ((1,0) : Base3)) p)) from rfl,
      fderiv_clm_apply (hf.differentiableAt one_ne_zero)
        (differentiableAt_const ((1,0) : Base3))]
    simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
    exact h.isSymmSndFDerivAt (by simp) (0,u) (1,0)
  rw [fderiv_slice hr u,he]
  refine hd.congr_of_eventuallyEq ?_
  have hc : Continuous (fun t : ℝ => (t,y)) := continuous_id.prodMk continuous_const
  filter_upwards [(hc.tendsto s).eventually (h.eventually (by simp))] with t ht
  exact fderiv_slice (ht.differentiableAt (by norm_num)) u

namespace Gauge
variable (D : Gauge) (O : Observer)

lemma tilted_joint (hs : 0 < s) (y : V3) :
    ContDiffAt ℝ 2 (fun z : Base3 => D.tilted O z.1 z.2) (s,y) :=
  (D.tilted_section O hs.le y).joint hs

lemma scale_joint (hs : 0 < s) (y : V3) :
    ContDiffAt ℝ 2 (fun z : Base3 => D.scale O z.1 z.2) (s,y) :=
  (D.scale_section O hs.le y).joint hs

lemma logLapse_joint (hs : 0 < s) (y : V3) :
    ContDiffAt ℝ 2 (fun z : Base3 => D.logLapse z.1 z.2) (s,y) :=
  (D.logLapse_section hs.le y).joint hs

lemma tilted_gradient_deriv (hs : 0 < s) (y u : V3) :
    HasDerivAt (fun t => fderiv ℝ (D.tilted O t) y u)
      (fderiv ℝ (fun v => (D.scale O s v)⁻¹) y u) s := by
  let F : Base3 → ℝ := fun z => D.tilted O z.1 z.2
  have he : (fun x => ShearedFit.radial F (s,x)) = (fun v => (D.scale O s v)⁻¹) :=
    funext fun x =>
    (radial_deriv ((D.tilted_joint O hs x).differentiableAt (by norm_num))).unique
      (D.affine_speed O s x)
  rw [← he]
  exact mixed_gradient (D.tilted_joint O hs y) u

lemma log_gradient_deriv (S : Expansion) (hcal : D.Calibrated O S)
    (hs : 0 < s) (hy : y ⬝ᵥ y = 1) {u : V3} (hu : u ⬝ᵥ y = 0)
    (hκ : ContDiffAt ℝ 1 S.κ (D.tilted O s y,y)) :
    HasDerivAt (fun t => fderiv ℝ (fun v => log ((D.scale O t v)⁻¹)) y u)
      (fderiv ℝ (fun v => -(D.scale O s v)⁻¹ * S.κ (D.tilted O s v,v)) y u) s := by
  obtain ⟨x,rfl⟩ := point_of_unit hy
  let F : Base3 → ℝ := fun z => log ((D.scale O z.1 z.2)⁻¹)
  have hf (v : V3) : ContDiffAt ℝ 2 F (s,v) :=
    ((D.scale_joint O hs v).inv (D.scale_pos O s v).ne').log
      (inv_ne_zero (D.scale_pos O s v).ne')
  have he (z : Sph) :
      ShearedFit.radial F (s,pt z) = -(D.scale O s (pt z))⁻¹ *
        S.κ (D.tilted O s (pt z),pt z) := by
    have hn := (D.scale_pos O s (pt z)).ne'
    have hd := ((D.scale_derivative O S hcal hs (pt_dot_self z)).inv hn).log
      (inv_ne_zero hn)
    rw [(radial_deriv ((hf (pt z)).differentiableAt (by norm_num))).unique hd]
    simp only [Pi.inv_apply]
    field_simp
  have hr : DifferentiableAt ℝ (fun v => ShearedFit.radial F (s,v)) (pt x) := by
    have hd := (hf (pt x)).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hd' : DifferentiableAt ℝ (ShearedFit.radial F) (s,pt x) :=
      (hd.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
    exact hd'.comp (pt x) (g := ShearedFit.radial F) (f := fun v => (s,v))
      ((differentiableAt_const s).prodMk differentiableAt_id)
  have hg : DifferentiableAt ℝ (fun v => -(D.scale O s v)⁻¹ *
      S.κ (D.tilted O s v,v)) (pt x) := by
    have ht := ((D.tilted_section O hs.le (pt x)).slice hs.le).differentiableAt (by norm_num)
    have ha := ((D.scale_section O hs.le (pt x)).slice hs.le).differentiableAt (by norm_num)
    exact (ha.inv (D.scale_pos O s (pt x)).ne').neg.mul
      ((hκ.differentiableAt one_ne_zero).comp (pt x)
        (f := fun v => (D.tilted O s v,v)) (ht.prodMk differentiableAt_id))
  rw [← tangent_congr he hr hg hu]
  exact mixed_gradient (hf _) u

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
