module

public import NullPenrose.Uniformization.FGAdSComparison


/-!
# Recovering the initial affine speed from the Gaussian metric
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace AffineChart

variable {A : Data} {S : Source} {O : Observer}
    {P : ℝ → Cyl → Event} {q : Base → Endo} {F k : Base → V3} {T : ℝ → V3 → ℝ}

/-- The speed is extended from the derivative of the metric area density.
The auxiliary extension agrees on an open neighborhood of the initial cut. -/
theorem Metric.exists_speed (hq : Metric S q) : ∃ c, ContDiff ℝ 5 c ∧ Speed q c := by
  let d := fun p : X => Screen.det p.2 (tangentPart p.2 (S.angular p))
  have hd : ContDiff ℝ 6 d :=
    Screen.det_smooth contDiff_snd (smooth_tangentPart contDiff_snd S.angular_C6)
  have hp : ∀ p ∈ range wall, 0 < d p := by
    rintro _ ⟨x,rfl⟩
    exact S.metric_pos x (s := 0) le_rfl
  have hk : IsCompact (range wall) := isCompact_range (by unfold wall cut; fun_prop)
  obtain ⟨g,hg,hg₀,he⟩ := positive_near (k := 6) hk ⟨_,skyPt (0,0),rfl⟩ hd hp
  let r := fun p => Real.sqrt (Real.sqrt (g p))
  have hr : ContDiff ℝ 6 r :=
    (hg.sqrt (fun x => (hg₀ x).ne')).sqrt (fun x => (Real.sqrt_pos.mpr (hg₀ x)).ne')
  let c := fun x : V3 => dz r (0,x)
  have hc : ContDiff ℝ 5 c :=
    ((hr.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)
  refine ⟨c,hc,fun w => ?_⟩
  have hdw := hasDerivAt_radial_slice
    (hr.differentiable (by norm_num) (0,pt (skyPt w)))
  have hn : (fun s => Real.sqrt (Real.sqrt (level q w s))) =ᶠ[𝓝 (0:ℝ)]
      fun s => r (s,pt (skyPt w)) := by
    have hh : ContinuousAt (fun s => (s,pt (skyPt w))) (0:ℝ) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hh.eventually (he _ ⟨skyPt w,rfl⟩)] with s hs
    rw [← hq.radius]
    exact congrArg (fun t => Real.sqrt (Real.sqrt t)) hs.symm
  rw [← pt_skyPt w,hn.deriv_eq]
  exact hdw.deriv.symm

/-- Last-cut inequality with no rest-frame or speed assumptions. A smooth
extension of the physical speed is part of the conclusion, and determines
the radial metric at equality in rest coordinates. -/
theorem observed_boundary
    (hm : Conditions S.M A.nu) (hq : Metric S q)
    (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    let D := LastCut.chargeD A.L (LastCut.aspect A)
    let E := LastCut.chargeE A.L (LastCut.aspect A)
    let a := areaRadius q
    Integrable (fun w => Real.sqrt (level q w 0)) skyProb ∧ 0 < a ∧
    Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    ‖D‖ < E ∧ Real.sqrt (‖D‖^2 + mν A.nu a^2) ≤ E ∧
    (∃ c : V3 → ℝ, ContDiff ℝ 5 c ∧ Speed q c ∧
      (inner ℝ (WithLp.toLp 2 O.v : Fit.E3) D = -‖D‖ →
      Real.sinh O.t = ‖D‖ / mν A.nu a →
      (E = Real.sqrt (‖D‖^2 + mν A.nu a^2) ↔ Radial S.M A.nu a c))) ∧ Limit A S.M P := by
  obtain ⟨hi,ha,h₁,h₂,ht,hb,hr,hl⟩ := comparison_with_rigidity hm hq hF hw hj
  obtain ⟨c,hc,he⟩ := hq.exists_speed
  exact ⟨hi,ha,h₁,h₂,ht,hb,⟨c,hc,he,hr c (hc.of_le (by norm_num)) he⟩,hl⟩

end AffineChart
end GaussianEnd

end NullPenrose.Uniformization.FG
end
