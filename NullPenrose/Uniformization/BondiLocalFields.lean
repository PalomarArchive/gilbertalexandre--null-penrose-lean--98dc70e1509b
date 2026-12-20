module

public import NullPenrose.Uniformization.BondiLocalSection

/-!
# Smooth graph fields up to the initial cut

The affine pressure and matter sources are continuous because they
are differential operators of order at most two in the graph
function. The normal connection takes one angular derivative.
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

structure RegularFields (S : Expansion) (T : Radiation) : Prop where
  metric : ContDiff ℝ 4 S.A
  connection : ContDiff ℝ 1 S.w
  nonaffine : ContDiff ℝ 1 S.κ
  pressure : Continuous S.p
  outgoing : Continuous T.j
  incoming : Continuous T.e
  mixed : Continuous T.J

lemma projection {k : WithTop ℕ∞} : ContDiff ℝ k project := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  simp only [project_apply]
  exact contDiff_const.sub ((contDiff_dot contDiff_id contDiff_const).smul
    contDiff_id)

lemma reciprocal_smooth {k : WithTop ℕ∞} : ContDiff ℝ k reciprocal :=
  contDiff_const.sub correction.contDiff

lemma drift (O : Observer) : ContDiff ℝ 1 O.b := (Boost.drift_C2 _ _).of_le (by norm_num)

namespace Gauge

variable (D : Gauge) (O : Observer) {S : Expansion} {T : Radiation}
variable {s : ℝ} (hs : 0 ≤ s) (x : V3)
include hs

lemma polar : SectionAt 2 (fun t y => (D.tilted O t y,y)) (s,x) :=
  (D.tilted_section O hs x).prod SectionAt.point

lemma slope : SectionAt 1 (logSlope O D.R) (s,x) :=
  (SectionAt.spatial (drift O)).neg.add
    ((((D.radius_section hs x).inv hs (D.radius_positive hs x).ne').of_le
      (by norm_num)).smul ((D.radius_section hs x).gradient (by norm_num)))

variable (h : RegularFields S T)
include h

lemma metric_section : SectionAt 2 (follows O D.R S.A) (s,x) :=
  (D.polar O hs x).comp (h.metric.of_le (by norm_num))

lemma screen_section : SectionAt 2 (D.screen O S) (s,x) :=
  (D.tilted_section O hs x).sq.smul
    ((SectionAt.spatial projection).add (D.metric_section O hs x h))

lemma dual_section : SectionAt 2 (D.cometric O S) (s,x) :=
  (D.metric_section O hs x h).comp reciprocal_smooth

lemma graphFlux_section : SectionAt 1 (Affine.flux O S D.R) (s,x) :=
  ((D.dual_section O hs x h).of_le (by norm_num)).clm (D.slope O hs x)

lemma lapse_section : SectionAt 1 (follows O D.R S.κ) (s,x) :=
  ((D.polar O hs x).of_le (by norm_num)).comp h.nonaffine

lemma connection_data : SectionAt 1 (follows O D.R S.w) (s,x) :=
  ((D.polar O hs x).of_le (by norm_num)).comp h.connection

lemma graph_section : SectionAt 0 (graphPressure O S D.R) (s,x) := by
  have hp := ((D.polar O hs x).of_le (show (0:WithTop ℕ∞) ≤ 2 by norm_num)).comp
    (contDiff_zero.mpr h.pressure)
  have hF := D.graphFlux_section O hs x h
  have hr := (D.tilted_section O hs x).of_le (show (0:WithTop ℕ∞) ≤ 2 by norm_num)
  have hn := (D.tilted_positive O hs x).ne'
  have hw := (SectionAt.const 2).mul ((D.connection_data O hs x h).dot hF)
  have hκ := (D.lapse_section O hs x h).mul ((D.slope O hs x).dot hF)
  exact ((hp.add (hF.divergence.div hr hs hn)).add
    ((hw.of_le (by norm_num)).div hr hs hn)).add (hκ.of_le (by norm_num))

lemma pressure_section : SectionAt 0 (Bundle.pressure O S D.rays) (s,x) := by
  refine (((D.scale_section O hs x).of_le (by norm_num)).mul
    (D.graph_section O hs x h)).congr ?_
  intro t ht y
  rw [Bundle.pressure,scale,R]
  ring

lemma shear_section :
    SectionAt 1 (fun t y => S.σ (D.tilted O t y) y) (s,x) := by
  have hA : ContDiff ℝ 1 (fun z => fderiv ℝ S.A z (1,0)) :=
    (h.metric.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 4)).clm_apply contDiff_const
  have hf : ContDiff ℝ 1 (fun z => optical (S.A z) (fderiv ℝ S.A z (1,0))) :=
    (contDiff_const (c := (1/2:ℝ))).smul
      ((reciprocal_smooth.comp (h.metric.of_le (by norm_num))).clm_comp hA)
  exact ((D.polar O hs x).of_le (by norm_num)).comp hf

lemma connection_section : SectionAt 1 (D.connection O S) (s,x) := by
  have hr := (D.tilted_section O hs x).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hd := hr.smul (D.slope O hs x)
  have hB := ((hr.inv hs (D.tilted_positive O hs x).ne').smul
    (SectionAt.const (ContinuousLinearMap.id ℝ V3))).add (D.shear_section O hs x h)
  have hb := (hB.comp (ShearedFit.Tensor.smooth_dual contDiff_id)).clm hd
  have hℓ := (D.logLapse_section hs x).gradient (by norm_num)
  exact (SectionAt.spatial projection).clm
    (((((D.connection_data O hs x h).add ((D.lapse_section O hs x h).smul hd)).sub hb).sub
      (SectionAt.spatial (drift O))).sub hℓ)

lemma vector_section : SectionAt 1 (D.vector O S) (s,x) :=
  ((D.dual_section O hs x h).of_le (by norm_num)).clm (D.connection_section O hs x h)

lemma vector_smooth : ContDiff ℝ 1 (D.vector O S s) :=
  contDiff_iff_contDiffAt.mpr fun y => SectionAt.slice hs (D.vector_section O hs y h)

lemma incoming_section : SectionAt 0 (D.incoming O S T) (s,x) := by
  have hb := (D.slope O hs x).of_le (show (0:WithTop ℕ∞) ≤ 1 by norm_num)
  have hw := ((D.dual_section O hs x h).of_le (show (0:WithTop ℕ∞) ≤ 2 by norm_num)).clm hb
  have hp := (D.polar O hs x).of_le (show (0:WithTop ℕ∞) ≤ 2 by norm_num)
  have hr := (D.tilted_section O hs x).of_le (show (0:WithTop ℕ∞) ≤ 2 by norm_num)
  have hj := hp.comp (contDiff_zero.mpr h.outgoing)
  have he := hp.comp (contDiff_zero.mpr h.incoming)
  have hJ := hp.comp (contDiff_zero.mpr h.mixed)
  exact (he.add ((hw.dot hJ).div hr hs (D.tilted_positive O hs x).ne')).add
    (hj.mul (hw.dot hb))

lemma density_section : SectionAt 0
    (fun t y => D.tilted O t y ^ 2 * Bundle.pressure O S D.rays t y) (s,x) :=
  ((D.tilted_section O hs x).sq.of_le (by norm_num)).mul (D.pressure_section O hs x h)

lemma cost_section : SectionAt 0 (fun t y =>
    (D.vector O S t y ⬝ᵥ D.connection O S t y) +
      D.tilted O t y ^ 2 * D.incoming O S T t y) (s,x) :=
  (((D.vector_section O hs x h).dot (D.connection_section O hs x h)).of_le
    (by norm_num)).add (((D.tilted_section O hs x).sq.of_le (by norm_num)).mul
      (D.incoming_section O hs x h))

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
