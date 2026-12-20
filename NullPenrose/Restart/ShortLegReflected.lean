module

public import NullPenrose.Restart.ShortLegReflection

/-!
# Returning a solution to the original affine coordinates

The simultaneous reversal preserves the field and potential overlap
laws and pulls back the unreduced Einstein–Maxwell equations, including
the physical signature.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open Filter Topology Set Metric
open scoped ContDiff

open RadialChart Matrix Function
open GaugeData.Leg
open NullPenrose.Characteristic.Goursat.Chart
open Stereo

variable {i j : Bool} {p : Coord}

open NullPenrose.Characteristic.Goursat
open Einstein
open Transverse (slab)
open Stereo.Global
open Crossing.Upper
open scoped Matrix.Norms.Operator

open NullPenrose.Curvature (jacMat pullMetric)

namespace LongLeg.Reversal

variable {w : Bool → Slice → Value} {a W H : ℝ} {q : Slice} {k l : Index}

variable {f : Slice → Value} {ν : ℝ}

def reflect (a : ℝ) (f : Slice → Value) (q : Slice) : Value := packed J (f (time a q))

theorem reflected_metric (a : ℝ) (f : Slice → Value) :
    Einstein.metric (reflect a f) = pullMetric (mirror a) (Einstein.metric f) := by
  funext p
  rw [Einstein.metric,reflect,metric_packed,pull_apply,Einstein.metric,time_mirror]

theorem reflected_potential (a : ℝ) (f : Slice → Value) :
    Einstein.potential (reflect a f) = Rechart.pullOne (mirror a) (Einstein.potential f) := by
  funext p
  rw [Einstein.potential,reflect,potential_packed,one_apply,Einstein.potential,time_mirror]

theorem coherent (hw : Coherent w) (a : ℝ) :
    Coherent (fun i => reflect a (w i)) := by
  intro i j q h
  have hp := (Stereo.Global.domain_mk i j q).mpr h
  have ht : (time a q).2.2 ∈ Stereo.Global.overlap i j := h
  simp only [reflect,Characteristic.Quasilinear.Wave.transfer,hw i j (time a q) ht,
    action,packed_mul,← mirror_time,jac_change hp,jac_commute hp,time_commute]

theorem smooth_at (h : ContDiffAt ℝ ∞ f (time a q)) :
    ContDiffAt ℝ ∞ (reflect a f) q :=
  (packed J).contDiff.contDiffAt.comp q (h.comp q (smooth_time a).contDiffAt)

theorem geometric_change (h : ContDiffAt ℝ ∞ f (time a q))
    (hp : Stereo.Global.Physical ν f (time a q)) :
    Rechart.Change (mirror a) (Einstein.metric (reflect a f)) (Einstein.metric f)
      (toChart q) := by
  have ha := hp.equations.nonsingular
  have hb : IsUnit (Einstein.metric (reflect a f) (toChart q)) := by
    rw [reflected_metric,pull_apply,mirror_time,Rechart.pull]
    exact (((Matrix.isUnit_transpose _).mpr unit).mul ha).mul unit
  refine ⟨(smooth_mirror a).contDiffAt.of_le (by simp),?_,?_,
    EventuallyEq.of_eq (reflected_metric a f)⟩
  · exact Gauge.regular_at (metric_smooth_at (smooth_at h))
      (Eventually.of_forall (fun _ => metric_symm _)) hb
  rw [mirror_time]
  exact Gauge.regular_at (metric_smooth_at h) (Eventually.of_forall (fun _ => metric_symm _)) ha

theorem physical (h : ContDiffAt ℝ ∞ f (time a q))
    (hp : Stereo.Global.Physical ν f (time a q)) :
    Stereo.Global.Physical ν (reflect a f) q := by
  have hc := geometric_change h hp
  refine ⟨hc.lorentzian (by rw [mirror_time];exact hp.signature),?_⟩
  exact hc.physical (a' := Einstein.potential f) (potential_smooth_at (smooth_at h))
    (by rw [mirror_time];exact potential_smooth_at h)
    (EventuallyEq.of_eq (reflected_potential a f)) (by rw [mirror_time];exact hp.equations)

theorem field (h : ContDiffAt ℝ ∞ f (time a q))
    (hp : Stereo.Global.Physical ν f (time a q)) :
    exterior (Einstein.potential (reflect a f)) (toChart q) =
      Rechart.pull J (exterior (Einstein.potential f) (toChart (time a q))) := by
  have hc := geometric_change h hp
  have he := (hc.form_germ (a' := Einstein.potential f) (potential_smooth_at (smooth_at h))
    (by rw [mirror_time];exact potential_smooth_at h)
    (EventuallyEq.of_eq (reflected_potential a f))).self_of_nhds
  rwa [pull_apply,mirror_time] at he

end LongLeg.Reversal

end NullPenrose.ShearedFit.RN.Pulse.Development
