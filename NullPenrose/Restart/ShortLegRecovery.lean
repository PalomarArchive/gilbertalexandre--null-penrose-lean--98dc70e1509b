module

public import NullPenrose.Restart.ShortLegComparison
public import NullPenrose.Restart.CornerCollar

/-!
# First derivatives after the return to the old coordinates

The two affine signs cancel on every slot. This recovers the original
optical readings and Maxwell tensor in the new solution.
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

variable {G : MetricFamily} {A : PotentialFamily}
    {X : Bool → Coord → Coord} {ν b : ℝ} {O I : Set ℝ} {D : Set Plane}

variable (h : Normalized w (Data.reversed w a) ν b O I D G A X)

variable {c d V : ℝ} {u : Bool → Slice → Value}
    (C : Stereo.Collared h.long ν c d V u)
include h C

theorem member (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V) :
    fromChart p ∈ Crossing.collar c d V D := by
  refine ⟨show p 1 ∈ Ioo c d from ?_,hv,hp.2.2⟩
  rw [hp.1]
  exact ⟨C.negative,C.positive⟩

theorem match_at (i : Bool) (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V) :
    Match (G i) (Einstein.metric (u i)) (A i) (Einstein.potential (u i)) p := by
  simpa only [to_from] using C.match_jet i (member h C hp hv) hp.1

theorem smooth_leg (i : Bool) (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V) :
    ContDiffAt ℝ ∞ (u i) (fromChart p) :=
  C.smooth i _ ⟨(member h C hp hv).1,hv,mem_univ _⟩

theorem physical_leg (i : Bool) (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V) :
    Stereo.Global.Physical ν (u i) (fromChart p) :=
  C.physical i _ ⟨(member h C hp hv).1,hv,mem_univ _⟩

theorem match_metric (i : Bool) (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V) :
    Einstein.metric (reflect a (u i)) (mirror a p) = Einstein.metric (w i) (mirror a p) := by
  rw [reflected_metric,pull_apply,mirror_twice,(match_at h C i hp hv).1,
    normalized_metric h i hp,pull_twice]

theorem match_zero (i : Bool) (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V)
    (hz : Einstein.potential (w i) (mirror a p) = 0) :
    Einstein.potential (reflect a (u i)) (mirror a p) = 0 := by
  rw [reflected_potential,one_apply,mirror_twice,(match_at h C i hp hv).2.1,
    normalized_zero h i hp hz,mulVec_zero]

theorem match_field (i : Bool) (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V) :
    exterior (Einstein.potential (reflect a (u i))) (mirror a p) =
      exterior (Einstein.potential (w i)) (mirror a p) := by
  have hs := smooth_leg h C i hp hv
  have hx := physical_leg h C i hp hv
  have hr := field (a := a) (q := time a (fromChart p))
    (f := u i) (ν := ν) (by rwa [time_twice]) (by rwa [time_twice])
  have hf := C.electromagnetic i (member h C hp hv) hp.1
  rw [to_from] at hf
  rwa [time_twice,← mirror_time,to_from,hf,normalized_field h i hp,pull_twice] at hr

theorem match_derivative (hw : ∀ i, ContDiff ℝ ∞ (w i)) (i : Bool)
    (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V)
    (r : Index) (hk : k ≠ 1) (hl : l ≠ 1) :
    pdM (Einstein.metric (reflect a (u i))) (mirror a p) r k l =
      pdM (Einstein.metric (w i)) (mirror a p) r k l := by
  have hs := smooth_leg h C i hp hv
  have hm : Gauge.SmoothAt (Einstein.metric (u i)) (mirror a (mirror a p)) := by
    rw [mirror_twice,← to_from p]
    exact metric_smooth_at hs
  have ht : Gauge.SmoothAt (Einstein.metric (reflect a (u i))) (mirror a p) := by
    rw [← to_from (mirror a p)]
    apply metric_smooth_at
    apply smooth_at
    rwa [time_mirror,time_twice]
  have hp₁ : mirror a p 1 = 0 := by simp [mirror,hp.1]
  rw [derivative ht hm (smooth_mirror a).contDiffAt hp₁
      (Eventually.of_forall fun z _ => jac a z) (EventuallyEq.of_eq (reflected_metric a (u i)))
      r hk hl,mirror_twice,(match_at h C i hp hv).2.2.1,normalized_derivative h hw i hp r hk hl,
    ← mul_assoc,mul_mul_mul_comm,sign_sq,mul_mul_mul_comm,sign_sq,sign_sq]
  ring

/-- Optical and Maxwell readings on the reversed face in the original
orientation. The field equations of the new solution are used only on
its genuine two-sided collar. -/
theorem transfer_e1 {D₀ : Data} (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (i : Bool) (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V)
    (he : D₀.E1 i (Einstein.metric (w i)) (Einstein.potential (w i)) (mirror a p)) :
    D₀.E1 i (Einstein.metric (reflect a (u i))) (Einstein.potential (reflect a (u i)))
      (mirror a p) := by
  refine ⟨(match_metric h C i hp hv).trans he.metric,match_zero h C i hp hv he.potential,
    ?_,?_,?_,?_,(match_field h C i hp hv).trans he.field⟩
  · rw [match_derivative h C hw i hp hv 1 (by decide) (by decide),he.affine]
  · intro k hk
    rw [match_derivative h C hw i hp hv 1 (by decide) (mem_screen.mp hk).1]
    exact he.torsion k hk
  · intro k hk l hl
    rw [match_derivative h C hw i hp hv 0 (mem_screen.mp hk).1 (mem_screen.mp hl).1,
      match_metric h C i hp hv]
    exact he.outgoing k hk l hl
  intro k hk l hl
  rw [match_derivative h C hw i hp hv 1 (mem_screen.mp hk).1 (mem_screen.mp hl).1,
    match_metric h C i hp hv]
  exact he.incoming k hk l hl

end LongLeg.Reversal

end NullPenrose.ShearedFit.RN.Pulse.Development
