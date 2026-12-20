module

public import NullPenrose.Restart.ShortLegFrame

/-!
# The optical components of the normalized metric jet

Only the components of the differentiated metric with both tensor
slots tangent to the face enter the radial readings. Their change is
therefore given by the three elementary signs of the reversal.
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

open NullPenrose.Curvature (dMat hessMat pullDAt)

lemma coordinate_derivative {g : Coord → Mat} (hg : Gauge.SmoothAt g p) (r : Index) :
    pdM g p r = dMat g r p := by
  ext i j
  exact Gauge.pd_identify ((hg i j).differentiableAt (by simp)) r

lemma pull_entry {T dG : Index → Mat} (G : Mat) (r k l : Index)
    (hk : ∀ i, T r i k = 0) (hl : ∀ i, T r i l = 0) :
    pullDAt J G T dG r k l = sign r * sign k * sign l * dG r k l := by
  simp only [pullDAt,hk,hl,zero_mul,mul_zero,add_zero,Finset.sum_const_zero,zero_add]
  simp [J,diagonal_apply,ite_mul,mul_ite]
  ring

theorem derivative {χ : Coord → Coord} {g g' : Coord → Mat}
    (hg : Gauge.SmoothAt g p) (hg' : Gauge.SmoothAt g' (χ p))
    (hχ : ContDiffAt ℝ ∞ χ p) (hp : p 1 = 0)
    (he : ∀ᶠ z in 𝓝 p, z 1 = 0 → jacMat χ z = J)
    (h : g =ᶠ[𝓝 p] pullMetric χ g') (r : Index) (hk : k ≠ 1) (hl : l ≠ 1) :
    pdM g p r k l = sign r * sign k * sign l * pdM g' (χ p) r k l := by
  rw [coordinate_derivative hg,coordinate_derivative hg',
    NullPenrose.Curvature.dMat_congr h,
    NullPenrose.Curvature.dMat_pullMetric
      (fun i j => (hg' i j).differentiableAt (by simp)) (hχ.of_le (by simp)),
    Matrix.of_apply,he.self_of_nhds hp]
  exact pull_entry (g' (χ p)) r k l
    (fun m => mixed hχ hp he r m hk) (fun m => mixed hχ hp he r m hl)

variable {B : Coord → Mat} {G : MetricFamily} {A : PotentialFamily}
    {X : Bool → Coord → Coord} {ν b : ℝ} {O I : Set ℝ} {D : Set Plane}

variable (h : Normalized w (Data.reversed w a) ν b O I D G A X)

include h

theorem normalized_derivative (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (i : Bool) (hp : p ∈ LegStrip 1 0 O D)
    (r : Index) (hk : k ≠ 1) (hl : l ≠ 1) :
    pdM (G i) p r k l =
      sign r * sign k * sign l * pdM (Einstein.metric (w i)) (mirror a p) r k l := by
  have he := derivative (fun k l => (h.long.metric i k l).contDiffAt)
    (fun k l => (metric_smooth (hw i) k l).contDiffAt)
    (h.smooth i p hp) hp.1 (derivatives h hp i) (h.metric i p hp) r hk hl
  rwa [(frame h hp i).1] at he

theorem normalized_metric (i : Bool) (hp : p ∈ LegStrip 1 0 O D) :
    G i p = Rechart.pull J (Einstein.metric (w i) (mirror a p)) := by
  rw [(h.metric i p hp).self_of_nhds,pullMetric,(frame h hp i).1,(frame h hp i).2]
  rfl

theorem normalized_field (i : Bool) (hp : p ∈ LegStrip 1 0 O D) :
    exterior (A i) p = Rechart.pull J (exterior (Einstein.potential (w i)) (mirror a p)) := by
  rw [(h.maxwell i p hp).self_of_nhds,pullMetric,(frame h hp i).1,(frame h hp i).2]
  rfl

theorem normalized_zero (i : Bool) (hp : p ∈ LegStrip 1 0 O D)
    (hz : Einstein.potential (w i) (mirror a p) = 0) : A i p = 0 := by
  apply h.zero i p hp
  rwa [(frame h hp i).1]

end LongLeg.Reversal

end NullPenrose.ShearedFit.RN.Pulse.Development
