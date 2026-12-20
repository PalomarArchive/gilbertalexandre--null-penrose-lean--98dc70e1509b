module

public import NullPenrose.Restart.GaugeNaturalStress

/-!
# The covariant derivative of a pulled back two-tensor
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart (Index Mat)
open Matrix Set Filter Topology Function Finset
open NullPenrose.Curvature
open Gauge
namespace Rechart
open scoped ContDiff


variable {g g' F F' : Coord → Mat} {p : Coord} {Φ a a' : Coord → Coord}


namespace Change
variable (h : Change Φ g g' p)
include h

lemma jac_diff : C1 (jacMat Φ) p :=
  fun i j => (contDiffAt_jacMat (m := 1) h.smooth (by norm_num) i j).differentiableAt (by norm_num)

lemma diff_pull (hf : C1 F' (Φ p)) (he : F =ᶠ[𝓝 p] pullMetric Φ F') : C1 F p := by
  have hd := h.smooth.differentiableAt (by norm_num)
  have hh := diff_mul (diff_mul (diff_transpose h.jac_diff)
    (differentiableAt_comp_entry hf hd)) h.jac_diff
  exact fun i j => (hh i j).congr_of_eventuallyEq (he.mono fun z hz =>
    congrArg (fun M : Mat => M i j) hz)

lemma second (i : Index) :
    dMat (jacMat Φ) i p = jacMat Φ p * connection g i p -
      pullConnHat Φ g' (inv g') i p * jacMat Φ p := by
  rw [h.conn,add_sub_cancel_left]; rfl

lemma D_pull (hf : C1 F' (Φ p)) (he : F =ᶠ[𝓝 p] pullMetric Φ F') (i : Index) :
    Gauge.D g F i p =
      pull (jacMat Φ p) (∑ k, jacMat Φ p k i • Gauge.D g' F' k (Φ p)) := by
  have hd := h.smooth.differentiableAt (by norm_num)
  have hh := differentiableAt_comp_entry hf hd
  have hs : (∑ k, jacMat Φ p k i • Gauge.D g' F' k (Φ p)) =
      (∑ k, jacMat Φ p k i • dMat F' k (Φ p)) -
      (pullConnHat Φ g' (inv g') i p)ᵀ * F' (Φ p) - F' (Φ p) * pullConnHat Φ g' (inv g') i p := by
    simp only [Gauge.D,pullConnHat,connection,smul_sub,Finset.sum_sub_distrib,transpose_sum,
      Matrix.transpose_smul,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  rw [hs,Gauge.D,dMat_congr he,he.self_of_nhds]
  unfold pullMetric pull
  rw [dMat_mul (diff_mul (diff_transpose h.jac_diff) hh) h.jac_diff,
    dMat_mul (diff_transpose h.jac_diff) hh,dMat_transpose,dMat_comp hf hd,h.second,
    transpose_sub,transpose_mul,transpose_mul]
  noncomm_ring

end Change
end Rechart

end NullPenrose.ShearedFit.RN.Pulse.Development
