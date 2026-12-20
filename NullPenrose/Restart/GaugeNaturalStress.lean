module

public import NullPenrose.Restart.GaugeTransition

/-!
# The curvature and Maxwell stress transform as covariant two-tensors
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

lemma ric : Ric g p = pull (jacMat Φ p) (Ric g' (Φ p)) := by
  ext i j
  rw [pull_apply]
  trans ricci (pullMetric Φ g') (inv g) i j p
  · change ricci g (inv g) i j p = _
    simp only [ricci,riemann,← show Γ g = christoffel g (inv g) from rfl,
      pd_congr (h.gamma_eq _ _ _),(h.gamma_eq _ _ _).self_of_nhds]
  exact ricci_pull h.target h.smooth h.source.metricNear.diffInv h.left i j

lemma trace (A : Mat) :
    (inv g p * pull (jacMat Φ p) A).trace = (inv g' (Φ p) * A).trace := by
  rw [pull,← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,h.dual]

lemma square (hf : F p = pull (jacMat Φ p) (F' (Φ p))) :
    Gauge.square g F p = pull (jacMat Φ p) (Gauge.square g' F' (Φ p)) := by
  unfold Gauge.square pull
  rw [hf,pull,transpose_mul,transpose_mul,transpose_transpose,← h.dual]
  simp only [Matrix.mul_assoc]

lemma energy (hf : F p = pull (jacMat Φ p) (F' (Φ p))) :
    Gauge.energy g F p = pull (jacMat Φ p) (Gauge.energy g' F' (Φ p)) := by
  unfold Gauge.energy tr
  rw [h.square hf,h.trace,h.here]
  simp only [pull,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]

end Change
end Rechart

end NullPenrose.ShearedFit.RN.Pulse.Development
