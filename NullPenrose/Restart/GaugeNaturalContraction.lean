module

public import NullPenrose.Restart.GaugeNaturalOne

/-!
# Pullback and contraction of a three-tensor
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


/-- The Jacobian acts on the first slot and on the two remaining slots. -/
def Third (J : Mat) (T T' : Index → Mat) : Prop :=
  ∀ i, T i = pull J (∑ k, J k i • T' k)

def rotate (T : Index → Mat) (i : Index) : Mat := Matrix.of fun j k => T j k i

lemma Third.rotate {J : Mat} {T T' : Index → Mat} (he : Third J T T') :
    Third J (rotate T) (rotate T') := by
  intro i
  ext j k
  simp only [Rechart.rotate,Matrix.of_apply,he j,pull_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

namespace Change
variable (h : Change Φ g g' p)
include h

lemma contract (A : Mat) :
    (∑ j, ∑ k, inv g p j k * pull (jacMat Φ p) A j k) =
      ∑ j, ∑ k, inv g' (Φ p) j k * A j k := by
  rw [← tr_apply h.source,← tr_apply h.target,h.trace]

lemma contract_last {T T' : Index → Mat} (ht : Third (jacMat Φ p) T T') (i : Index) :
    (∑ j, ∑ k, inv g p j k * T i j k) =
      ∑ l, jacMat Φ p l i * (∑ j, ∑ k, inv g' (Φ p) j k * T' l j k) := by
  rw [ht i,h.contract]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma contract_first {T T' : Index → Mat} (ht : Third (jacMat Φ p) T T') (i : Index) :
    (∑ j, ∑ k, inv g p j k * T j k i) =
      ∑ l, jacMat Φ p l i * (∑ j, ∑ k, inv g' (Φ p) j k * T' j k l) :=
  h.contract_last ht.rotate i

lemma current (hf : C1 F' (Φ p)) (he : F =ᶠ[𝓝 p] pullMetric Φ F') (i : Index) :
    current4 g F p i =
      ∑ k, jacMat Φ p k i * current4 g' F' (Φ p) k := by
  simp only [current_div h.source (h.diff_pull hf he),current_div h.target hf]
  exact h.contract_first (T := fun j => Gauge.D g F j p)
    (T' := fun j => Gauge.D g' F' j (Φ p)) (h.D_pull hf he) i

end Change
end Rechart

end NullPenrose.ShearedFit.RN.Pulse.Development
