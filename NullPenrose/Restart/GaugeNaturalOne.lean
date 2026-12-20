module

public import NullPenrose.Restart.GaugeNaturalDerivative

/-!
# Covariant derivatives commute with pullback of one-forms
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

lemma grad_pull (ha : ∀ i, DifferentiableAt ℝ (fun z => a' z i) (Φ p))
    (he : a =ᶠ[𝓝 p] pullOne Φ a') (i : Index) :
    grad a p i = (dMat (jacMat Φ) i p)ᵀ *ᵥ a' (Φ p) +
      (jacMat Φ p)ᵀ *ᵥ ∑ k, jacMat Φ p k i • grad a' (Φ p) k := by
  have hd := h.smooth.differentiableAt (by norm_num)
  funext j
  unfold grad
  rw [pd_congr (show (fun z => a z j) =ᶠ[𝓝 p] (fun z =>
        ∑ k, jacMat Φ z k j * a' (Φ z) k) from
    he.mono fun z hz => congrFun hz j)]
  have dh (k : Index) : DifferentiableAt ℝ (fun z => a' (Φ z) k) p := (ha k).comp p hd
  rw [pd_sum univ (fun k _ => (h.jac_diff k j).fun_mul (dh k))]
  simp only [pd_mul (h.jac_diff _ _) (dh _),pd_comp (ha _) hd,
    Finset.sum_add_distrib,dMat,Matrix.of_apply,Pi.add_apply,Matrix.mulVec,dotProduct,
    transpose_apply,Finset.sum_apply,Pi.smul_apply]

omit h in
lemma pull_row (J A : Mat) (i : Index) :
    pull J A i = Jᵀ *ᵥ (∑ k, J k i • A k) := by
  funext j
  simp only [pull_apply,Matrix.mulVec,dotProduct,transpose_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit h in
lemma G_row (g : Coord → Mat) (a : Coord → Coord) (p : Coord) (i : Index) :
    Gauge.G g a p i = grad a p i - (connection g i p)ᵀ *ᵥ a p := rfl

lemma G_pull (ha : ∀ i, DifferentiableAt ℝ (fun z => a' z i) (Φ p))
    (he : a =ᶠ[𝓝 p] pullOne Φ a') :
    Gauge.G g a p = pull (jacMat Φ p) (Gauge.G g' a' (Φ p)) := by
  have hs (i : Index) : (∑ k, jacMat Φ p k i • Gauge.G g' a' (Φ p) k) =
      (∑ k, jacMat Φ p k i • grad a' (Φ p) k) -
      (pullConnHat Φ g' (inv g') i p)ᵀ *ᵥ a' (Φ p) := by
    simp only [G_row,smul_sub,Finset.sum_sub_distrib,pullConnHat,connection,transpose_sum,
      Matrix.transpose_smul,Matrix.sum_mulVec,Matrix.smul_mulVec]
  ext i j
  rw [G_row,h.grad_pull ha he,he.self_of_nhds,pull_row,hs,h.second,pullOne,transpose_sub,
    transpose_mul,transpose_mul,Matrix.sub_mulVec,Matrix.mulVec_sub,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

end Change
end Rechart

end NullPenrose.ShearedFit.RN.Pulse.Development
