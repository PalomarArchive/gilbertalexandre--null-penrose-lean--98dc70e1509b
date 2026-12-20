module

public import NullPenrose.Restart.GaugeNaturalSources

/-!
# Exterior differentiation and the reduced Einstein–Maxwell equations under pullback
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


lemma exterior_G (h : Regular g p) (ha : ∀ i, DifferentiableAt ℝ (fun z => a z i) p) :
    exterior a p = Gauge.G g a p - (Gauge.G g a p)ᵀ := by
  ext i j
  simp only [exterior_eq,pdA,Matrix.sub_apply,Matrix.transpose_apply,Matrix.of_apply,
    Gauge.G,grad,cov,pd_identify (ha _),fun k => gamma_symm h k j i]
  ring

namespace Change
variable (h : Change Φ g g' p)
include h

lemma form (ha : ∀ i, DifferentiableAt ℝ (fun z => a z i) p)
    (ha' : ∀ i, DifferentiableAt ℝ (fun z => a' z i) (Φ p))
    (he : a =ᶠ[𝓝 p] pullOne Φ a') :
    exterior a p = pull (jacMat Φ p) (exterior a' (Φ p)) := by
  rw [exterior_G h.source ha,exterior_G h.target ha',h.G_pull ha' he]
  simp only [pull,transpose_mul,transpose_transpose,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_assoc]

variable {C C' : Coord → Coord} {Y Y' : Coord → ℝ} {ν : ℝ}

lemma source_eq (hf : F p = pull (jacMat Φ p) (F' (Φ p)))
    (hc' : Two C' (Φ p)) (he : C =ᶠ[𝓝 p] pullOne Φ C') :
    Gauge.source g F ν (Gauge.G g C) p =
      pull (jacMat Φ p) (Gauge.source g' F' ν (Gauge.G g' C') (Φ p)) := by
  unfold Gauge.source
  rw [h.energy hf,h.G_pull (fun i => (hc' i).differentiableAt (by norm_num)) he,h.here]
  simp only [pull,transpose_mul,transpose_transpose,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_assoc]

theorem reduced (hf : C1 F' (Φ p)) (hf' : F =ᶠ[𝓝 p] pullMetric Φ F')
    (hc : Two C p) (hc' : Two C' (Φ p)) (he : C =ᶠ[𝓝 p] pullOne Φ C')
    (hy : DifferentiableAt ℝ Y p) (hy' : DifferentiableAt ℝ Y' (Φ p))
    (hu : Y =ᶠ[𝓝 p] Y' ∘ Φ) (hr : ReducedAt g' F' ν C' Y' (Φ p)) :
    ReducedAt g F ν C Y p := by
  constructor
  · have hs : Ric g p = Gauge.source g F ν (Gauge.G g C) p := by
      rw [h.ric,ric_source h.target hc' hr,h.source_eq (F' := F') hf'.self_of_nhds hc' he]
    intro i j
    rw [ricci_identify h.source,stress_energy h.source,cov_identify h.source hc,
      cov_identify h.source hc]
    change Ric g p i j = _
    rw [hs]
    simp only [Gauge.source,Matrix.add_apply,Matrix.smul_apply,Matrix.transpose_apply,smul_eq_mul]
    ring
  · intro i
    rw [h.current hf hf' i,pd_identify hy,pd_congr hu,Function.comp_def,
      pd_comp hy' (h.smooth.differentiableAt (by norm_num))]
    simp only [hr.maxwell,pd_identify hy',smul_eq_mul,mul_neg,sum_neg_distrib]

end Change
end Rechart

end NullPenrose.ShearedFit.RN.Pulse.Development
