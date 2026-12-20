module

public import NullPenrose.Restart.GaugeInvariant
public import NullPenrose.Restart.GaugeScalarWave

/-!
# Divergence of the electromagnetic stress in a general nondegenerate metric
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart (Index Mat)
open Matrix Set Filter Topology Function Finset
open NullPenrose.Curvature
namespace Gauge
open scoped ContDiff


variable {g F : Coord → Mat} {p : Coord}

theorem div_energy (h : Regular g p) (hf : C1 F p) (hF : ∀ᶠ z in 𝓝 p, (F z)ᵀ = -F z)
    (hc : ClosedAt F p) (j : Index) :
    div g (energy g F) j p = 2 * ∑ k, current4 g F p k * (inv g p * (F p)ᵀ) k j := by
  have ht := diff_tr h (diff_square h hf)
  have hu := (differentiableAt_const (1/4:ℝ)).fun_mul ht
  have hd := diff_smul h.metricNear.diff hu
  unfold energy
  rw [div_const (diff_sub (diff_square h hf) hd),div_sub (diff_square h hf) hd,
    div_metric h hu,pd_const_mul ht,derivative_invariant h hf hF hc,div_square h hf]
  simp only [current_div h hf]
  ring

theorem div_reduced (h : Regular g p) (hf : C1 F p) (hF : ∀ᶠ z in 𝓝 p, (F z)ᵀ = -F z)
    (hc : ClosedAt F p) {Υ : Coord → ℝ} (hΥ : DifferentiableAt ℝ Υ p)
    (he : ∀ i, current4 g F p i = -RadialChart.pd i Υ p) (j : Index) :
    div g (energy g F) j p = -2 * ∑ k, pd k Υ p * (inv g p * (F p)ᵀ) k j := by
  rw [div_energy h hf hF hc]
  simp only [he,pd_identify hΥ,neg_mul,Finset.sum_neg_distrib,mul_neg]

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
