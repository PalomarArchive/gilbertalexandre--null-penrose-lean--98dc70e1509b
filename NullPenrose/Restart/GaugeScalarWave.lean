module

public import NullPenrose.Restart.GaugeGradient

/-!
# Propagation equation for the Maxwell gauge error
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

variable {Υ : Coord → ℝ}

lemma current_dens (h : Regular g p) (hf : C1 F p) (hF : (F p)ᵀ = -F p)
    (hΥ : DifferentiableAt ℝ Υ p)
    (he : ∀ j, current4 g F p j = -RadialChart.pd j Υ p) (i : Index) :
    (∑ a, δ g a (fun y => up g F y a i) p) = -(∑ j, inv g p i j * pd j Υ p) := by
  rw [current_up h hf hF]
  simp only [← current_div h hf,he,pd_identify hΥ,mul_neg,Finset.sum_neg_distrib]

/-- Vanishing second divergence of the Maxwell field gives the scalar wave
equation independently of the Einstein equations and of the closedness of F. -/
theorem scalar_wave (h : Regular g p) (hf : Ctwo F p) (hF : ∀ᶠ z in 𝓝 p, (F z)ᵀ = -F z)
    (hΥ : ContDiffAt ℝ 2 Υ p)
    (he : ∀ᶠ z in 𝓝 p, ∀ j, current4 g F z j = -RadialChart.pd j Υ z) :
    wave g Υ p = ∑ j, drift g p j * pd j Υ p := by
  have hdf : ∀ᶠ z in 𝓝 p, C1 F z := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact ((hf i j).eventually (by simp)).mono fun _ hu => hu.differentiableAt (by norm_num)
  have hr : ∀ᶠ z in 𝓝 p, (up g F z)ᵀ = -up g F z := by
    filter_upwards [h.eventually,hF] with z hz hk using up_alt hz hk
  have hc (i : Index) : (fun z => ∑ a, δ g a (fun y => up g F y a i) z) =ᶠ[𝓝 p]
      fun z => -(∑ j, inv g z i j * pd j Υ z) := by
    filter_upwards [h.eventually,hdf,hF,hΥ.eventually (by simp),he] with z hz hd hk hU hE
    exact current_dens hz hd hk (hU.differentiableAt (by norm_num)) hE i
  have hu (i : Index) : DifferentiableAt ℝ (fun z => ∑ j, inv g z i j * pd j Υ z) p :=
    DifferentiableAt.fun_sum fun j _ => (h.metricNear.diffInv i j).fun_mul
      ((contDiffAt_pd (m := 1) hΥ (by norm_num) j).differentiableAt (by norm_num))
  have hh := double_δ h (up_two h hf) hr
  simp only [δ_congr (hc _),δ_neg g (hu _),Finset.sum_neg_distrib,δ_gradient h hΥ] at hh
  linarith only [hh]

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
