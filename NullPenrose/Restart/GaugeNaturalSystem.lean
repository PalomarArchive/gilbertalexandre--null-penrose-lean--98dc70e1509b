module

public import NullPenrose.Restart.GaugeNaturalRegularity

/-!
# Local covariance of the reduced equations with their prescribed gauges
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

lemma nearby : ∀ᶠ z in 𝓝 p, Change Φ g g' z := by
  filter_upwards [h.source.eventually,h.smooth.continuousAt.eventually h.target.eventually,
    h.smooth.eventually (by simp),eventually_eventually_nhds.mpr h.metric] with z h₁ h₂ h₃ h₄
  exact ⟨h₃,h₁,h₂,h₄⟩

omit h in
lemma components (ha : ContDiffAt ℝ ∞ a p) :
    ∀ᶠ z in 𝓝 p, ∀ i, DifferentiableAt ℝ (fun t => a t i) z := by
  have ha₁ : ContDiffAt ℝ 1 a p := ha.of_le (by simp)
  exact (ha₁.eventually (by simp)).mono fun z hz i =>
    (contDiffAt_pi.mp hz i).differentiableAt (by simp)

theorem system {B B' : GaugeData} {ν : ℝ}
    (hs : ∀ᶠ z in 𝓝 p, Sources Φ B B' z)
    (hg : SmoothAt g p) (hg' : SmoothAt g' (Φ p))
    (hu : IsUnit (g p)) (hu' : IsUnit (g' (Φ p)))
    (ha : ContDiffAt ℝ ∞ a p) (ha' : ContDiffAt ℝ ∞ a' (Φ p))
    (he : a =ᶠ[𝓝 p] pullOne Φ a')
    (hr : ReducedAt g' (exterior a') ν (B'.C g') (B'.Υ g' a') (Φ p)) :
    ReducedAt g (exterior a) ν (B.C g) (B.Υ g a) p := by
  have hv := h.smooth.continuousAt.eventually (components ha')
  have hw := eventually_eventually_nhds.mpr he
  apply h.reduced (local_form ha') _ (local_wave B hg hu) (local_wave B' hg' hu') _
    (local_lorenz B hg hu ha) (local_lorenz B' hg' hu' ha') _ hr
  · filter_upwards [h.nearby,components ha,hv,hw] with z hz h₁ h₂ h₃
    exact hz.form h₁ h₂ h₃
  · filter_upwards [h.nearby,hs] with z hz hsz
    exact hz.wave hsz
  · filter_upwards [h.nearby,hs,components ha,hv,hw] with z hz hsz h₁ h₂ h₃
    exact hz.lorenz hsz h₁ h₂ h₃

end Change
end Rechart

end NullPenrose.ShearedFit.RN.Pulse.Development
