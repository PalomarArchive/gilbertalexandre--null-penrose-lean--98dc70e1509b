module

public import NullPenrose.Restart.CornerStereoBackground
public import NullPenrose.Characteristic.ReducedGauge

/-!
# Gauge sources on the stereographic cover

Ambient covectors act on the differential of the chart. The chain rule gives
the required pullback of the wave source, while the Lorenz source transforms
as a scalar. Both identities hold on open overlap neighborhoods.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix

variable {i j k : Bool} {p : Spacetime}

open Pulse.Development
open RadialChart (Mat Index Event)


/-- A covector is evaluated on the chart tangent, not just composed
with the stereographic parametrization. -/
def covector (H : Event → Event →L[ℝ] ℝ) (i : Bool) (p : Spacetime) : Spacetime :=
  fun a => H (RadialChart.chart (pole i) p)
    (fderiv ℝ (RadialChart.chart (pole i)) p (Pi.single a 1))

def scalar (ψ : Event → ℝ) (i : Bool) : Spacetime → ℝ :=
  ψ ∘ RadialChart.chart (pole i)

theorem covector_smooth {H : Event → Event →L[ℝ] ℝ} {i : Bool}
    (hH : ContDiff ℝ ∞ (H ∘ RadialChart.chart (pole i))) :
    ContDiff ℝ ∞ (covector H i) := by
  apply contDiff_pi.mpr
  intro a
  exact hH.clm_apply (((RadialChart.chart_smooth _).fderiv_right (by simp)).clm_apply
    contDiff_const)

theorem covector_change (H : Event → Event →L[ℝ] ℝ) (h : p ∈ domain i j) :
    covector H i p = Rechart.pullOne (Φ i j) (covector H j) p := by
  ext a
  rw [Rechart.pullOne_apply]
  unfold covector
  rw [← d_event h (Pi.single a 1), same_event h,
    fderiv_single_eq_sum ((smooth h).differentiableAt (by simp))]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem scalar_change (ψ : Event → ℝ) (h : p ∈ domain i j) :
    scalar ψ i p = scalar ψ j (Φ i j p) := by
  simp only [scalar,Function.comp_apply,same_event h]

/-- A single pair of wave and Lorenz gauge sources represented in the
two charts. -/
structure Sources where
  h : Bool → Spacetime → Spacetime
  ψ : Bool → Spacetime → ℝ
  smooth_h : ∀ i, ContDiff ℝ ∞ (h i)
  smooth_ψ : ∀ i, ContDiff ℝ ∞ (ψ i)
  covariant : ∀ i j, ∀ p ∈ domain i j, h i p = Rechart.pullOne (Φ i j) (h j) p
  invariant : ∀ i j, ∀ p ∈ domain i j, ψ i p = ψ j (Φ i j p)

namespace Sources

def of_global {H : Event → Event →L[ℝ] ℝ} {ψ : Event → ℝ}
    (hH : ∀ i, ContDiff ℝ ∞ (H ∘ RadialChart.chart (pole i)))
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ ∘ RadialChart.chart (pole i))) : Sources where
  h := covector H
  ψ := scalar ψ
  smooth_h i := covector_smooth (hH i)
  smooth_ψ := hψ
  covariant _ _ _ h := covector_change H h
  invariant _ _ _ h := scalar_change ψ h

def smooth_global {H : Event → Event →L[ℝ] ℝ} {ψ : Event → ℝ}
    (hH : ContDiff ℝ ∞ H) (hψ : ContDiff ℝ ∞ ψ) : Sources :=
  of_global (H := H) (ψ := ψ)
    (fun _ => hH.comp (RadialChart.chart_smooth _))
    (fun _ => hψ.comp (RadialChart.chart_smooth _))

def data (S : Sources) (i : Bool) : GaugeData where
  D := RadialChart.christoffel background
  h := S.h i
  ψ := S.ψ i
  hD := connection_smooth
  hh := S.smooth_h i
  hψ := S.smooth_ψ i

theorem connection (S : Sources) (i : Bool) :
    (S.data i).D = RadialChart.christoffel background := rfl

theorem h_germ (S : Sources) (h : p ∈ domain i j) :
    (S.data i).h =ᶠ[𝓝 p] Rechart.pullOne (Φ i j) (S.data j).h :=
  ((domain_open _ _).eventually_mem h).mono (S.covariant i j)

theorem ψ_germ (S : Sources) (h : p ∈ domain i j) :
    (S.data i).ψ =ᶠ[𝓝 p] (S.data j).ψ ∘ Φ i j :=
  ((domain_open _ _).eventually_mem h).mono (S.invariant i j)

end Sources

end NullPenrose.Characteristic.Goursat.Chart.Stereo
