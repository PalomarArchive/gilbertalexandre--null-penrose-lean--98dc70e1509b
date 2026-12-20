module

public import NullPenrose.Restart.GaugeStereoSmooth

/-!
# Covariance of the reduced Einstein–Maxwell wave operator on the angular overlap
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Function Matrix
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat)
open Quasilinear.Wave Einstein

variable {i j k : Bool} {q : Slice} {p : Spacetime} {u : Slice → Value}

lemma Sources.pull (S : Sources) (hp : p ∈ Stereo.domain i j) :
    ∀ᶠ z in 𝓝 p, Rechart.Sources (Φ i j) (S.data i) (S.data j) z := by
  filter_upwards [(Stereo.domain_open i j).eventually_mem hp] with z hz
  exact ⟨⟨background,background,change hz,rfl,rfl⟩,S.covariant i j z hz,S.invariant i j z hz⟩

/-- A solution in the second patch satisfies the first patch's equation after
pulling back the metric, potential and gauge sources. -/
theorem Sources.equation_covariant (S : Sources) (ν U V : ℝ) :
    cover.Covariant (fun i => formula (S.data i) ν) action U V := by
  intro i j q hq w hw hdom he
  have hx := (domain_mk i j q).mpr hq.2.2
  let u := transfer (cover.change i j) (action i j) w
  have hu : ContDiffAt ℝ ∞ u q := transferred_smooth hq.2.2 hw
  have h₁ := (metric_unit w (cover.change i j q)).mp hdom
  have h₂ : IsUnit (metric u (toChart q)) := transferred_unit hq.2.2 h₁
  refine ⟨hu,(metric_unit u q).mpr h₂,(system_iff_at _ _ hu h₂).mp ?_⟩
  have hm := metric_smooth_at hu
  have hmw := metric_smooth_at hw
  have hsym (v : Slice → Value) (x : Coord) : (metric v x)ᵀ = metric v x :=
    metric_symm _
  have hc : Rechart.Change (Φ i j) (metric u) (metric w) (toChart q) := by
    refine ⟨(change hx).smooth,Gauge.regular_at hm (Eventually.of_forall (hsym _)) h₂,?_,?_⟩
    · rw [change_mk]
      exact Gauge.regular_at hmw (Eventually.of_forall (hsym _)) h₁
    · exact EventuallyEq.of_eq (metric_transfer _ _ _)
  apply hc.system (B' := S.data j) (a' := potential w) (S.pull hx) hm _ h₂ _
    (potential_smooth_at hu) _ (EventuallyEq.of_eq (potential_transfer _ _ _))
  all_goals rw [change_mk]
  all_goals first | exact hmw | exact h₁ | exact potential_smooth_at hw |
    exact (system_iff_at (S.data j) ν hw h₁).mpr he

end NullPenrose.Characteristic.Goursat.Chart.Stereo
