module

public import NullPenrose.Restart.GaugeRegularity
public import NullPenrose.Restart.GaugePullback

/-!
# Gauge equations in overlapping coordinates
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

def pullOne (Φ a : Coord → Coord) (p : Coord) : Coord :=
  (jacMat Φ p)ᵀ *ᵥ a (Φ p)

def pull (J A : Mat) := Jᵀ * A * J

lemma pull_apply (J A : Mat) (i j : Index) :
    pull J A i j = ∑ k, ∑ l, J k i * J l j * A k l := by
  simp only [pull,Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma pullOne_apply (Φ a : Coord → Coord) (p : Coord) (i : Index) :
    pullOne Φ a p i = ∑ k, jacMat Φ p k i * a (Φ p) k := rfl

structure Change (Φ : Coord → Coord) (g g' : Coord → Mat) (p : Coord) : Prop where
  smooth : ContDiffAt ℝ 3 Φ p
  source : Regular g p
  target : Regular g' (Φ p)
  metric : g =ᶠ[𝓝 p] pullMetric Φ g'

namespace Change
variable (h : Change Φ g g' p)
include h

lemma here : g p = pull (jacMat Φ p) (g' (Φ p)) := h.metric.self_of_nhds

lemma left : ∀ᶠ z in 𝓝 p, inv g z * pullMetric Φ g' z = 1 := by
  filter_upwards [h.source.eventually,h.metric] with z hz he
  rw [← he,hz.metricNear.inv_mul]

lemma reverse : jacMat Φ p * pullK Φ g' (inv g) p = 1 :=
  mul_eq_one_comm.mp (pullK_mul_jacMat_eventually h.left).self_of_nhds

lemma dual : jacMat Φ p * inv g p * (jacMat Φ p)ᵀ = inv g' (Φ p) := by
  have hc := h.reverse
  rw [pullK,← Matrix.mul_assoc,← Matrix.mul_assoc] at hc
  calc
    _ = jacMat Φ p * inv g p * (jacMat Φ p)ᵀ * (g' (Φ p) * inv g' (Φ p)) := by
      rw [h.target.inv.self_of_nhds,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hc,Matrix.one_mul]

lemma gamma_eq (k i j : Index) :
    Γ g k i j =ᶠ[𝓝 p] christoffel (pullMetric Φ g') (inv g) k i j := by
  filter_upwards [eventually_eventually_nhds.mpr h.metric] with z hz
  simp only [Γ,christoffel,dMat_congr hz]

lemma conn (b : Index) :
    jacMat Φ p * connection g b p =
      pullConnHat Φ g' (inv g') b p * jacMat Φ p + hessMat Φ b p := by
  have hc : connection g b p = connMat (chrArr (pullMetric Φ g') (inv g) p) b := by
    ext i j
    exact (h.gamma_eq i b j).self_of_nhds
  rw [hc,connMat_pull h.target.metricNear (h.smooth.of_le (by norm_num)),Matrix.mul_add,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,h.reverse,Matrix.one_mul,← Matrix.mul_assoc,
    h.reverse,Matrix.one_mul]

end Change
end Rechart

end NullPenrose.ShearedFit.RN.Pulse.Development
