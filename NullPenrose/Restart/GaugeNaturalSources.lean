module

public import NullPenrose.Restart.GaugeNaturalContraction
public import NullPenrose.Characteristic.ReducedGauge

/-!
# Gauge sources under a change of coordinates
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


variable {B B' : GaugeData} {b b' : Coord → Mat}

lemma Dg_eq (hb : Regular b p) (hB : B.D p = RadialChart.christoffel b p)
    (hg : C1 g p) (k l i : Index) :
    B.Dg p (g p) (pdM g p) k l i = Gauge.D b g k p l i := by
  simp only [GaugeData.Dg,hB,pdM,Matrix.of_apply,pd_identify (hg _ _),Gauge.gamma_eq hb,
    D_apply,Finset.sum_add_distrib,sub_add_eq_sub_sub]

lemma Da_eq (hb : Regular b p) (hB : B.D p = RadialChart.christoffel b p)
    (ha : ∀ i, DifferentiableAt ℝ (fun z => a z i) p) (k l : Index) :
    B.Da p (a p) (pdA a p) k l = Gauge.G b a p k l := by
  simp only [GaugeData.Da,hB,pdA,Matrix.of_apply,pd_identify (ha _),Gauge.gamma_eq hb,
    Gauge.G,cov,grad]

/-- Auxiliary connection from a product background, with tensorial gauge sources. -/
structure Sources (Φ : Coord → Coord) (B B' : GaugeData) (p : Coord) : Prop where
  connection : ∃ b b', Change Φ b b' p ∧ B.D p = RadialChart.christoffel b p ∧
    B'.D (Φ p) = RadialChart.christoffel b' (Φ p)
  wave : B.h p = pullOne Φ B'.h p
  lorenz : B.ψ p = B'.ψ (Φ p)

namespace Change
variable (h : Change Φ g g' p) (hs : Sources Φ B B' p)
include h hs

lemma wave : B.C g p = pullOne Φ (B'.C g') p := by
  obtain ⟨b,b',hb,hd,hd'⟩ := hs.connection
  have ht : Third (jacMat Φ p) (fun i => Gauge.D b g i p)
      (fun i => Gauge.D b' g' i (Φ p)) := hb.D_pull h.target.metricNear.diff h.metric
  funext i
  simp only [GaugeData.C,GaugeData.waveGauge,
    Dg_eq hb.source hd h.source.metricNear.diff,Dg_eq hb.target hd' h.target.metricNear.diff,
    hs.wave,pullOne_apply,mul_sub,← mul_div_assoc,Finset.sum_sub_distrib,← Finset.sum_div]
  rw [h.contract_first ht,h.contract_last ht]

lemma lorenz (ha : ∀ i, DifferentiableAt ℝ (fun z => a z i) p)
    (ha' : ∀ i, DifferentiableAt ℝ (fun z => a' z i) (Φ p))
    (he : a =ᶠ[𝓝 p] pullOne Φ a') :
    B.Υ g a p = B'.Υ g' a' (Φ p) := by
  obtain ⟨b,b',hb,hd,hd'⟩ := hs.connection
  simp only [GaugeData.Υ,GaugeData.lorenzGauge,Da_eq hb.source hd ha,
    Da_eq hb.target hd' ha',hs.lorenz,hb.G_pull ha' he]
  exact congrArg (· - B'.ψ (Φ p)) (h.contract _)

end Change
end Rechart

end NullPenrose.ShearedFit.RN.Pulse.Development
