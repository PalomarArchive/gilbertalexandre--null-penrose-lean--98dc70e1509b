module

public import NullPenrose.Restart.ExtensionInitial
public import NullPenrose.Restart.GaugeNaturalRegularity

/-!
# Smooth coefficients of the transverse transport equations
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open ExtensionMomentum
open GaugeData.Leg

namespace Continuation

namespace Initial

variable {O : Set ℝ} {D : Set Plane} {ν : ℝ} {G : MetricFamily} {A : PotentialFamily}
  (S : Initial ν O D G A) (i : Bool) {p : Coord} (hp : p ∈ strip O D)

include S hp

lemma jet_smooth : ContDiffAt ℝ ∞ (Rechart.jet (G i) (A i)) p :=
  Rechart.local_jet (fun k l => (S.patch.metric i k l).contDiffAt)
    (S.patch.block i p hp).unit (S.patch.potential i).contDiffAt

lemma inverse_smooth (k l : Index) :
    ContDiffAt ℝ ∞ (fun z => (G i z)⁻¹ k l) p :=
  (GaugeData.FirstJet.I_smooth k l).contDiffAt.comp p (S.jet_smooth i hp)

lemma field_smooth (k l : Index) :
    ContDiffAt ℝ ∞ (fun z => exterior (A i) z k l) p :=
  (GaugeData.FirstJet.F_smooth k l).contDiffAt.comp p (S.jet_smooth i hp)

lemma connection_smooth (r k l : Index) :
    ContDiffAt ℝ ∞ (fun z => christoffel (G i) z r k l) p :=
  (GaugeData.FirstJet.gamma_smooth r k l).contDiffAt.comp p (S.jet_smooth i hp)

lemma trace_smooth {H : Coord → Index → Index → ℝ}
    (hh : ∀ k l, ContDiffAt ℝ ∞ (fun z => H z k l) p) :
    ContDiffAt ℝ ∞ (fun z => angularTrace 0 1 (G i z) (H z)) p :=
  ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => (S.inverse_smooth i hp k l).mul (hh k l)

theorem theta_smooth : ContDiffAt ℝ ∞ (theta (G i)) p :=
  (S.trace_smooth i hp (H := fun z => pdM (G i) z 1)
    (fun k l => (pdM_smooth (S.patch.metric i) 1 k l).contDiffAt)).div_const 2

lemma stress_component_smooth (k l : Index) :
    ContDiffAt ℝ ∞ (fun z => stress (G i z) (exterior (A i) z) k l) p := by
  have h := (GaugeData.FirstJet.stress_smooth k l).contDiffAt.comp p (S.jet_smooth i hp)
  simpa only [Function.comp_def,GaugeData.FirstJet.G,GaugeData.FirstJet.I,GaugeData.FirstJet.F,
    GaugeData.FirstJet.dA,Rechart.jet,GaugeData.stressFirst,exterior_eq,stress,raised] using h

theorem stress_smooth :
    ContDiffAt ℝ ∞ (fun z => stress (G i z) (exterior (A i) z) 1 1) p :=
  S.stress_component_smooth i hp 1 1

lemma ricci_smooth (k l : Index) :
    ContDiffAt ℝ ∞ (fun z => ricci (G i) z k l) p := by
  have hc := S.connection_smooth i hp
  have ht (r : Index) :
      ContDiffAt ℝ ∞ (fun z => RadialChart.contraction (christoffel (G i) z) r) p :=
    ContDiffAt.sum fun m _ => hc m m r
  simp only [ricci,Matrix.add_apply,Matrix.sub_apply,RadialChart.divergence,
    RadialChart.gradient,quadratic,Matrix.of_apply]
  exact ((ContDiffAt.sum fun m _ => Rechart.local_pd (hc m k l) m).sub
    (Rechart.local_pd (ht k) l)).add
      (ContDiffAt.sum fun m _ => ((hc m k l).mul (ht m)).sub
        (ContDiffAt.sum fun n _ => (hc m l n).mul (hc n k m)))

theorem residual_smooth (k l : Index) :
    ContDiffAt ℝ ∞ (fun z => EinsteinResidual (G i) (A i) ν z k l) p :=
  ((S.ricci_smooth i hp k l).add
    (contDiffAt_const.mul (S.patch.metric i k l).contDiffAt)).sub
      (S.stress_component_smooth i hp k l)

theorem current_smooth :
    ContDiffAt ℝ ∞ (fun z => current4 (G i) (exterior (A i)) z 1) p := by
  have hc := S.connection_smooth i hp
  have hf := S.field_smooth i hp
  unfold current4
  exact ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => (S.inverse_smooth i hp k l).mul
    ((Rechart.local_pd (hf l 1) k).sub (ContDiffAt.sum fun m _ =>
      ((hc m k l).mul (hf m 1)).add ((hc m k 1).mul (hf l m))))

theorem cross_smooth : ContDiffAt ℝ ∞ (cross (G i) (A i) ν) p :=
  S.trace_smooth i hp (H := EinsteinResidual (G i) (A i) ν) (S.residual_smooth i hp)

end Initial


end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
