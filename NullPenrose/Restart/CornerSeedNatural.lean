module

public import NullPenrose.Restart.CornerSeed

/-!
# Naturality of the transverse seed in the stereographic atlas
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Stereo

open Einstein

variable {u v : Index} {i j : Bool} {q : Slice}
    {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
    {Z : Set Slice} {ν U V V' : ℝ}

namespace Seed

open NullPenrose.Curvature (jacMat pullMetric)
open GaugeData.Leg
open Continuation (angularPart)
open scoped Matrix.Norms.Operator

variable {K : MetricFamily} {E : PotentialFamily} {p : Spacetime} {r s : Index}
    {g : Spacetime → Mat} {a : Spacetime → Spacetime}

variable {h : Long ν O G A}

theorem on_plane (h : Long ν O G A) (hp : p ∈ Stereo.domain i j) (ht : p 0 ∈ O) :
    OnPlane 1 i j (G i) (G j) (A i) (A j) p := by
  filter_upwards [(domain_open i j).eventually_mem hp,
    (h.patch.opened.preimage (continuous_apply (0:Index))).eventually_mem ht] with q hq hq'
  intro hu
  have he := h.traces i j q hq hu hq'
  exact ⟨he.1,he.2.1⟩

theorem temporal (h : Long ν O G A) (hp : p ∈ Stereo.domain i j) (hs : p 1 = 0)
    (ht : p 0 ∈ O) :
    pdA (A i) p 0 1 = pdA (A j) (Φ i j p) 0 1 ∧
    pdA (A i) p 1 0 = pdA (A j) (Φ i j p) 1 0 := by
  have h₁ := (on_plane h hp ht).generator_form h.patch.axes hp hs
  have h₂ := (h.traces i j p hp hs ht).2.2.electric_eq
  rw [electric,electric,h₁] at h₂
  exact ⟨h₁,sub_right_inj.mp h₂⟩

theorem shear_pull (h : Long ν O G A) (k : Free G K E)
    (hp : p ∈ Stereo.domain i j) (ht : p 0 = 0) (hs : p 1 = 0) :
    shearRow (G i) (K i) p =
      Rechart.pull (jacMat (Φ i j) p) (shearRow (G j) (K j) (Φ i j p)) := by
  have he := h.traces i j p hp hs (ht ▸ h.zero)
  have hg : G i p = Rechart.pull (jacMat (Φ i j) p) (G j (Φ i j p)) := he.1
  have hk : K i p = Rechart.pull (jacMat (Φ i j) p) (K j (Φ i j p)) :=
    (k.natural i j p hp ht hs).1
  rw [shearRow,shearRow,he.2.2.expansion_eq,hg,hk,← Continuation.angularPart_pull hp]
  simp only [Rechart.pull,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]

theorem metric_pull (h : Long ν O G A) (k : Free G K E)
    (hp : p ∈ Stereo.domain i j) :
    metricSeed G K i p = pullMetric (Φ i j) (metricSeed G K j) p := by
  have hd : corner p ∈ Stereo.domain i j := retime_domain hp 0 0
  have hg : G i (corner p) =
      Rechart.pull (jacMat (Φ i j) (corner p)) (G j (Φ i j (corner p))) :=
    (h.traces i j _ hd rfl h.zero).1
  have he := (on_plane h hd h.zero).generator_metric h.patch.axes hd rfl
    (h.patch.metric _) (h.patch.metric _)
  change _ = Rechart.pull (jacMat (Φ i j) p) (metricSeed G K j (Φ i j p))
  rw [metricSeed,metricSeed,hg,he,Continuation.angularPart_pull hd,shear_pull h k hd rfl rfl]
  simp only [corner,retime_jac hp,retime_Φ,Φ_zero,Φ_one,Rechart.pull,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]

theorem pull_single (ax : Axes u v) (i j : Bool) (p : Spacetime) (r : ℝ) :
    (jacMat (Φ i j) p)ᵀ *ᵥ (Pi.single u r : Spacetime) = Pi.single u r := by
  ext b
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,ax.jac_row]

theorem potential_pull (h : Long ν O G A) (k : Free G K E)
    (hp : p ∈ Stereo.domain i j) :
    potentialSeed A E i p = Rechart.pullOne (Φ i j) (potentialSeed A E j) p := by
  have hd : corner p ∈ Stereo.domain i j := retime_domain hp 0 0
  have ha := (h.traces i j _ hd rfl h.zero).2.1
  have hr := (k.natural i j _ hd rfl rfl).2
  obtain ⟨h₀,h₁⟩ := temporal h hd rfl h.zero
  rw [potentialSeed,radiationRow,ha,hr,h₀,h₁]
  simp only [potentialSeed,radiationRow,Rechart.pullOne,corner,retime_jac hp,
    retime_Φ,Φ_zero,Φ_one,Matrix.mulVec_add,Matrix.mulVec_smul,
    pull_single h.patch.axes,pull_single h.patch.axes.flip]

theorem natural (h : Long ν O G A) (k : Free G K E) (P : Set ℝ) :
    Natural 0 1 P (metricSeed G K) (potentialSeed A E) := by
  intro i j p hp _ _
  have hd := (domain_open _ _).eventually_mem hp
  exact ⟨hd.mono (fun _ hz => metric_pull h k hz),
    hd.mono (fun _ hz => potential_pull h k hz)⟩

theorem transverse_expansion (h : Long ν O G A) (k : Free G K E) (i : Bool)
    (hp : p 0 = 0) (hq : p 1 = 0) :
    expansion 1 0 (G i p) (pdM (G i) p) 1 =
      expansion 0 1 (metricSeed G K i p) (pdM (metricSeed G K i) p) 1 := by
  rw [metric_eq G K i hp hq]
  let θ := expansion 1 0 (G i p) (pdM (G i) p) 1
  change θ = angularTrace 0 1 (G i p) _ / 2
  rw [trace_swap 1 0]
  have he : angularTrace 1 0 (G i p) (fun r s => pdM (metricSeed G K i) p 1 r s) =
      angularTrace 1 0 (G i p) (fun r s => 2 * K i p r s + θ * G i p r s) := by
    apply trace_congr
    intro r hr s hs
    rw [metric_pd_one,corner_eq hp hq,shearRow,angular_row _ hr hs]
    rfl
  rw [he,trace_add,trace_smul 1 0 (G i p) 2 (fun r s => K i p r s),
    trace_smul 1 0 (G i p) θ (fun r s => G i p r s),k.tracefree i p hp hq,
    (h.patch.block i p ⟨hq,hp ▸ h.zero,mem_univ _⟩).trace_metric]
  ring

theorem generator_expansion (G K : MetricFamily) (i : Bool) (hp : p 0 = 0) (hq : p 1 = 0) :
    expansion 1 0 (G i p) (pdM (G i) p) 0 =
      expansion 0 1 (metricSeed G K i p) (pdM (metricSeed G K i) p) 0 := by
  rw [metric_eq G K i hp hq,expansion,expansion,trace_swap 1 0]
  congr 1
  apply trace_congr
  intro r hr s hs
  rw [metric_pd_zero,corner_eq hp hq,angular_row _ hr hs]

theorem compatible (h : Long ν O G A) (k : Free G K E) (D : Set Plane) :
    Compatible D G (metricSeed G K) A (potentialSeed A E) := by
  intro i p hp hq _
  have he : pdA (potentialSeed A E i) p 1 0 = pdA (A i) p 1 0 := by
    rw [potential_pd_one,radiationRow,corner_eq hp hq,Pi.add_apply,
      (k.tangential i p hp hq).1,Pi.single_eq_same,zero_add]
  have hf : pdA (potentialSeed A E i) p 0 1 = pdA (A i) p 0 1 := by
    rw [potential_pd_zero,corner_eq hp hq,Pi.single_eq_same]
  refine ⟨Eventually.of_forall (fun _ hu hv =>
    ⟨(metric_eq G K i hv hu).symm,(potential_eq A E i hv hu).symm⟩),
    transverse_expansion h k i hp hq,generator_expansion G K i hp hq,
    fun r hr => ⟨h.torsion i p hp hq r hr,?_⟩,?_,?_⟩
  · rw [metric_pd_zero,angular_row_zero _ _ (Or.inr rfl)]
  · rw [electric,electric,he,hf,neg_sub]
  rw [electric,he]

end Seed

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
