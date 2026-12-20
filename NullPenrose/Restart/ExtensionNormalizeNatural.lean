module

public import NullPenrose.Restart.ExtensionNormalizePull

/-!
# Naturality in an ambient neighborhood of each overlap

The projected coefficients and their transverse derivative transform at
the shadow point of each nearby event. The stereographic Jacobian has
the same value there as at the given event.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
    {G H : MetricFamily} {A T : PotentialFamily}
    {g g' : Coord → Mat} {a a' : Coord → Coord}
    {p : Coord} {i j : Bool} {b c : Index}

set_option maxHeartbeats 600000

namespace Adjust

variable (s : GaugeExtension.UpperFields ν O D G A)

include s in
lemma projected (hp : p ∈ Stereo.domain i j) (ht : p 1 ∈ O) :
    freeze 0 (G i) p = Rechart.pull (jacMat (Φ i j) p) (freeze 0 (G j) (Φ i j p)) ∧
    rate (G i) p = rate (G j) (Φ i j p) ∧
    freeze 0 (A i) p 1 = freeze 0 (A j) (Φ i j p) 1 := by
  have hq := axes.flip.update_domain hp 0
  obtain ⟨hM,hA⟩ := s.natural i j _ hq (update_self ..) ht
  have hh : G i (update p 0 0) = Rechart.pull (jacMat (Φ i j) (update p 0 0))
      (G j (Φ i j (update p 0 0))) := hM.self_of_nhds
  have hr := axes.flip.pdM_eq hq (s.metric i) (s.metric j) hM
  refine ⟨?_,?_,?_⟩
  · rwa [axes.flip.update_jac hp,axes.flip.update_Φ] at hh
  · rw [rate,rate,hr,pull_rate hq,axes.flip.update_Φ,axes.flip.param]
  rw [freeze,freeze,hA.self_of_nhds,axes.pull_one hq,axes.flip.update_Φ]

lemma pull_linear (J X Y Z W : Mat) :
    Rechart.pull J (X - Y + Z + W) =
      Rechart.pull J X - Rechart.pull J Y + Rechart.pull J Z + Rechart.pull J W := by
  simp only [Rechart.pull,mul_add,add_mul,mul_sub,sub_mul]

theorem natural (s : GaugeExtension.UpperFields ν O D G A) :
    Natural 0 1 O (fun i => metric (G i)) (fun i => potential (A i)) := by
  intro i j p hp h₀ ht
  obtain ⟨hM,hA⟩ := s.natural i j p hp h₀ ht
  apply Filter.eventually_and.mp
  filter_upwards [hM,hA,(Stereo.domain_open i j).eventually_mem hp,
    (s.opened.preimage (continuous_apply (1:Index))).eventually_mem ht] with q hm ha hq hq₁
  obtain ⟨he,hr,ht'⟩ := projected s hq hq₁
  constructor
  · change metric (G i) q = Rechart.pull (jacMat (Φ i j) q) (metric (G j) (Φ i j q))
    rw [metric,metric,pull_linear,pull_screenPart hq,pull_dualPlane,he,hr,hm]
    rfl
  change potential (A i) q = Rechart.pullOne (Φ i j) (potential (A j)) q
  rw [potential,Rechart.pullOne,potential,Matrix.mulVec_sub,pull_single,ht',ha]
  rfl

end Adjust

end Continuation

end NullPenrose.ShearedFit.RN.Pulse.Development
