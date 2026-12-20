module

public import NullPenrose.Restart.ExtensionMomentumODE
public import NullPenrose.Restart.ExtensionOneFormFocus
public import NullPenrose.Restart.ExtensionGauss

/-!
# Preservation of first jets at the initial two-sphere
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg
open TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
variable {G H J : MetricFamily} {A T W : PotentialFamily}
variable {p : Coord} {i j : Bool}


def FixedJets (D : Set Plane) (G : MetricFamily) (A : PotentialFamily)
    (H : MetricFamily) (T : PotentialFamily) := ∀ i, ∀ p ∈ strip {0} D,
  G i p = H i p ∧ pdM (G i) p = pdM (H i) p ∧
  A i p = T i p ∧ pdA (A i) p = pdA (T i) p

lemma FixedJets.restrict (h : FixedJets D G A H T) (hk : K ⊆ D) : FixedJets K G A H T :=
  fun i p hp => h i p ⟨hp.1,hp.2.1,hk hp.2.2⟩

lemma FixedJets.trans (h : FixedJets D G A H T) (e : FixedJets D H T J W) :
    FixedJets D G A J W := by
  intro i p hp
  obtain ⟨a,b,c,d⟩ := h i p hp
  obtain ⟨r,s,t,u⟩ := e i p hp
  exact ⟨a.trans r,b.trans s,c.trans t,d.trans u⟩

lemma Start.flat {f : Reading} (hf : Start O D f) (hw : IsOpen D)
    (ht : ∀ i, ∀ p ∈ strip {0} D, pd 1 (f i) p = 0)
    (i : Bool) (hp : p ∈ strip {0} D) (k : Index) : pd k (f i) p = 0 := by
  by_cases h : k = 1
  · exact h.symm ▸ ht i p hp
  have he : (fun t => f i (update p k t)) =ᶠ[𝓝 (p k)] fun _ => (0 : ℝ) := by
    have hu : Tendsto (update p k) (𝓝 (p k)) (𝓝 p) := by
      simpa only [update_eq_self] using (hasDerivAt_update p k (p k)).continuousAt.tendsto
    filter_upwards [hu.eventually ((hw.preimage angular_smooth.continuous).eventually_mem
      (show p ∈ angular ⁻¹' D from hp.2.2))] with t h₁
    exact hf.zero i (show update p k t ∈ face D from
      ⟨by rw [update_of_ne (Ne.symm h)]; exact hp.2.1,h₁⟩)
  rw [pd,he.deriv_eq,deriv_const]

lemma Start.focus_jets {f : Reading} (hf : Start O D f) (hw : IsOpen D)
    (ht : ∀ i, ∀ p ∈ strip {0} D, pd 1 (f i) p = 0)
    (hg : ∀ i, matrixSmooth (G i)) (A : PotentialFamily) :
    FixedJets D G A (fun i => ExtensionFocus.vary (G i) (f i)) A := by
  intro i p hp
  have hz : f i p = 0 := hf.zero i ⟨hp.2.1,hp.2.2⟩
  refine ⟨(ExtensionFocus.eq_of_zero (u := 0) (v := 1) hz).symm,?_,rfl,rfl⟩
  funext k
  ext a b
  by_cases h : a ∈ screen 0 1 ∧ b ∈ screen 0 1
  · rw [ExtensionFocus.pdM_scaled (hg i) (hf.smooth i) p k h.1 h.2]
    simp [hz,hf.flat hw ht i hp k]
  exact (ExtensionFocus.pdM_fixed k h).symm

lemma Start.electric_jets {f : Reading} (hf : Start O D f)
    (G : MetricFamily) (ha : ∀ i, ContDiff ℝ ∞ (A i)) :
    FixedJets D G A G (fun i => ExtensionGauss.repair (A i) (f i)) := by
  intro i p hp
  have hz : f i p = 0 := hf.zero i ⟨hp.2.1,hp.2.2⟩
  exact ⟨rfl,rfl,(ExtensionGauss.same _ _ hp.1).symm,
    (ExtensionGauss.original_jet (ha i) (hf.smooth i) hp.1 hz).symm⟩

lemma Start.adjust_jets {f : Reading} (hf : Start O D f) (hg : ∀ i, matrixSmooth (G i))
    {X : PotentialFamily} (hs : ∀ i, ContDiff ℝ ∞ (X i))
    (hx : ∀ i, EqOn (X i) 0 (face D)) (A : PotentialFamily) :
    FixedJets D G A (fun i => ExtensionMomentum.adjust (G i) (X i) (f i)) A := by
  intro i p hp
  have hz : f i p = 0 := hf.zero i ⟨hp.2.1,hp.2.2⟩
  have he : X i p = 0 := hx i ⟨hp.2.1,hp.2.2⟩
  refine ⟨(ExtensionMomentum.adjust_value _ _ _ hp.1).symm,?_,rfl,rfl⟩
  funext k
  ext a b
  rw [ExtensionMomentum.adjust_pd (hg i) (hs i) (hf.smooth i) hp.1]
  simp [hz,he,ExtensionMomentum.correction]

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
