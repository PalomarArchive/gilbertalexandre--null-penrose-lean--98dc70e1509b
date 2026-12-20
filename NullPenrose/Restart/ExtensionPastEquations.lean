module

public import NullPenrose.Restart.ExtensionJets

/-!
# The physical constraints and assigned gauges agree across the closed cut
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


namespace Agrees
variable (h : Agrees O D G A H T) (w : Window O D)
    (hg : ∀ i, matrixSmooth (G i)) (hh : ∀ i, matrixSmooth (H i))
    (ha : ∀ i, ContDiff ℝ ∞ (A i)) (ht : ∀ i, ContDiff ℝ ∞ (T i))
include h w hg hh ha ht

lemma first (i : Bool) (hp : p ∈ strip (O ∩ Iic 0) D) :
    G i p = H i p ∧ pdM (G i) p = pdM (H i) p ∧ A i p = T i p ∧ pdA (A i) p = pdA (T i) p := by
  have e := w.jet (hg i) (hh i) (h.metric i) hp
  exact ⟨congrArg MetricJet.value e,congrArg MetricJet.first e,
    w.form_jet (ha i) (ht i) (h.potential i) hp⟩

lemma gauge (i : Bool) (hp : p ∈ strip (O ∩ Iic 0) D) :
    assigned (G i) (A i) p = assigned (H i) (T i) p := by
  obtain ⟨e,f,g,k⟩ := h.first w hg hh ha ht i hp
  simp only [assigned,GaugeData.C,GaugeData.Υ,e,f,g,k]

lemma equations (hu : ∀ i, ∀ p ∈ strip (O ∩ Iic 0) D, IsUnit (G i p))
    (he : DataEquations 0 1 ν (O ∩ Iic 0) D G A) :
    DataEquations 0 1 ν (O ∩ Iic 0) D H T := by
  intro i p hp
  have h₁ := w.jet (hg i) (hh i) (h.metric i) hp
  have e₁ : G i p = H i p := congrArg MetricJet.value h₁
  have h₂ := w.jet (Einstein.exterior_smooth (ha i)) (Einstein.exterior_smooth (ht i))
    (w.field (h.potential i)) hp
  have e₂ : exterior (A i) p = exterior (T i) p := congrArg MetricJet.value h₂
  have e₃ : pdM (exterior (A i)) p = pdM (exterior (T i)) p := congrArg MetricJet.first h₂
  have h₃ : EinsteinResidual (G i) (A i) ν p = EinsteinResidual (H i) (T i) ν p := by
    funext a b
    have u := hu i p hp
    rw [EinsteinResidual,EinsteinResidual,jet_ricci (hg i) u,jet_ricci (hh i) (e₁ ▸ u),h₁,e₁,e₂]
  have h₄ : current4 (G i) (exterior (A i)) p = current4 (H i) (exterior (T i)) p := by
    rw [jet_current,jet_current,h₁,e₂,e₃]
  obtain ⟨⟨a,b,c,d⟩,k⟩ := he i p hp
  rw [h₃] at a b c
  rw [e₁] at c
  rw [h₄] at d
  rw [(h.first w hg hh ha ht i hp).2.2.1] at k
  exact ⟨⟨a,b,c,d⟩,k⟩

end Agrees

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
