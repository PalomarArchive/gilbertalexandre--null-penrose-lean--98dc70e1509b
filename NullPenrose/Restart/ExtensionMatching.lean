module

public import NullPenrose.Restart.ExtensionPastEquations

/-!
# Preservation of the matching conditions at the upper corner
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


theorem Agrees.compatible (h : Agrees I K G A H T)
    (s : GaugeExtension.UpperFields ν O D G A) (r : Strip ν I K H T)
    (hk : K ⊆ D) (e : Compatible D J G W A) :
    Compatible K J H W T := by
  intro i p hu hv hw
  have jets := h.first (p := p) r.window s.metric r.patch.metric s.potential r.patch.potential i
  have hp : p ∈ strip (I ∩ Iic 0) K :=
    ⟨hu,hv.symm ▸ (show (0:ℝ) ∈ I ∩ Iic 0 from ⟨r.zero,le_rfl⟩),hw⟩
  obtain ⟨hg,hg',_,ha'⟩ := jets hp
  obtain ⟨he,h₁,h₂,h₃,h₄,h₅⟩ := e i p hu hv (hk hw)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [he,(r.window.window.preimage angular_smooth.continuous).eventually_mem
      (show p ∈ angular ⁻¹' K from hw)] with z hz hk'
    intro h₁ h₀
    have hq : z ∈ strip (I ∩ Iic 0) K := ⟨h₀,by rw [h₁]; exact ⟨r.zero,le_rfl⟩,hk'⟩
    obtain ⟨hg,_,ha,_⟩ := h.first r.window s.metric r.patch.metric s.potential r.patch.potential i hq
    exact ⟨(hz h₁ h₀).1.trans hg,(hz h₁ h₀).2.trans ha⟩
  · rwa [← hg,← hg']
  · rwa [← hg,← hg']
  · rwa [← hg']
  · rwa [← ha']
  · rwa [← ha']

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
