module

public import NullPenrose.Restart.CornerActualLegScales

/-!
# Reversed long-leg geometry directly from the two optical input patches
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

open Chart.Einstein Chart.Stereo Chart.Stereo.Global

variable {ν U V d E : ℝ} {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily}
    {A T : PotentialFamily} {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {S : Stereo.Sources} {r w : Bool → Slice → Value}

variable {l u : Stereo.Sphere → ℝ} {I : Set ℝ} {a : ℝ}

/-- The initial lower-corner data, the two independent boosts and the
component readings imply both affine intervals and an upper window
inside the actual solution. In particular the torsion condition here is
checked on the given data, before the characteristic solve. -/
theorem window_from_pair (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hL : Traces 1 0 O G A) (hR : Traces 0 1 P H T) (hm : Stereo.Compatible D G H A T)
    (eL : DataEquations 1 0 ν O D G A) (eR : DataEquations 0 1 ν P D H T)
    (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (hl : Factor l) (hu : Factor u) (ha : 0 < a) (hd : 0 < d)
    (h₁ : a * oscillation l < E) (h₂ : d * oscillation u < a)
    (hO : Ico 0 (E / upper l) ⊆ O) (hU : 0 < U) (hP : Icc 0 U ⊆ P)
    (hr : PrescribedReadings G a l u) :
    ∃ H₁ H₂ V₁ V₂, Margins a d E l u H₁ H₂ V₁ V₂ ∧
      0 < V₁ ∧ Icc 0 V₂ ⊆ common a H₁ l u ∧
      ∃ W ∈ Ioo 0 U, ∃ S f w,
        Realized L R ν W H₁ S f w ∧
        Window ν W H₁ (common a H₁ l u) (globalField w) (reversed (globalField w) a l u) := by
  obtain ⟨H₁,H₂,V₁,V₂,hM⟩ := margins hl hu h₁ h₂
  have hH := hM.old_height hl ha
  have ho : Icc 0 H₂ ⊆ O := fun _ ht =>
    hO ⟨ht.1,ht.2.trans_lt hM.lower_slab⟩
  obtain ⟨W,hW,S,f,w,hw⟩ :=
    was_realized L R hL hR hm eL eR pL pR hH hM.old_extra ho hU hP
  have hW' := window hw hW.1 hH (Subset.trans (Icc_subset_Icc_right hM.old_extra.le) ho)
    pL eL hl hu (common_open a H₁ l u) (common_zero hl hu ha hM.old)
    (common_fits hl hu ha hM.old) hr
  exact ⟨H₁,H₂,V₁,V₂,hM,hM.new_height hu hd,hM.contains hl hu ha,W,hW,S,f,w,hw,hW'⟩


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
