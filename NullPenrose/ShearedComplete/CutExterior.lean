module

public import NullPenrose.ShearedComplete.CutCoulomb

/-!
# Charged rigidity on the original measured sheet

The right hand side refers only to the Reissner–Nordström immersion,
its charge and its horizon. The regular representative and the entire
sequence of truncated fits disappear from the statement.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace Radiation

variable {A : Radiation} {S : D3Smooth} {Q : ℝ} {θ : Voltage} {Z : Test θ} {p : V3 → ℝ}

lemma components_star (A : Radiation) (Z : Test θ) (ω : Angle) (s : ℝ) :
    Exterior.components Z ω (A.physical.star (s,sky ω)) =
      Exterior.components Z ω (A.star (s,sky ω)) := by
  rw [A.physical_star s (show sky ω ∈ S2 from nVec_dot_self _ _),
    Exterior.components_eq,Exterior.components_eq]
  erw [project_tangent (axes_frame ω)]

lemma physical_sheet :
    Exterior.ReissnerNordstrom S.toComplete A.physical Z p ↔
      Exterior.ReissnerNordstrom S.toComplete A Z p := by
  constructor
  · intro h
    refine ⟨h.toSheet,fun ω s hs => ?_,fun ω s hs => ?_⟩
    · rw [←A.components_star]
      exact h.maxwell ω s hs
    rw [←A.components_star]
    exact h.electrovac ω s hs
  intro h
  refine ⟨h.toSheet,fun ω s hs => ?_,fun ω s hs => ?_⟩
  · rw [A.components_star]
    exact h.maxwell ω s hs
  rw [A.components_star]
  exact h.electrovac ω s hs


open NullPenrose.ChargedPenrose

theorem FluxData.charged_sheet (h : A.FluxData S) (hl : S.toComplete.Laws)
    (hp : S.toComplete.InitialPressure) (hc : A.ContinuousData S)
    (hQ : 0 ≤ Q) (hq : Q = A.netCharge S.toComplete) :
    S.toComplete.energy = mCharged 0 Q S.toComplete.area ↔
      ∃ (θ : Voltage) (Z : Test θ) (ψ : V3 → ℝ), Z.a = S.toComplete.area ∧
        RN.charge θ Z.a = Q ∧ Exterior.ReissnerNordstrom S.toComplete A Z ψ := by
  rw [h.charged_rigidity hl hp hc hQ hq]
  constructor
  · rintro ⟨hr,θ,Z,hz⟩
    obtain ⟨ψ,hψ⟩ := (Exterior.reissner_nordstrom_iff hc.first A.physical hr).mp hz
    refine ⟨θ,Z,ψ,hz.rows.horizon.symm,?_,physical_sheet.mp hψ⟩
    rw [← hz.rows.horizon]
    exact (hz.charge hc.electric hq).symm
  rintro ⟨θ,Z,ψ,-,-,hψ⟩
  have hr := physical_regular (Cut.current_profile hψ h.smooth) h.smooth
  exact ⟨hr,θ,Z,(Exterior.reissner_nordstrom_iff hc.first A.physical hr).mpr
    ⟨ψ,physical_sheet.mpr hψ⟩⟩

end Radiation

end RN


end

end NullPenrose.ShearedFit
