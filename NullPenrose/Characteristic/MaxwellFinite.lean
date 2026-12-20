module

public import NullPenrose.Characteristic.MaxwellInitial

/-!
# Charged finite inequality from the spacetime Einstein and Maxwell tensors

The two exterior equations, Hodge duality and the directional
condition on the residual stress tensor supply all the screen
hypotheses. The resulting lower bound uses the initial spacetime
charge and the normal contractions on the moving graph.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

open EM
open NullPenrose.ChargedPenrose

structure EM.FiniteReading (F : ℝ → ℝ → ℝ) (ν Q a : ℝ) : Prop where
  integrable : Integrable (fun ω : ℝ × ℝ => F ω.1 ω.2) skyProb
  dipole_integrable : Integrable (fun ω : ℝ × ℝ => F ω.1 ω.2 •
    (WithLp.toLp 2 (nVec ω.1 ω.2) : FiniteInequality.E3)) skyProb
  timelike : ‖SkyMomentum.dipole F‖ < SkyMomentum.energy F
  bound : Real.sqrt (‖SkyMomentum.dipole F‖ ^ 2 + mCharged ν Q a ^ 2) ≤ SkyMomentum.energy F

namespace Chart.Admissible

variable {C : Chart} {ν : ℝ} (H : C.Admissible ν) {W U : TwoForm}
  (hs : Paired W U C.M C.S.T) (hm : OnChart W C ν)
local notation "D" => C.data H.dominant.convergence
local notation "F" => C.S.chargedAspect C.M.torsion (Data.p (D)) (W.field C.S) ν

include hs hm

theorem charged (hν : 0 ≤ ν) :
    EM.FiniteReading (F) ν (C.S.charge (W.field C.S)) C.S.aC := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := C.S.charged_sheet C.M.torsion ((D).energy ν) (D).p
    (C.torsion_C2.of_le (by norm_num)) ((D).energy_cont ν) (D).p_C2.continuous H.optical.expansion
    (W.field C.S) (C.S.collar_cross H.dominant.convergence C.M.torsion (C.P H.dominant.convergence)
      C.torsion_C2 (C.P_C2 H.dominant.convergence) ν)
    hν hs.closedFields (hm.remaining H.dominant.convergence)
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem charged_iff (hν : 0 ≤ ν) :
    SkyMomentum.energy (F) =
      Real.sqrt (‖SkyMomentum.dipole (F)‖ ^ 2 + mCharged ν (C.S.charge (W.field C.S)) C.S.aC ^ 2) ↔
      ChargedPenrose.ae ν (C.S.charge (W.field C.S)) ≤ C.S.aC ∧
        ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧
          C.S.ChargedFields C.M.torsion ((D).energy ν) (D).p (W.field C.S) ν v t :=
  C.S.charged_sheet_iff C.M.torsion ((D).energy ν) (D).p
    (C.torsion_C2.of_le (by norm_num)) ((D).energy_cont ν) (D).p_C2.continuous H.optical.expansion
    (C.S.collar_cross H.dominant.convergence C.M.torsion (C.P H.dominant.convergence)
      C.torsion_C2 (C.P_C2 H.dominant.convergence) ν)
    (W.field C.S) hν hs.closedFields (hm.remaining H.dominant.convergence)

end Chart.Admissible

namespace Affine.Segment

variable (A : Segment) (S : Sky A.geometry) {ν : ℝ} {W U : TwoForm}
  (hs : SourceFree W U A.geometry.M A.geometry.T)
  (hm : W.ResidualEnergy A.geometry ν)

include hs hm

theorem charged (hν : 0 ≤ ν) :
    EM.FiniteReading (S.charged W U ν) ν (initialCharge A.geometry.M W) A.geometry.aC := by
  have H := A.admissible hm.energy S
  rw [S.charged_eq hs H,← S.charge_eq W,← S.area]
  exact H.charged (paired_input S.input hs.paired) (remaining_input S.input hm.remaining) hν

theorem charged_iff (hν : 0 ≤ ν) :
    let Q := initialCharge A.geometry.M W
    let D := S.normalized.data (A.admissible hm.energy S).dominant.convergence
    SkyMomentum.energy (S.charged W U ν) =
      Real.sqrt (‖SkyMomentum.dipole (S.charged W U ν)‖ ^ 2 + mCharged ν Q A.geometry.aC ^ 2) ↔
      ChargedPenrose.ae ν Q ≤ A.geometry.aC ∧
        ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧
          S.normalized.S.ChargedFields S.normalized.M.torsion (D.energy ν) D.p (S.field W) ν v t := by
  have H := A.admissible hm.energy S
  dsimp only
  rw [S.charged_eq hs H,← S.charge_eq W,← S.area]
  exact H.charged_iff (paired_input S.input hs.paired) (remaining_input S.input hm.remaining) hν

end Affine.Segment

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
