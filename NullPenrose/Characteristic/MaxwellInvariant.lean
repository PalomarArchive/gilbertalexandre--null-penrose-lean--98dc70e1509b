module

public import NullPenrose.Characteristic.MaxwellGauss

/-!
# Charged metric theorem

The inequalities use only the measured graph and charges through the
initial cut. Rigidity is expressed on actual moving sections of the
metric in a single Lorentz frame.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Collar

namespace Maxwell

open Boost NullPenrose.ChargedPenrose

variable (M : Maxwell) (F : Fields)

/-- Flux divided by four pi on the first cut. -/
def electric (F : Fields) : ℝ :=
  ∫ ω, F.q (0, nVec ω.1 ω.2) * M.P (0, nVec ω.1 ω.2) ∂skyProb

def magnetic (F : Fields) : ℝ := M.dual.electric F

def charge (F : Fields) : ℝ := Real.sqrt (M.electric F ^ 2 + M.magnetic F ^ 2)

def aspect (ν : ℝ) {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) (θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  F.cutAspect ν hT θ φ +
    F.cutRadius T x ^ 3 * M.stress F (T x) θ φ ell other

def ReissnerNordstrom (ν : ℝ) (T : V3 → ℝ) (v : V3) (t : ℝ) : Prop :=
  ∀ θ φ, F.expansion other 0 θ φ = 0 ∧ ∀ s ∈ Icc 0 (T (nVec θ φ)),
    let x := nVec θ φ
    let R := F.boostRadius v t s θ φ
    R = fac v t x * s + F.areaRadius ∧ F.boostW v t s θ φ = 0 ∧
    R ^ 2 * M.P (s, x) = M.electric F ∧ R ^ 2 * M.B (s, x) = M.magnetic F ∧
    R ^ 4 * (F.EinsteinLN s θ φ + 3 * ν) = M.charge F ^ 2 ∧
    F.boostP v t s θ φ =
      -(1 - phiQ ν (M.charge F) F.areaRadius / R + ν * R ^ 2 + M.charge F ^ 2 / R ^ 2) / R

namespace SourceFree

variable {M F} {ν : ℝ} {T : V3 → ℝ} (H : F.Physical ν T) (D : M.SourceFree F ν T)
include H D

lemma observation : (D.sheet H).aspect = M.aspect F ν H.smooth := by
  funext θ φ
  rw [ChargedSheet.aspect, aspect, M.stress_cross, ← H.observation]
  let x := nVec θ φ
  change H.sheet.toDatum.LHS θ φ + (H.sheet.T x + H.sheet.ua x)^3 * _ = _
  rw [H.sheet.T_add_ua]
  rfl

lemma frame_iff (v : V3) (t : ℝ) :
    M.ReissnerNordstrom F ν T v t ↔ (D.sheet H).RNFrame v t := by
  unfold ReissnerNordstrom ChargedSheet.RNFrame
  apply forall_congr'
  intro θ
  apply forall_congr'
  intro φ
  rw [F.expansion_other]
  refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun hs => ?_
  dsimp only
  rw [H.restW v t θ φ hs, H.restP v t θ φ hs, F.boostRadius_eq, ← F.energy_eq]
  rfl

/-- Even the stronger unminimized comparison is valid in the shear-free
sector with no null flux. -/
theorem penrose_phi (hν : 0 ≤ ν) :
    Real.sqrt (‖SkyMomentum.dipole (M.aspect F ν H.smooth)‖ ^ 2 +
      (phiQ ν (M.charge F) F.areaRadius / 2) ^ 2) ≤
        SkyMomentum.energy (M.aspect F ν H.smooth) := by
  have h := (D.sheet H).invariant_phi H.admissible.noNull H.momentum hν
  rw [(D.sheet H).Ech_eq] at h
  rw [← D.observation H]
  exact h

theorem penrose (hν : 0 ≤ ν) :
    Real.sqrt (‖SkyMomentum.dipole (M.aspect F ν H.smooth)‖ ^ 2 +
      mCharged ν (M.charge F) F.areaRadius ^ 2) ≤ SkyMomentum.energy (M.aspect F ν H.smooth) := by
  have h := (D.sheet H).thm_charged H.admissible.noNull H.momentum hν
  rw [(D.sheet H).Ech_eq] at h
  rw [← D.observation H]
  exact h

theorem rigidity (hν : 0 ≤ ν) :
    SkyMomentum.energy (M.aspect F ν H.smooth) =
      Real.sqrt (‖SkyMomentum.dipole (M.aspect F ν H.smooth)‖ ^ 2 +
        mCharged ν (M.charge F) F.areaRadius ^ 2) ↔
      ChargedPenrose.ae ν (M.charge F) ≤ F.areaRadius ∧
      ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ M.ReissnerNordstrom F ν T v t := by
  have h := (D.sheet H).thm_charged_rn H.admissible.noNull H.momentum hν
  rw [(D.sheet H).Ech_eq] at h
  rw [← D.observation H]
  refine h.trans ?_
  exact and_congr_right fun _ => exists_congr fun v => exists_congr fun t =>
    and_congr_right fun _ => (D.frame_iff H v t).symm

end SourceFree
end Maxwell

end Collar

end

end NullPenrose.Characteristic
