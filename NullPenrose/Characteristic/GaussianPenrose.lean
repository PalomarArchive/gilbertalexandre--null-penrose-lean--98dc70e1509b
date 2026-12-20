module

public import NullPenrose.Characteristic.GaussianEinstein

/-!
# Finite Penrose theorem for a Gaussian-null metric

All data in the statement come from the given spacetime metric.
The observer search uses a single sphere and a single finite sheet.
The equality conditions include all four components of the Einstein
flux in the original sky.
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

open FiniteInequality

namespace Chart

variable (C : Chart)

/-- The pressure on the terminal graph, with the moving-cut correction. -/
def graphPressure (θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  let z := (C.S.T x,x)
  let k := tgrad C.S.T x
  C.expansion z (eθ θ φ) (eφ θ φ) +
    (lapS C.S.T θ φ + 2 * (k ⬝ᵥ C.M.torsion z) - k ⬝ᵥ k / C.S.R x) / C.S.R x ^ 2

/-- Twice the mass aspect obtained from the metric on the horizon. -/
def measured (ν θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  let r := C.S.R x
  let Z := C.S.rawZ C.M.torsion
  r ^ 3 * C.S.rawKg θ φ + r ^ 2 * C.graphPressure θ φ +
    r * divS Z θ φ + r * (Z x ⬝ᵥ Z x) / 3 + ν * r ^ 3

def fluxFree (ν : ℝ) (ω : ℝ × ℝ) (s : ℝ) : Prop :=
  let T := C.stress ν (s,nVec ω.1 ω.2) (axes ω 0) (axes ω 1)
  T ell = 0 ∧ (∀ i, T (horizontal (axes ω i)) = 0) ∧ T other = 0

def Rest (ν : ℝ) (v : V3) (t : ℝ) : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2)),
    let x := nVec ω.1 ω.2
    let f := cosh t + sinh t * (v ⬝ᵥ x)
    let u := C.S.aC / f
    let r := s + u
    let b := (sinh t / f) • tproj x v
    skyBlock C.S.q ω s = r^2 • (1 : M2) ∧
    C.S.B ω s = (1/r) • (1 : M2) ∧
    tproj x (C.M.torsion (s,x)) = (u/r) • b ∧
    C.expansion (s,x) (axes ω 0) (axes ω 1) =
      (-s + (u*s/r) * (b ⬝ᵥ b) - ν*(r^3-u^3))/r^2 ∧
    C.fluxFree ν ω s

variable (h : C.S.NullConvergence)
local notation "D" => C.data h

lemma measured_eq (ν : ℝ) :
    C.measured ν = C.S.rawMeasured C.M.torsion (D).p ν := by
  funext θ φ
  let x := nVec θ φ
  have hx : x ∈ S2 := nVec_dot_self _ _
  have hz : (C.S.T x,x) ∈ tube C.S.T := ⟨hx,(C.S.hT x hx).le,le_rfl⟩
  dsimp only [measured, graphPressure, ScreenMetric.rawMeasured, ScreenMetric.rawPg]
  rw [C.expansion_eq h hz (frameS θ φ)]

lemma flux_eq (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    C.fluxFree ν ω s ↔ C.S.j ω s = 0 ∧ C.S.Jm C.M.torsion ω s = 0 ∧
      (D).energy ν (s,nVec ω.1 ω.2) = 0 := by
  let z := (s,nVec ω.1 ω.2)
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have F : Frame (axes ω 0) (axes ω 1) z.2 := axes_frame ω
  have hm (i : Fin 2) :
      C.stress ν z (axes ω 0) (axes ω 1) (horizontal (axes ω i)) =
        C.S.Jm C.M.torsion ω s i := by
    rw [C.stress_mixed h hz F ν (Screen.tangent F i)]
    exact (C.S.collar_ricci h C.M.torsion (C.P h) C.torsion_C2 (C.P_C2 h) ω hs).2 i
  dsimp only [fluxFree]
  rw [C.null_stress ν ω hs, C.stress_other h hz F, ← (D).energy_eq hz F]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  exact and_congr_right' (and_congr_left' ⟨fun h => funext fun i =>
    (hm i).symm.trans (h i), fun h i => (hm i).trans (congrFun h i)⟩)

lemma rest_iff (ν : ℝ) (v : V3) (t : ℝ) :
    C.Rest ν v t ↔ C.S.RestFields C.M.torsion ((D).energy ν) (D).p ν v t := by
  unfold Rest ScreenMetric.RestFields
  apply forall_congr'
  intro ω
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  have hz : (s,nVec ω.1 ω.2) ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  dsimp only
  rw [C.expansion_eq h hz (axes_frame ω), C.flux_eq h ν ω hs]

namespace Admissible

variable {C} {ν : ℝ} (H : C.Admissible ν)

lemma aspect :
    C.measured ν = (C.data H.dominant.convergence).measured ν := by
  have hc := H.dominant.convergence
  rw [C.measured_eq hc]
  exact (C.S.collar_measured hc C.M.torsion (C.P hc) C.torsion_C2 (C.P_C2 hc) H.optical).symm

include H

lemma measured_cont : C2 (C.measured ν) := H.aspect.symm ▸ H.optical.measured_cont

theorem energy_integrable : Integrable (fun ω : ℝ × ℝ => C.measured ν ω.1 ω.2) skyProb :=
  integrable_skyProb H.measured_cont.continuousOn

theorem dipole_integrable : Integrable (fun ω : ℝ × ℝ => C.measured ν ω.1 ω.2 •
    (WithLp.toLp 2 (nVec ω.1 ω.2) : FiniteInequality.E3)) skyProb :=
  SkyMomentum.int_dipole H.measured_cont

theorem pair_integrable (v : V3) (t : ℝ) : Integrable (fun ω : ℝ × ℝ =>
    Boost.fac v t (nVec ω.1 ω.2) * C.measured ν ω.1 ω.2) skyProb :=
  SkyMomentum.int_pair H.measured_cont v t

theorem boosted (hν : 0 ≤ ν) (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    2 * mν ν C.S.aC ≤ SkyMomentum.pair v t (C.measured ν) := by
  have hc := H.dominant.convergence
  rw [H.aspect, ← C.S.collar_area hc C.M.torsion (C.P hc) C.torsion_C2 (C.P_C2 hc)]
  exact H.optical.boosted hν v hv t

theorem timelike (hν : 0 ≤ ν) :
    ‖SkyMomentum.dipole (C.measured ν)‖ < SkyMomentum.energy (C.measured ν) := by
  rw [H.aspect]
  exact H.optical.future_timelike hν

theorem penrose (hν : 0 ≤ ν) :
    Real.sqrt (‖SkyMomentum.dipole (C.measured ν)‖ ^ 2 + mν ν C.S.aC ^ 2) ≤
      SkyMomentum.energy (C.measured ν) := by
  have hc := H.dominant.convergence
  rw [H.aspect]
  exact C.S.collar_penrose hc C.M.torsion (C.P hc) C.torsion_C2 (C.P_C2 hc) H.optical hν

theorem rigidity (hν : 0 ≤ ν) :
    SkyMomentum.energy (C.measured ν) =
      Real.sqrt (‖SkyMomentum.dipole (C.measured ν)‖ ^ 2 + mν ν C.S.aC ^ 2) ↔
      ∃ v : V3, ∃ t : ℝ, v ⬝ᵥ v = 1 ∧ C.Rest ν v t := by
  have hc := H.dominant.convergence
  rw [H.aspect]
  simp only [C.rest_iff hc]
  exact C.S.collar_rest hc C.M.torsion (C.P hc) C.torsion_C2 (C.P_C2 hc) H.optical hν

end Admissible

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
