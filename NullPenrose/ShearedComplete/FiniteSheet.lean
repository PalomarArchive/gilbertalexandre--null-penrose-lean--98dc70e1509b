module

public import NullPenrose.ShearedComplete.FiniteCurrent
public import NullPenrose.ShearedComplete.SchwarzschildData

/-!
# The finite inequality from a normalized physical coframe

The only data are the cut time, graph radius, coframe, connection, matter
energy, and initial transverse expansion. The focusing and mixed currents
are computed contractions. The dominant energy condition and the sign of
the initial transverse expansion are imposed on these primitive fields.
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

namespace Incoming

variable (S : Incoming)

/-- The only remaining stress condition. The sign of the null contraction
was already used in constructing the normalized optical datum. -/
def Dominant : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (S.T (nVec ω.1 ω.2)),
    let z := (s,nVec ω.1 ω.2)
    let M := skyBlock S.Q ω s
    let J := project (axes ω) (S.mixedRicci z)
    0 ≤ S.e z ∧
    NullConstraints.evF M J 0 ^ 2 + NullConstraints.evF M J 1 ^ 2 ≤
      4 * focusing M (skyBlock (radial (radial S.Q)) ω s) * S.e z

lemma dominant (h : S.Dominant) : S.polar.Dominant S.mixedRicci.curry S.e.curry := by
  intro ω s hs
  change _ ∧ NullConstraints.evF (E (S.pencil ω).ray s) _ 0 ^ 2 +
    NullConstraints.evF (E (S.pencil ω).ray s) _ 1 ^ 2 ≤
      4 * (S.pencil ω).j s * _
  rw [(S.pencil ω).ray_M hs.2, (S.pencil ω).density hs]
  exact h ω s hs

end Incoming

structure FiniteSheet extends Incoming where
  dec : toIncoming.Dominant
  hp : ∀ x ∈ S2, 0 ≤ p x

namespace FiniteSheet

variable (S : FiniteSheet)

def physical : Physical where
  toPolar := S.polar
  W := S.W.curry
  Jm := S.mixedRicci.curry
  e := S.e.curry
  p := S.p
  hW := S.torsion
  he := S.energy
  hpc := S.pressure
  hp := S.hp
  cone := S.dominant S.dec
  momentum := S.momentum

/-- Original cut area radius, computed from the coframe determinant. -/
def aC : ℝ := Real.sqrt (∫ ω, (skyBlock S.Q ω 0).det ∂skyProb)

/-- The positive two-metric in the polar frame. -/
def metric (ω : ℝ × ℝ) (s : ℝ) : M2 := (skyBlock S.Q ω s)ᵀ * skyBlock S.Q ω s

lemma physical_area : S.physical.aC = S.aC := by
  unfold Physical.aC aC
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    (S.pencil ω).ray_det ⟨le_rfl,(S.pencil ω).time.le⟩)

lemma aC_pos : 0 < S.aC := S.physical_area ▸ S.physical.aC_pos

lemma coframe_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ≤ S.T (nVec ω.1 ω.2)) :
    E (S.physical.X ω) s = skyBlock S.Q ω s := (S.pencil ω).ray_M hs

lemma density_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (S.physical.X ω).j s = focusing (skyBlock S.Q ω s) (skyBlock (radial (radial S.Q)) ω s) :=
  (S.pencil ω).density hs

lemma optical_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ≤ S.T (nVec ω.1 ω.2)) :
    expansion (S.physical.X ω) s =
      skyBlock (radial S.Q) ω s * inverse (skyBlock S.Q ω s) := by
  rw [expansion_matrix, S.coframe_eq ω hs]
  exact congrArg (· * _) ((S.pencil ω).ray_V hs)

/-- No further choice of impact or angular matching enters the measured energy. -/
lemma measured_independent (Q : Trial) (ζ : ℂ) (h : S.physical.Fits Q ζ) (ν : ℝ) :
    (S.physical.assemble Q ζ h).measured ν = S.physical.fitted.measured ν := by
  rfl

lemma pressure_independent (Q : Trial) (ζ : ℂ) (h : S.physical.Fits Q ζ) (ν : ℝ) :
    (S.physical.assemble Q ζ h).levelP ν = S.physical.fitted.levelP ν := by
  rfl

theorem squares : ∃ (Q : Trial) (ζ : ℂ) (h : S.physical.Fits Q ζ),
    Integrable (S.physical.assemble Q ζ h).density skyProb ∧
    S.physical.Estar2 - S.aC = (Q.a - S.aC)^2 / (2 * Q.a) + Q.a / 2 * Complex.normSq ζ +
      ∫ ω, (S.physical.assemble Q ζ h).density ω ∂skyProb := by
  rw [← S.physical_area]
  exact S.physical.squares

theorem energy_ge : S.aC ≤ S.physical.Estar2 := by
  rw [← S.physical_area]
  exact S.physical.energy_ge

theorem fixed_bound {ν : ℝ} (hν : 0 ≤ ν) :
    mν ν S.aC ≤ S.physical.fitted.fixedEnergy ν := by
  rw [← S.physical_area]
  exact S.physical.fixed_bound hν

theorem fixed_equality {ν : ℝ} (hν : 0 ≤ ν) :
    S.physical.fitted.fixedEnergy ν = mν ν S.aC ↔ S.physical.SchwarzschildData ν := by
  rw [← S.physical_area]
  exact S.physical.fixed_equality hν

end FiniteSheet


end

end NullPenrose.ShearedFit
