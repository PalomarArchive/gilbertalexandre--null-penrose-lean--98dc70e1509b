module

public import NullPenrose.ShearedComplete.SquaresTraces

/-!
# Complete unbroken square identity and equality

No data at a finite break are used. All square integrals converge,
and equality recovers the Jacobi equation, matter and the comparison
connection on every generator including its initial point.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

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


namespace D2


namespace Unbroken

variable (U : Unbroken) {Z : Test uncharged} {ζ : ℂ}

lemma price_integrable (ω : Angle) :
    IntegrableOn (U.field.price ω) (Ioi 0) := by
  have h := U.datum.prices.1 ω
  have he : U.datum.complete.price ω = U.field.price ω := by
    funext t
    rw [U.datum.price_eq,U.piece]
  rwa [he] at h

def integral (Z : Test uncharged) (ω : Angle) :=
  let S := U.datum.complete
  let N := S.beam Z ω
  (U.field.M ω 0).det * U.p (sky ω) + S.connectionLoss Z ω + S.greenLoss Z ω +
    Complex.normSq (minus N.moment) / N.L

theorem squares (hf : U.datum.complete.Matched Z ζ) :
    Integrable (U.integral Z) skyProb ∧
    (∀ ω, 0 ≤ U.datum.complete.connectionLoss Z ω ∧ 0 ≤ U.datum.complete.greenLoss Z ω ∧
        0 ≤ Complex.normSq (minus (U.datum.complete.beam Z ω).moment) /
          (U.datum.complete.beam Z ω).L) ∧
    2*U.energy - U.area =
      (Z.a-U.area)^2/(2*Z.a) + Z.a/2 * Complex.normSq ζ + ∫ ω, U.integral Z ω ∂skyProb := by
  rw [← U.energy_eq]
  exact U.datum.squares hf

def Rigidity (Z : Test uncharged) (ω : Angle) :=
  let N := U.datum.complete.beam Z ω
  N.moment = 0 ∧ ∀ s ≥ 0, U.field.jacobi ω (Z.angle ω) N.Λ s ∧ U.field.Exact ω N (Z.angle ω) s

lemma rigidity_iff (Z : Test uncharged) (ω : Angle) :
    U.datum.Rigidity Z ω ↔ U.Rigidity Z ω := by
  simp only [Datum.Rigidity,Rigidity,U.datum.jacobi_iff]
  constructor
  · rintro ⟨hm,⟨_,hi,ho⟩,ha,hb⟩
    refine ⟨hm,fun t ht => ?_⟩
    rcases le_total t 1 with h|h
    · exact ⟨hi t ⟨ht,h⟩,ha t ⟨ht,h⟩⟩
    exact ⟨ho t h,hb t h⟩
  rintro ⟨hm,h⟩
  exact ⟨hm,⟨rfl,fun t ht => (h t ht.1).1,fun t ht => (h t (zero_le_one.trans ht)).1⟩,
    fun t ht => (h t ht.1).2,fun t ht => (h t (zero_le_one.trans ht)).2⟩

theorem equality_iff (hp : ∀ x ∈ S2, 0 ≤ U.p x)
    (hf : U.datum.complete.Matched Z ζ) :
    2*U.energy = U.area ↔ Z.a = U.area ∧ ζ = 0 ∧ (∀ x ∈ S2, U.p x = 0) ∧
      ∀ ω, U.Rigidity Z ω := by
  rw [← U.energy_eq]
  have hh := U.datum.equality_iff hp hf
  simp only [U.rigidity_iff] at hh
  exact hh

end Unbroken

end D2

end RN

end

end NullPenrose.ShearedFit
