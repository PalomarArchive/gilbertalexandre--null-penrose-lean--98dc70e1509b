module

public import NullPenrose.ShearedComplete.RNMotion

/-!
# The charged radial source, electric work and square terms before completion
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

/-- The tangential electric components in the adapted orthonormal coframe,
computed from the rotated covector `star = Eᵀ(-ε₂, ε₁)`. -/
def epsilon (M : M2) (star : Plane) : ℂ :=
  ⟨P M star 1 / M.det, -(P M star 0 / M.det)⟩

def wedge (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

def sq (x : Plane) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The work of the electric test at one point in the adapted frame. -/
def work (M : M2) (star grad : Plane) (φ₁ electric : ℝ) :=
  let ε := epsilon M star
  2 * (M.det * φ₁ * electric - (P M grad 0 * ε.re + P M grad 1 * ε.im))

/-- The physical displacement in the orthonormal frame. -/
def displacement (M : M2) (Y : Plane) : Plane := (1 / M.det) • P M Y

def remaining (M : M2) (Jm U : Plane) (e j : ℝ) :=
  M.det * e - (P M Jm 0 * U 0 + P M Jm 1 * U 1) + M.det * j * sq U

def coupling (ε : ℂ) (j C₀ : ℝ) : ℂ := j - C₀ * (starRingEnd ℂ) ε

def insertRow (star : Plane) (C₀ : ℝ) : Plane := (2 * C₀) • star

/-- The charged terms in the differential identity, before completing squares.
The other terms in the identity are the connection square and the positive
optical terms independent of charge transport. -/
def chargeTerms (M : M2) (star Jm U row : Plane) (j e f q₀ C₀ : ℝ) (π₀ : ℂ) :=
  remaining M Jm U e j + M.det * q₀^2 + wedge row (insertRow star C₀) +
    M.det * (f*j + 2 * ((starRingEnd ℂ) π₀ * coupling (epsilon M star) j C₀).re +
      j / f * Complex.normSq π₀)

def electricGradient (H : M2) (C₀ g l : ℝ) : Plane :=
  fun i => -C₀ * g * l * H 0 i

def rowOne (M H : M2) (I : Plane) (f g l : ℝ) : Plane :=
  fun i => -f * M 0 i + g * (I i + l * H 0 i)

/-- Smooth finite-slab representatives of the two exterior electric terms.
The scalar field `outside` is the energy density on the Coulomb tail. -/
structure Current where
  star : Screen.Base → V3
  outside : Screen.Base → ℝ
  electric : Screen.Base → ℝ
  smooth : ContDiff ℝ 2 star

namespace Current

variable (A : Current) (S : Physical) (τ : ℝ) (ω : Angle)

def e (s : ℝ) :=
  if τ+s < (S.X ω).T then S.e (τ+s) (sky ω) else A.outside (τ+s,sky ω)

def price (s : ℝ) := kinetic S τ ω s + volume S τ ω s * A.e S τ ω s

variable {θ : Voltage} (Z : Test θ)

def rotated (s : ℝ) : Plane :=
  if τ+s < (S.X ω).T then project (Z.basis ω) (A.star (τ+s,sky ω)) else 0

def active (s : ℝ) : M2 := Turn.matrix (Z.angle ω) (E (S.X ω) (τ+s))

def payment (s : ℝ) :=
  work (active S τ ω Z s) (A.rotated S τ ω Z s)
    (project (Z.basis ω) (tgrad (Z.φ s) (sky ω))) (Z.φ₁ s (sky ω))
    (A.electric (τ+s,sky ω))

/-- The charge-dependent part of the local remainder. The angular gradient
has been evaluated using the impact derivative. -/
def excess (s : ℝ) (I : Plane) (π₀ : ℂ) :=
  let M := active S τ ω Z s
  let t := A.rotated S τ ω Z s
  let r := Z.radius s (sky ω)
  let y := Z.y (sky ω)
  let c₀ := C₀ θ Z.a (Z.d ω) r
  let G := g θ Z.a y r
  let l := lker θ Z.a y r
  let F := f θ Z.a r
  let U := displacement M (Z.d ω • I)
  let Jm := Turn.vec (Z.angle ω) (mixed S τ ω s)
  let j := (S.X ω).j (τ+s)
  chargeTerms M t Jm U (rowOne M (Z.H ω) I F G l) j (A.e S τ ω s) F (q₀ θ Z.a r) c₀ π₀ -
    work M t (electricGradient (Z.H ω) c₀ G l) (Z.φ₁ s (sky ω))
      (A.electric (τ+s,sky ω))

/-- Integrability and the two consequences of the Maxwell and matter equations
used by the comparison. -/
structure Laws (Q : ℝ) : Prop where
  cost : ∀ ω, IntegrableOn (A.price S τ ω) (Ioi 0)
  angular : Integrable (fun ω => ∫ s in Ioi (0:ℝ), A.price S τ ω s) skyProb
  smoothWork : ∀ ω, IntegrableOn (A.payment S τ ω Z) (Ioi 0)
  skyWork : Integrable (fun ω => ∫ s in Ioi (0:ℝ), A.payment S τ ω Z s) skyProb
  charge : (∫ ω, (∫ s in Ioi (0:ℝ), A.payment S τ ω Z s) ∂skyProb) =
    2 * θ.val * Q
  cone : ∀ ω s, 0 < s → τ+s ≠ (S.X ω).T → ∀ I π₀, 0 ≤ A.excess S τ ω Z s I π₀

end Current

end RN


end

end NullPenrose.ShearedFit
