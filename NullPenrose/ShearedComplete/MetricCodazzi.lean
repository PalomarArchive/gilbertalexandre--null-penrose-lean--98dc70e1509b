module

public import NullPenrose.ShearedComplete.MetricFocus

/-!
# Metric derivatives and the angular Ricci contraction

All entries are evaluated in a positively oriented round normal frame at
the chosen generator. A jet uses the convention dM i j k = ∂ᵢ Mʲₖ with
indices lowered or raised by the round metric. In particular Γ i j k is
the connection coefficient Γʲᵢₖ.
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

/-- The covariant derivative for the round sky at fixed affine parameter. -/
def angularJet (q : Base → Endo) (ω : ℝ × ℝ) (s : ℝ) : Jet := fun i =>
  block (axes ω)
    (fderiv ℝ (fun y => tangentPart y (q (s,y))) (nVec ω.1 ω.2) (axes ω i))

/-- The Christoffel correction to the round covariant derivative. -/
def leviCivita (g : M2) (dg : Jet) : Jet := fun i => Matrix.of fun j k =>
  (∑ a, (inverse g) j a * (dg i a k + dg k a i - dg a i k)) / 2

/-- Round covariant derivative of the mixed optical shape B. -/
def shapeJet (g v : M2) (dg dv : Jet) : Jet := fun i =>
  inverse g * ((1/2 : ℝ) • dv i - dg i * metricShape g v)

/-- Physical covariant derivative of the mixed optical shape B. -/
def covariantShape (B : M2) (dB Γ : Jet) : Jet := fun i => dB i + Γ i * B - B * Γ i

/-- Angular Codazzi contraction div B − d tr B. -/
def codazzi (B : M2) (dB Γ : Jet) : Plane := fun j =>
  (∑ i, covariantShape B dB Γ i i j) - Matrix.trace (dB j)

namespace ScreenMetric

variable (S : ScreenMetric)

/-- Γ i j k = Γʲᵢₖ in round normal coordinates at the given point. -/
def Γ (ω : ℝ × ℝ) (s : ℝ) : Jet :=
  leviCivita (skyBlock S.q ω s) (angularJet S.q ω s)

def dB (ω : ℝ × ℝ) (s : ℝ) : Jet :=
  shapeJet (skyBlock S.q ω s) (skyBlock (radial S.q) ω s)
    (angularJet S.q ω s) (angularJet (radial S.q) ω s)

def beta (ω : ℝ × ℝ) (s : ℝ) : Plane := codazzi (S.B ω s) (S.dB ω s) (S.Γ ω s)

/-- Mixed Ricci contraction in the two angular directions. -/
def Jm (W : Base → V3) (ω : ℝ × ℝ) (s : ℝ) : Plane :=
  let z := (s,nVec ω.1 ω.2)
  project (axes ω) (radial W z) + Matrix.trace (S.B ω s) • project (axes ω) (W z) +
    S.beta ω s

/-- Dominant energy on the finite sheet in terms of the intrinsic metric,
connection, and energy in the other null direction. -/
def Dominant (W : Base → V3) (e : Base → ℝ) : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (S.T (nVec ω.1 ω.2)),
    let z := (s,nVec ω.1 ω.2)
    let J := S.Jm W ω s
    0 ≤ S.j ω s ∧ 0 ≤ e z ∧
      (inverse (skyBlock S.q ω s) *ᵥ J) ⬝ᵥ J ≤ 4 * S.j ω s * e z

end ScreenMetric


end

end NullPenrose.ShearedFit
