module

public import NullPenrose.ShearedComplete.RNModels

/-!
# Radial data under translation of the initial cut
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

variable (S : Physical) (τ : ℝ) (ω : Angle)

/-- All components before rotating the polar axes to the impact direction. -/
def w (s : ℝ) : Plane :=
  if τ+s < (S.X ω).T then components S.W ω (τ+s) else components S.tail ω (τ+s)

def col (s : ℝ) : Plane :=
  if τ+s < (S.X ω).T then L (S.d ω (τ+s)) else project (axes ω) (tgrad S.u (sky ω))

def mixed (s : ℝ) : Plane :=
  if τ+s < (S.X ω).T then components S.Jm ω (τ+s) else 0

def volume (s : ℝ) : ℝ := (S.X ω).r (τ+s)^2

def kinetic (s : ℝ) : ℝ :=
  let p := P (E (S.X ω) (τ+s)) (w S τ ω s)
  (p 0 ^ 2 + p 1 ^ 2) / volume S τ ω s

def emptyPrice (s : ℝ) :=
  kinetic S τ ω s +
    volume S τ ω s * (if τ+s < (S.X ω).T then S.e (τ+s) (sky ω) else 0)

def flux (s : ℝ) : Plane := col S τ ω s - P (E (S.X ω) (τ+s)) (w S τ ω s)

def total (s : ℝ) : Plane := col S τ ω s + P (E (S.X ω) (τ+s)) (w S τ ω s)

/-- A translated polar ray and the physical momentum current.
When the graph is already behind the new origin the whole ray is affine.
In that case the positive break time in `ShearRay` is immaterial. -/
structure Motion where
  X : ShearRay
  hα₂c : ContinuousOn X.α₂ (Icc 0 X.T)
  hβ₂c : ContinuousOn X.β₂ (Icc 0 X.T)
  u : X.u = (S.X ω).u + τ
  graph : τ < (S.X ω).T → X.T = (S.X ω).T - τ
  coframe : ∀ s, 0 ≤ s → E X s = E (S.X ω) (τ+s)
  trace : ∀ s, 0 ≤ s → X.r s = (S.X ω).r (τ+s)
  focus : ∀ s, 0 < s → τ+s ≠ (S.X ω).T → X.j s = (S.X ω).j (τ+s)
  continuous : ContinuousOn (flux S τ ω) (Ici 0)
  momentum : ∀ s, 0 < s → s ≠ X.T → ∀ i,
    HasDerivAt (fun t => flux S τ ω t i)
      ((expansion X s *ᵥ total S τ ω s) i -
        P (E X s) (mixed S τ ω s) i) s
  decay : Tendsto (w S τ ω) atTop (𝓝 0)

end RN


end

end NullPenrose.ShearedFit
