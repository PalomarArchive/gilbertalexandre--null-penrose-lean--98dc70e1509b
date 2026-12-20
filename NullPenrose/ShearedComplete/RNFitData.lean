module

public import NullPenrose.ShearedComplete.RNCritical

/-!
# Normalized moment corrections and the charged angular fitting equations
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

variable (θ : Voltage)

/-- Scale lower bound in the compact fixed point construction. -/
def mean (u : V3 → ℝ) : ℝ := ∫ ω, u (sky ω) ∂skyProb

/-- One normalized smooth correction. Only the derivatives preserving
the magnitude of the impact are bounded uniformly up to criticality. -/
structure Kernel (l M : ℝ) where
  Q : ℝ → Arg → ℝ
  continuous : ∀ a p, Sub θ a (impact p) → ContinuousAt Q.uncurry (a,p)
  smooth : ∀ a p, Sub θ a (impact p) → ContDiffAt ℝ 2 (Q a) p
  size : ∀ a p, l ≤ a → Sub θ a (impact p) → p.1 ∈ S2 → |Q a p| ≤ M
  angular : ∀ a p, l ≤ a → Sub θ a (impact p) → p.1 ∈ S2 → ∀ q : Arg,
    p.2 ⬝ᵥ q.2 = 0 → ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ Real.sqrt (impact p) →
      |fderiv ℝ (Q a) p q| ≤ M

structure Solution (u : V3 → ℝ) (F G : ℝ → Arg → ℝ) extends Test θ where
  ζ : ℂ
  fit : (∫ ω, c θ a (toTest.y (sky ω)) ∂skyProb) = mean u
  divergence : ∀ ω, Lker θ a (toTest.y (sky ω)) *
    (divS b ω.1 ω.2 / 2 + u (sky ω) - c θ a (toTest.y (sky ω)) +
      F a (sky ω,b (sky ω))) = ζ.re
  curl : ∀ ω, Lker θ a (toTest.y (sky ω)) *
    (curlS b ω.1 ω.2 / 2 + G a (sky ω,b (sky ω))) = ζ.im

end RN


end

end NullPenrose.ShearedFit
