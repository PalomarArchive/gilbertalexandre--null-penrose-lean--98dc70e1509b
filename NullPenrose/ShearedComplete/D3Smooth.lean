module

public import NullPenrose.ShearedComplete.RNCharge
public import NullPenrose.ShearedComplete.D3Infinity

/-!
# Complete characteristic data in a round sky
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


/-- Optical and matter data independent of an impact vector. The angular
columns are the contractions of the coframe jet defined below. -/
structure Complete where
  u : V3 → ℝ
  delay : ContDiff ℝ 2 u
  X : Angle → D3Ray
  radius : ∀ ω, (X ω).u = u (sky ω)
  W : Base → V3
  Jm : Base → V3
  e : Base → ℝ
  p : V3 → ℝ
  columns : Angle → ℝ → Plane

namespace Complete

variable (S : Complete) (ω : Angle) (s : ℝ)

def w := project (axes ω) (S.W (s,sky ω))
def mixed := project (axes ω) (S.Jm (s,sky ω))
def connection := P ((S.X ω).M s) (S.w ω s)
def γ := S.columns ω s - S.connection ω s
def price := sq (S.connection ω s) / (S.X ω).ρ s + (S.X ω).ρ s * S.e (s,sky ω)
def cost := ∫ s in Ioi (0:ℝ), S.price ω s

/-- In a parallel frame the momentum equation governs a continuous flux.
Its two terms may separately jump at a graph. -/
structure Laws (S : Complete) : Prop where
  hp : Continuous S.p
  continuous : ∀ ω, ContinuousOn (S.γ ω) (Ici 0)
  momentum : ∀ ω s, 0 < s → s ∉ (S.X ω).cuts → ∀ i, HasDerivAt (fun t => S.γ ω t i)
    (((S.X ω).A s *ᵥ (S.columns ω s + S.connection ω s)) i -
      P ((S.X ω).M s) (S.mixed ω s) i) s
  decay : ∀ ω, Tendsto (S.w ω) atTop (𝓝 0)
  cone : ∀ ω s, 0 < s → s ∉ (S.X ω).cuts → 0 ≤ S.e (s,sky ω) ∧
    sq (displacement ((S.X ω).M s) (S.mixed ω s)) ≤ 4 * (S.X ω).j s * S.e (s,sky ω)
  radial : ∀ ω, IntegrableOn (S.price ω) (Ioi 0)
  angular : Integrable S.cost skyProb

end Complete



/-- Smooth residual of the adjugate coframe, after subtracting the affine
trace at infinity. Bounds are only required locally in the ambient variable. -/
structure Residual where
  D : Base → Endo
  hD : ContDiff ℝ 2 D
  bound : ∀ K : Set V3, IsCompact K → ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ∀ x ∈ K,
    ‖D (s,x)‖ ≤ C ∧ ‖fderiv ℝ (fun y => D (s,y)) x‖ ≤ C ∧
      ∀ a b : V3, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ (fun y => D (s,y))) x a b‖ ≤ C

def Residual.C (B : Residual) (u : V3 → ℝ) (s : ℝ) (x : V3) : Endo :=
  (s + u x) • ContinuousLinearMap.id ℝ V3 + B.D (s,x)

def Residual.col (B : Residual) (u : V3 → ℝ) (ω : Angle) (s : ℝ) : Plane :=
  L (Momentum.jet (axes ω) (sky ω) (B.C u s))

/-- Smooth complete data with no breaks. Dummy cuts are allowed in the
radial representation. -/
structure D3Smooth extends Complete where
  B : Residual
  realize : ∀ ω s, 0 ≤ s →
    Represents (axes ω) (sky ω) (B.C u s (sky ω)) ((X ω).M s)
  jet : ∀ ω s, 0 ≤ s → columns ω s = B.col u ω s

end RN


end

end NullPenrose.ShearedFit
