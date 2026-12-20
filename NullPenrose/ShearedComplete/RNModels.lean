module

public import NullPenrose.ShearedComplete.PhysicalFit

/-!
# Charged comparison parameters and kernels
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

abbrev Angle := ℝ × ℝ
abbrev Voltage := Icc (0 : ℝ) 1

def sky (ω : Angle) := nVec ω.1 ω.2

variable (θ : Voltage)

/-- Potential factor in the reciprocal radius `z=a/R`. -/
def factor (z : ℝ) := (1-z) * (1-θ.val^2*z)
def barrier (z : ℝ) := z^2 * factor θ z
def peak : ℝ := sSup (barrier θ '' Icc (0:ℝ) 1)
def limit2 (a : ℝ) := a^2 / peak θ

def charge (a : ℝ) := θ.val * a
def mass2 (a : ℝ) := (1+θ.val^2)*a
def f (a r : ℝ) := factor θ (a / r)
def k (a r : ℝ) := mass2 θ a / r^3 - 2 * charge θ a ^ 2 / r^4
def tidal (a r : ℝ) := 3 * mass2 θ a / (2*r^5) - 4 * charge θ a ^ 2 / r^6
def lam (a y r : ℝ) := y * tidal θ a r
def q₀ (a r : ℝ) := charge θ a / r^2
def C₀ (a d r : ℝ) := charge θ a * d / r^3

/-- The impact parameter in the kernels is always the **squared** impact. -/
def Q (a y r : ℝ) := 1 - y * f θ a r / r^2
def D (a y r : ℝ) := Real.sqrt (Q θ a y r)
def g (a y r : ℝ) := r * D θ a y r
def g₁ (a y r : ℝ) := 1 - y * k θ a r / 2
def travel (a y r : ℝ) := ∫ t in a..r, 1 / D θ a y t
def lker (a y r : ℝ) := ∫ t in a..r, f θ a t / (t^2 * D θ a y t^3)
def R (a y : ℝ) := Function.invFun (fun r => travel θ a y (max (20*a/21) r))

def speed (ρ z : ℝ) := Real.sqrt (1 - ρ * barrier θ z)
def delay (ρ : ℝ) := ∫ z in (0:ℝ)..1,
  ρ * factor θ z / (speed θ ρ z * (1 + speed θ ρ z))
def length (ρ : ℝ) := ∫ z in (0:ℝ)..1, factor θ z / speed θ ρ z ^ 3
def c (a y : ℝ) := a * (1 - delay θ (y/a^2))
def Lker (a y : ℝ) := length θ (y/a^2) / a

structure Sub (a y : ℝ) : Prop where
  ha : 0 < a
  hy : 0 ≤ y
  lt : y < limit2 θ a

structure Test where
  a : ℝ
  b : V3 → V3
  ha : 0 < a
  hb : ContDiff ℝ 2 b
  htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0
  sub : ∀ ω : Angle, sqS b ω.1 ω.2 < limit2 θ a

namespace Test

variable {θ} (Z : Test θ)

def y (x : V3) := Z.b x ⬝ᵥ Z.b x
def d (ω : Angle) := Real.sqrt (Z.y (sky ω))
def basis (ω : Angle) := ehat Z.b ω.1 ω.2
def H (ω : Angle) := Hadapt Z.b ω.1 ω.2
def angle (ω : Angle) := ψ Z.b ω.1 ω.2
def radius (s : ℝ) (x : V3) := R θ Z.a (Z.y x) s
def φ (s : ℝ) (x : V3) := -(charge θ Z.a) / Z.radius s x
def φ₁ (s : ℝ) (x : V3) :=
  q₀ θ Z.a (Z.radius s x) * D θ Z.a (Z.y x) (Z.radius s x)
def field (s : ℝ) (x : V3) := k θ Z.a (Z.radius s x) • Z.b x

lemma domain (ω : Angle) : Sub θ Z.a (Z.y (sky ω)) :=
  ⟨Z.ha, dot_self_nonneg' _, Z.sub ω⟩

end Test

end RN


end

end NullPenrose.ShearedFit
