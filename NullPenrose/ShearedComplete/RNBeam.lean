module

public import NullPenrose.ShearedComplete.RNTail

/-!
# Coframe and charged moment sources on a single generator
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

/-- The data needed on one generator. The current insertion uses a
continuous representative on each side of the designated interface. -/
structure Beam where
  θ : Voltage
  a : ℝ
  d : ℝ
  H : M2
  hd : 0 ≤ d
  h : Sub θ a (d^2)
  X : D3Ray
  inner : ℝ → Plane
  hi : Continuous inner
  tail : TailCurrent := TailCurrent.empty

namespace Beam

variable (N : Beam)

def u := N.X.u
def T := N.X.T
def y := N.d^2
def K (s : ℝ) := KY N.θ N.a N.y s
def κ (s : ℝ) := kY N.θ N.a N.y s
def r (s : ℝ) := R N.θ N.a N.y s
def F (s : ℝ) := fY N.θ N.a N.y s
def F₁ (s : ℝ) := f'Y N.θ N.a N.y s
def F₂ (s : ℝ) := f''Y N.θ N.a N.y s
def G (s : ℝ) := gY N.θ N.a N.y s
def G₁ (s : ℝ) := g'Y N.θ N.a N.y s
def l (s : ℝ) := lY N.θ N.a N.y s
def L := Lker N.θ N.a N.y
def c := RN.c N.θ N.a N.y
def Λ (s : ℝ) := lamY N.θ N.a N.y s
def q (s : ℝ) := qY N.θ N.a N.y s
def C (s : ℝ) := C₀ N.θ N.a N.d (N.r s)
def weight (s : ℝ) := N.F s / N.G s^2

def M (s : ℝ) := N.X.M s
def Dm (s : ℝ) := N.X.Dm s
def ρ (s : ℝ) := N.X.ρ s
def t (s : ℝ) := if s < N.T then N.inner s else N.tail.field s
def ε (s : ℝ) := epsilon (N.M s) (N.t s)
def Ξ (s : ℝ) := insertRow (N.t s) (N.C s)
def j (s : ℝ) := N.X.j s

/-- Angular moment densities, including the electromagnetic correction
to the second row and the supplementary flux for the second component. -/
def srcX (i : Fin 2) (s : ℝ) := N.κ s * N.M s 0 i
def srcY (i : Fin 2) (s : ℝ) := N.K s * N.M s 1 i + N.G s * N.l s * N.Ξ s i
def srcB (i : Fin 2) (s : ℝ) := 2*N.Λ s*N.G s*N.M s 1 i + N.G s * N.Ξ s i

def TX (i : Fin 2) := ∫ s in Ioi (0:ℝ), N.srcX i s
def TY (i : Fin 2) := ∫ s in Ioi (0:ℝ), N.srcY i s
def TB (i : Fin 2) := ∫ s in Ioi (0:ℝ), N.srcB i s
def Tm : M2 := Matrix.of ![N.TX,N.TY]

def IX (s : ℝ) (i : Fin 2) := ∫ t in (0:ℝ)..s, N.srcX i t
def IY (s : ℝ) (i : Fin 2) := ∫ t in (0:ℝ)..s, N.srcY i t
def IB (s : ℝ) (i : Fin 2) := ∫ t in (0:ℝ)..s, N.srcB i t

def Cx (i : Fin 2) := (N.TX i - (1:M2) 0 i) / N.L
def Cylim (i : Fin 2) := (N.TY i - (1:M2) 1 i) / N.L
def Cy (s : ℝ) (i : Fin 2) := N.Cylim i + (N.IB s i - N.TB i)

def moment : M2 := N.L • N.H + N.Tm - 1
def ζ := plus N.moment

end Beam

end RN


end

end NullPenrose.ShearedFit
