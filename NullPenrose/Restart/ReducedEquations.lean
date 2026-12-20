module

public import NullPenrose.Restart.PulseCoordinateJet

/-!
# Reduced Einstein–Maxwell equations and gauge errors
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff

/-- Covariant derivative of a one-form in the given chart. -/
def covDeriv (g : Coord → Mat) (C : Coord → Coord) (p : Coord) (i j : Index) : ℝ :=
  pd i (fun z => C z j) p - ∑ k, christoffel g p k i j * C p k

/-- The gauge errors are a covector for Einstein and a scalar for Maxwell.
The symmetric derivative is added on the right of the trace-reversed equation.
The sign of the scalar gauge is fixed by the electric equation. -/
structure ReducedAt (g F : Coord → Mat) (ν : ℝ) (C : Coord → Coord) (Υ : Coord → ℝ)
    (p : Coord) : Prop where
  einstein : ∀ i j, ricci g p i j = -(3*ν) * g p i j + stress (g p) (F p) i j +
    (covDeriv g C p i j + covDeriv g C p j i) / 2
  maxwell : ∀ i, current4 g F p i = -pd i Υ p

end NullPenrose.ShearedFit.RN.Pulse.Development
