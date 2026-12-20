module

public import NullPenrose.ShearedComplete.CoframeTurn

/-!
# Physical data on the finite segment

The inputs are independent of the comparison scale, impact and moment shift.
A polar frame records the radial equations once per generator. The ambient
coframe identity also identifies polar representatives at the poles and
across the longitude seam.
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

def axes (ω : ℝ × ℝ) : Fin 2 → V3 := ![eθ ω.1 ω.2, eφ ω.1 ω.2]

lemma axes_frame (ω : ℝ × ℝ) : Frame (axes ω 0) (axes ω 1) (nVec ω.1 ω.2) :=
  frameS _ _

lemma axes_turned (b : V3 → V3) (ω : ℝ × ℝ) :
    Turn.basis (ψ b ω.1 ω.2) (axes ω) = ehat b ω.1 ω.2 := rfl

/-- Interior optical fields in the fixed meridional and azimuthal axes.
The terminal normalization and the optical constraints are those of `ShearRay`. -/
structure Polar extends Shape where
  u : V3 → ℝ
  delay : ContDiff ℝ 2 u
  X : ℝ × ℝ → ShearRay
  hα₂c : ∀ ω, ContinuousOn (X ω).α₂ (Icc 0 (X ω).T)
  hβ₂c : ∀ ω, ContinuousOn (X ω).β₂ (Icc 0 (X ω).T)
  radius : ∀ ω, (X ω).u = u (nVec ω.1 ω.2)
  graph : ∀ ω, (X ω).T = T (nVec ω.1 ω.2)
  realize : ∀ ω, ∀ s ∈ Icc 0 (X ω).T, Represents (axes ω) (nVec ω.1 ω.2)
    (innerMap u T D s (nVec ω.1 ω.2)) (E (X ω) s)

namespace Polar

variable (S : Polar)

/-- The angular derivative is covariant in the round sky and taken at fixed s. -/
def d (ω : ℝ × ℝ) (s : ℝ) : Jet :=
  Momentum.jet (axes ω) (nVec ω.1 ω.2) (innerMap S.u S.T S.D s)

def components (W : ℝ → V3 → V3) (ω : ℝ × ℝ) (s : ℝ) : Plane :=
  project (axes ω) (W s (nVec ω.1 ω.2))

def Dominant (Jm : ℝ → V3 → V3) (e : ℝ → V3 → ℝ) : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, 0 ≤ e s (nVec ω.1 ω.2) ∧
    NullConstraints.evF (E (S.X ω) s) (components Jm ω s) 0 ^ 2 +
    NullConstraints.evF (E (S.X ω) s) (components Jm ω s) 1 ^ 2 ≤
      4 * (S.X ω).j s * e s (nVec ω.1 ω.2)

/-- The coordinate momentum equation on the interior and the commuted coframe
equation determining the two derivatives of the optical tensor. -/
def MomentumEquation (W Jm : ℝ → V3 → V3) : Prop :=
  ∀ ω, ∀ s ∈ Ioo 0 (S.X ω).T, ∃ dA : Jet,
    (∀ i j k, HasDerivAt (fun t => S.d ω t i j k)
      (mixed (E (S.X ω) s) (expansion (S.X ω) s) (S.d ω s) dA i j k) s) ∧
    (∀ i, HasDerivAt (fun t => components W ω t i)
      (rhs (E (S.X ω) s) (expansion (S.X ω) s) (S.d ω s) dA
        (components W ω s) (components Jm ω s) i) s)

lemma upos (x : V3) (hx : x ⬝ᵥ x = 1) : 0 < S.u x := by
  obtain ⟨θ, φ, rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [← S.radius (θ,φ)]
  exact ((S.X (θ,φ)).r_pos le_rfl).trans_le (radius_le_intercept _)

/-- Both fitting equations are solvable for any such coframe. -/
theorem fit : Nonempty (S.toShape.Matched S.u) := S.toShape.fit S.delay S.upos

end Polar

/-- Finite characteristic data with the momentum constraint and the dominant
energy inequality. Only the initial pressure is prescribed. -/
structure Physical extends Polar where
  W : ℝ → V3 → V3
  Jm : ℝ → V3 → V3
  e : ℝ → V3 → ℝ
  p : V3 → ℝ
  hW : ContDiff ℝ 1 W.uncurry
  he : Continuous e.uncurry
  hpc : Continuous p
  hp : ∀ x : V3, x ⬝ᵥ x = 1 → 0 ≤ p x
  cone : toPolar.Dominant Jm e
  momentum : toPolar.MomentumEquation W Jm


end

end NullPenrose.ShearedFit
