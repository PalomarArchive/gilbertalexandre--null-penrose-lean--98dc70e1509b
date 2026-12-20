module

public import NullPenrose.Characteristic.ReducedGauge

/-!
# The first-order terms in the reduced Einstein–Maxwell equations
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

/-- Levi-Civita coefficients with the contravariant matrix as a separate argument. -/
def gamma (I : Mat) (dG : Index → Mat) (k : Index) : Mat :=
  Matrix.of fun i j => (∑ l, I k l * (dG i l j + dG j l i - dG l i j)) / 2

def ricciFirst (I : Mat) (dG : Index → Mat) (i j : Index) :=
  (∑ k, gamma (dInv I dG k) dG k i j) -
    (∑ k, gamma (dInv I dG j) dG k k i) + quadratic (gamma I dG) i j

def stressFirst (G I F : Mat) :=
  (2:ℝ) • (F * I * Fᵀ - ((∑ i, ∑ j, F i j * (I * F * Iᵀ) i j) / 4) • G)

def maxwellFirst (I : Mat) (dG : Index → Mat) (F : Mat) (j : Index) :=
  ∑ x, ∑ y, I x y * ∑ m, (gamma I dG m x y * F m j + gamma I dG m x j * F y m)

variable (B : GaugeData)

def covFirst (p : Coord) (G I : Mat) (dG : Index → Mat) (x i : Index) :=
  B.waveFirst p G I dG x i - ∑ k, gamma I dG k x i * B.waveGauge p G I dG k

/-- Lower-order coefficients for the coordinate wave equations on metric
components. The cosmological constant is `-3ν`. -/
def rhsG (ν : ℝ) (p : Coord) (G I : Mat) (_A : Coord) (dG : Index → Mat) (dA : Mat)
    (i j : Index) :=
  2 * (ricciFirst I dG i j + 3*ν * G i j - stressFirst G I (dA - dAᵀ) i j) -
    B.covFirst p G I dG i j - B.covFirst p G I dG j i

/-- Lower-order coefficients for the coordinate wave equations on potential
components. There are no second derivatives of the metric in this equation. -/
def rhsA (p : Coord) (_G I : Mat) (A : Coord) (dG : Index → Mat) (dA : Mat) (i : Index) :=
  maxwellFirst I dG (dA - dAᵀ) i - B.lorenzFirst p I A dG dA i

abbrev FirstJet := Coord × Mat × Mat × Coord × (Index → Mat) × Mat

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
