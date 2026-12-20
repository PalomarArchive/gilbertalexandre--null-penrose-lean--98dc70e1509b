module

public import NullPenrose.Restart.PulseExactForm
public import NullPenrose.Restart.GaugeDerivatives

/-!
# Product-connection gauges for the Einstein–Maxwell characteristic problem
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

/-- First coordinate derivative of a one-form, derivative index first. -/
def pdA (a : Coord → Coord) (p : Coord) : Mat :=
  Matrix.of fun i j => pd i (fun z => a z j) p

theorem exterior_eq (a : Coord → Coord) (p : Coord) :
    exterior a p = pdA a p - (pdA a p)ᵀ := rfl

/-- The auxiliary connection and prescribed wave and Lorenz gauge sources.
The connection has its raised index first. It need not be flat or equal to
the connection of the unknown metric. -/
structure GaugeData where
  D : Coord → Index → Mat
  h : Coord → Coord
  ψ : Coord → ℝ
  hD : ∀ i, matrixSmooth (fun p => D p i)
  hh : ContDiff ℝ ∞ h
  hψ : ContDiff ℝ ∞ ψ

namespace GaugeData

variable (B : GaugeData)

/-- Auxiliary covariant derivative on a two-tensor. -/
def Dg (p : Coord) (G : Mat) (dG : Index → Mat) (k l i : Index) :=
  dG k l i - ∑ m, (B.D p m k l * G m i + B.D p m k i * G l m)

/-- Auxiliary covariant derivative on one-forms. -/
def Da (p : Coord) (A : Coord) (dA : Mat) (k l : Index) :=
  dA k l - ∑ m, B.D p m k l * A m

def waveGauge (p : Coord) (G I : Mat) (dG : Index → Mat) (i : Index) :=
  (∑ k, ∑ l, I k l * (B.Dg p G dG k l i - B.Dg p G dG i k l / 2)) - B.h p i

def lorenzGauge (p : Coord) (I : Mat) (A : Coord) (dA : Mat) :=
  (∑ k, ∑ l, I k l * B.Da p A dA k l) - B.ψ p

def C (g : Coord → Mat) (p : Coord) : Coord :=
  B.waveGauge p (g p) (g p)⁻¹ (pdM g p)

def Υ (g : Coord → Mat) (a : Coord → Coord) (p : Coord) : ℝ :=
  B.lorenzGauge p (g p)⁻¹ (a p) (pdA a p)

/-- First-order connection and metric terms in the coordinate derivative of
the background covariant derivative. -/
def connectionG (p : Coord) (G : Mat) (dG : Index → Mat) (x k l i : Index) :=
  -∑ m, (pd x (fun z => B.D z m k l) p * G m i + B.D p m k l * dG x m i +
    (pd x (fun z => B.D z m k i) p * G l m + B.D p m k i * dG x l m))

def connectionA (p : Coord) (A : Coord) (dA : Mat) (x k l : Index) :=
  -∑ m, (pd x (fun z => B.D z m k l) p * A m + B.D p m k l * dA x m)

/-- With the inverse treated as an independent variable, the coefficients
make sense and are smooth even on singular matrices. -/
def dInv (I : Mat) (dG : Index → Mat) (x : Index) := -(I * dG x * I)

def waveFirst (p : Coord) (G I : Mat) (dG : Index → Mat) (x i : Index) :=
  (∑ k, ∑ l, (dInv I dG x k l * (B.Dg p G dG k l i - B.Dg p G dG i k l / 2) +
    I k l * (B.connectionG p G dG x k l i - B.connectionG p G dG x i k l / 2))) -
    pd x (fun z => B.h z i) p

def lorenzFirst (p : Coord) (I : Mat) (A : Coord) (dG : Index → Mat) (dA : Mat)
    (x : Index) :=
  (∑ k, ∑ l, (dInv I dG x k l * B.Da p A dA k l +
    I k l * B.connectionA p A dA x k l)) - pd x B.ψ p

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
