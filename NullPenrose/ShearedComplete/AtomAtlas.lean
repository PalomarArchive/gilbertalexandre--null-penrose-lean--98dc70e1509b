module

public import NullPenrose.ShearedComplete.AtomKernel

/-!
# Intersections of moving graphs without transmission atoms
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


namespace Atom


/-- A compact correction to an exterior representative. For a fixed angular
point its singular set in the affine variable is finite. This allows
arbitrary intersections and coincidence of the cut graphs. -/
structure Band where
  D : Base → Endo
  R : ℝ
  positive : 0 < R
  zero : ∀ s, R ≤ s → ∀ x, D (s,x) = 0
  hD : ∀ z, First D z
  finite : ∀ x, ∃ Y : Set ℝ, Y.Finite ∧ ∀ s ∈ Ioc 0 R, s ∉ Y → ContDiffAt ℝ 2 D (s,x)

namespace Band

variable (P : Band)

lemma smooth : ContDiff ℝ 1 P.D := contDiff_iff_contDiffAt.mpr fun z => (P.hD z).smooth

end Band

structure Atlas where
  base : Residual
  band : Band

namespace Atlas

variable (A : Atlas)

def C (u : V3 → ℝ) (s : ℝ) (x : V3) := A.base.C u s x + A.band.D (s,x)

def col (u : V3 → ℝ) (ω : Angle) (s : ℝ) :=
  L (Momentum.jet (axes ω) (sky ω) (A.C u s))

lemma smooth {u : V3 → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (A.C u).uncurry :=
  ((A.base.C_smooth hu).of_le (by norm_num)).add A.band.smooth

end Atlas

/-- An atom-free complete end. The columns are calculated by differentiation
everywhere, including at graph points. -/
structure Free extends Complete where
  atlas : Atlas
  realize : ∀ ω s, 0 ≤ s →
    Represents (axes ω) (sky ω) (atlas.C u s (sky ω)) ((X ω).M s)
  jet : ∀ ω s, 0 ≤ s → columns ω s = atlas.col u ω s

end Atom

end RN


end

end NullPenrose.ShearedFit
