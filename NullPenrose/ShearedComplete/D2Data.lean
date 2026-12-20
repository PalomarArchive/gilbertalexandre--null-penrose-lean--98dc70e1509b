module

public import NullPenrose.ShearedComplete.D3Pointwise
public import NullPenrose.ShearedComplete.MetricMomentum

/-!
# One moving break in a complete parallel coframe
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


namespace D2


/-- Ambient representatives of one smooth branch of a characteristic
coframe. Only the tangential block of E and the tangential contractions
of the covectors enter the equations. -/
structure Piece where
  E : Base → Endo
  W : Base → V3
  Jm : Base → V3
  e : Base → ℝ
  frame : ContDiff ℝ 3 E
  connection : ContDiff ℝ 1 W
  current : Continuous Jm
  energy : Continuous e

namespace Piece

variable (P : Piece) (ω : Angle) (s : ℝ)

def M := skyBlock P.E ω s
def V := skyBlock (radial P.E) ω s
def N := skyBlock (radial (radial P.E)) ω s
def B := inverse (P.M ω s) * P.V ω s
def A := P.V ω s * inverse (P.M ω s)
def j := focusing (P.M ω s) (P.N ω s)
def v := project (axes ω) (P.W (s,sky ω))
def J := project (axes ω) (P.Jm (s,sky ω))
def D := angularJet P.E ω s
def H := angularJet (radial P.E) ω s
def DA := Parallel.opticalJet (P.M ω s) (P.V ω s) (P.D ω s) (P.H ω s)
def residue (z : Base) := P.E z - z.1 • ContinuousLinearMap.id ℝ V3

/-- The determinant and the optical and matter conditions of D1. -/
structure Constraint (P : Piece) (ω : Angle) (s : ℝ) : Prop where
  orientation : 0 < (P.M ω s).det
  parallel : P.A ω s 1 0 = P.A ω s 0 1
  convergence : 0 ≤ P.j ω s
  energy : 0 ≤ P.e (s,sky ω)
  dominant : sq (displacement (P.M ω s) (P.J ω s)) ≤ 4 * P.j ω s * P.e (s,sky ω)

/-- The coordinate momentum equation. Both derivatives of the optical
tensor are calculated directly from the first two jets of the coframe. -/
def MomentumLaw :=
  project (axes ω) (radial P.W (s,sky ω)) =
    rhs (P.M ω s) (P.A ω s) (P.D ω s) (P.DA ω s) (P.v ω s) (P.J ω s)

end Piece


/-- The restrictions needed at infinity. The jet bound only concerns
angular derivatives on the sphere. The current and focusing scalar need
no separate decay assumptions. -/
structure EndCondition (P : Piece) (G : V3 → Endo) : Prop where
  smooth : ContDiff ℝ 2 G
  intercept : ∀ ω i j, Tendsto (fun s => (P.M ω s - s • (1:M2)) i j) atTop
      (𝓝 (block (axes ω) (G (sky ω)) i j))
  derivative : ∀ ω i j, Tendsto (fun s => s * (P.V ω s - (1:M2)) i j) atTop (𝓝 0)
  angular : ∃ C : ℝ, ∀ᶠ s in atTop, ∀ x ∈ S2, JetBound (fun y => P.residue (s,y)) x C
  torsion : ∃ C : ℝ, ∀ᶠ s in atTop, ∀ x ∈ S2, ‖P.W (s,x)‖ ≤ C/s
  matter : ∃ m : ℝ → ℝ, IntegrableOn m (Ioi 0) ∧
    ∀ᶠ s in atTop, ∀ ω, (P.M ω s).det * P.e (s,sky ω) ≤ m s

def slope (T : V3 → ℝ) (ω : Angle) : Plane :=
  fun i => fderiv ℝ T (sky ω) (axes ω i)

def graph (P : Piece) (T : V3 → ℝ) (ω : Angle) :=
  P.v ω (T (sky ω)) - (P.B ω (T (sky ω)))ᵀ *ᵥ slope T ω

/-- Exactly the three traces that agree in D2. Equality of expansion
is equivalent to equality of the area radius derivative since E agrees. -/
structure Seam (P Q : Piece) (T : V3 → ℝ) (ω : Angle) : Prop where
  coframe : P.M ω (T (sky ω)) = Q.M ω (T (sky ω))
  expansion : (P.B ω (T (sky ω))).trace = (Q.B ω (T (sky ω))).trace
  connection : graph P T ω = graph Q T ω


structure Datum where
  T : V3 → ℝ
  time : ContDiff ℝ 2 T
  positive : ∀ x ∈ S2, 0 < T x
  inside : Piece
  outside : Piece
  G : V3 → Endo
  endCondition : EndCondition outside G
  p : V3 → ℝ
  pressure : Continuous p
  lower : ∀ ω s, s ∈ Icc 0 (T (sky ω)) → inside.Constraint ω s
  upper : ∀ ω s, T (sky ω) ≤ s → outside.Constraint ω s
  incoming : ∀ ω s, s ∈ Ioo 0 (T (sky ω)) → inside.MomentumLaw ω s
  outgoing : ∀ ω s, T (sky ω) < s → outside.MomentumLaw ω s
  transmission : ∀ ω, Seam inside outside T ω

namespace Datum

variable (S : Datum)

def atPoint (z : Base) := if z.1 ≤ S.T z.2 then S.inside else S.outside
def piece (ω : Angle) (s : ℝ) := S.atPoint (s,sky ω)
def u (x : V3) := Screen.tr x (S.G x) / 2

lemma time_pos (ω : Angle) : 0 < S.T (sky ω) :=
  S.positive _ (nVec_dot_self _ _)

lemma delay : ContDiff ℝ 2 S.u :=
  (Screen.tr_smooth contDiff_id S.endCondition.smooth).div_const _

lemma active {ω : Angle} {s : ℝ} (hs : 0 ≤ s) : (S.piece ω s).Constraint ω s := by
  unfold piece atPoint
  split
  · exact S.lower _ _ ⟨hs,by assumption⟩
  · exact S.upper _ _ (le_of_not_ge (by assumption))


lemma piece_left {ω : Angle} {s : ℝ} (hs : s ≤ S.T (sky ω)) :
    S.piece ω s = S.inside := ite_eq_left hs

lemma piece_right {ω : Angle} {s : ℝ} (hs : S.T (sky ω) < s) :
    S.piece ω s = S.outside := ite_eq_right hs.not_ge

lemma piece_near {ω : Angle} {s : ℝ} (hs : s ≠ S.T (sky ω)) :
    ∀ᶠ t in 𝓝 s, S.piece ω t = S.piece ω s := by
  rcases lt_or_gt_of_ne hs with h|h
  · filter_upwards [Iio_mem_nhds h] with t ht
    rw [S.piece_left (le_of_lt ht),S.piece_left h.le]
  filter_upwards [Ioi_mem_nhds h] with t ht
  rw [S.piece_right ht,S.piece_right h]

lemma open_part {ω : Angle} {s : ℝ} (hs : 0 < s) (hn : s ≠ S.T (sky ω)) :
    (S.piece ω s).MomentumLaw ω s := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [S.piece_left h.le]
    exact S.incoming _ _ ⟨hs,h⟩
  rw [S.piece_right h]
  exact S.outgoing _ _ h

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
