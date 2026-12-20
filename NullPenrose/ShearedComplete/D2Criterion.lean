module

public import NullPenrose.ShearedComplete.D2Price

/-!
# Rigidity on the two open branches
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


namespace Datum

variable (S : Datum)

lemma regularField {E : Type*} [TopologicalSpace E] {F : Piece → Base → E}
    (hc : ∀ P, Continuous (F P)) : S.layered.RegularField (fun z => F (S.atPoint z) z) := by
  intro ω s _ hn
  change s ≠ S.T (sky ω) at hn
  have hT := S.time.continuous.comp (continuous_snd (X := ℝ))
  rcases lt_or_gt_of_ne hn with h|h
  · refine ((hc S.inside).continuousAt.congr ?_).continuousWithinAt
    have hu : IsOpen {z : Base | z.1 < S.T z.2} := isOpen_lt continuous_fst hT
    filter_upwards [hu.mem_nhds (show (s,sky ω) ∈ _ from h)] with z hz
    rw [atPoint,ite_eq_left (le_of_lt hz)]
  refine ((hc S.outside).continuousAt.congr ?_).continuousWithinAt
  have hu : IsOpen {z : Base | S.T z.2 < z.1} := isOpen_lt hT continuous_fst
  filter_upwards [hu.mem_nhds (show (s,sky ω) ∈ _ from h)] with z hz
  rw [atPoint,ite_eq_right (not_le_of_gt hz)]

lemma current_cont (ω : Angle) :
    ContinuousOn (fun s => S.complete.Jm (s,sky ω)) (S.layered.interior ω) :=
  S.layered.along ω (S.regularField (F := Piece.Jm) Piece.current)

lemma j_cont (ω : Angle) : ContinuousOn (S.X ω).j (S.layered.interior ω) := by
  intro s hs
  refine (((S.piece ω s).focus_cont ω (S.active hs.1.le)).congr ?_).continuousWithinAt
  filter_upwards [S.piece_near (ω := ω) (s := s) hs.2] with t ht
  change (S.piece ω s).j ω t = (S.piece ω t).j ω t
  rw [ht]

def equality (Z : Test uncharged) (ω : Angle) :=
  (S.complete.beam Z ω).moment = 0 ∧
    (S.complete.beam Z ω).MatchedJacobi ∧ ∀ s, 0 < s → s ≠ S.T (sky ω) →
      (S.X ω).j s = 0 ∧ S.complete.e (s,sky ω) = 0 ∧
        S.complete.mixed ω s = 0 ∧ S.complete.Aligned Z ω s


theorem iff_open (hp : ∀ x ∈ S2, 0 ≤ S.p x) {Z : Test uncharged} {ζ : ℂ}
    (hf : S.complete.Matched Z ζ) :
    2*S.complete.energy = S.complete.area ↔
      Z.a = S.complete.area ∧ ζ = 0 ∧ (∀ x ∈ S2, S.p x = 0) ∧ ∀ ω, S.equality Z ω := by
  refine (S.layered.iff_all S.laws hp
    (S.regularField (F := Piece.W) fun P => P.connection.continuous)
    (S.regularField (F := Piece.e) Piece.energy) S.j_cont S.current_cont hf).trans ?_
  simp only [equality,Layered.interior,mem_ofPred_eq,and_imp]
  rfl

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
