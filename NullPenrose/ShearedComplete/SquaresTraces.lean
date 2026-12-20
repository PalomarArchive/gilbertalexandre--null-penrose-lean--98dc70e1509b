module

public import NullPenrose.ShearedComplete.SquaresJacobi

/-!
# Pointwise equality conditions on both closed branches

Vanishing of the comparison operator forces the ordinary second
derivative equation through both one-sided traces and continuity
of the coframe velocity at the break.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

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

variable (S : Datum) (Z : Test uncharged) (ω : Angle)

lemma velocity_deriv {s : ℝ} (hn : s ≠ S.T (sky ω)) (i j : Fin 2) :
    HasDerivAt (fun t => (S.complete.beam Z ω).Dm t i j)
      (Turn.matrix (Z.angle ω) ((S.piece ω s).N ω s) i j) s := by
  apply ((S.piece ω s).turned_dV ω (Z.angle ω) s i j).congr_of_eventuallyEq
  filter_upwards [S.piece_near hn] with t ht
  rw [S.beam_velocity,ht]

lemma forcing_eq (s : ℝ) :
    let N := S.complete.beam Z ω
    let M := Turn.matrix (Z.angle ω) ((S.piece ω s).M ω s)
    (-forcing (N.M s) (N.Λ s) (N.C s) (N.t s)) =
      Matrix.of ![N.Λ s • M 0, -(N.Λ s) • M 1] := by
  ext i j
  fin_cases i <;> simp [forcing,insertRow,S.complete.beam_t,S.complete.beam_M,
    show S.complete.X = S.X from rfl,S.X_M]

lemma jacobi_iff :
    (S.complete.beam Z ω).MatchedJacobi ↔
      S.inside.V ω (S.T (sky ω)) = S.outside.V ω (S.T (sky ω)) ∧
      (∀ s ∈ Icc 0 (S.T (sky ω)),
        S.inside.jacobi ω (Z.angle ω) (S.complete.beam Z ω).Λ s) ∧
      (∀ s ∈ Ici (S.T (sky ω)),
        S.outside.jacobi ω (Z.angle ω) (S.complete.beam Z ω).Λ s) := by
  rw [Beam.MatchedJacobi,S.jump_zero]
  apply and_congr_right
  intro _
  let N := S.complete.beam Z ω
  have hp := S.time_pos ω
  constructor
  · intro he
    have hg (s : ℝ) (hs : 0 < s) (hn : s ≠ S.T (sky ω)) :
        (S.piece ω s).jacobi ω (Z.angle ω) N.Λ s := by
      refine Eq.trans ?_ (S.forcing_eq Z ω s)
      ext i j
      exact (S.velocity_deriv Z ω hn i j).unique (he s hs hn i j)
    constructor
    · apply S.inside.jacobi_closure ω _ N.Λ_cont Icc_subset_Ici_self
        Ioo_subset_Icc_self (closure_Ioo hp.ne).ge
      intro s hs
      have hh := hg s hs.1 hs.2.ne
      rwa [S.piece_left hs.2.le] at hh
    apply S.outside.jacobi_closure ω _ N.Λ_cont (Ici_subset_Ici.mpr hp.le)
      Ioi_subset_Ici_self (closure_Ioi _).ge
    intro s hs
    have hh := hg s (hp.trans hs) (ne_of_gt hs)
    rwa [S.piece_right hs] at hh
  rintro ⟨hi,ho⟩ s hs hn i j
  have hj : (S.piece ω s).jacobi ω (Z.angle ω) N.Λ s := by
    rcases lt_or_gt_of_ne (show s ≠ S.T (sky ω) from hn) with h|h
    · rw [S.piece_left h.le]
      exact hi s ⟨hs.le,h.le⟩
    rw [S.piece_right h]
    exact ho s h.le
  exact (S.velocity_deriv Z ω hn i j).congr_deriv
    (congrArg (fun M : M2 => M i j) (hj.trans (S.forcing_eq Z ω s).symm))

end Datum

end D2

end RN

end

end NullPenrose.ShearedFit
