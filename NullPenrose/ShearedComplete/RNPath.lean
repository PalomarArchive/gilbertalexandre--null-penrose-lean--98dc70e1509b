module

public import NullPenrose.ShearedComplete.RNConnection

/-!
# The carrier of a translated physical generator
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


lemma vec_continuous (a : ℝ) : Continuous (Turn.vec a) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp only [Turn.vec_zero,Turn.vec_one,Fin.zero_eta,Fin.mk_one] <;> fun_prop

namespace Test

variable {θ : Voltage} (Z : Test θ) (S : Physical) (A : Current)
  {τ : ℝ} (hτ : 0 ≤ τ) (ω : Angle) {s : ℝ}

lemma beam_generator (s : ℝ) :
    (Z.beam S A hτ ω).A s = Turn.matrix (Z.angle ω) (expansion (motion S τ hτ ω).X s) :=
  turn_expansion (Z.angle ω) (motion S τ hτ ω).X s

lemma beam_frame (s : ℝ) :
    (Z.beam S A hτ ω).M s = Turn.matrix (Z.angle ω) (E (motion S τ hτ ω).X s) :=
  turn_E (Z.angle ω) (motion S τ hτ ω).X s

lemma beam_ne (hs : 0 < s) (hn : s ≠ (Z.beam S A hτ ω).T) :
    τ+s ≠ (S.X ω).T := by
  intro he
  have ht : τ < (S.X ω).T := by linarith
  apply hn
  change s = (motion S τ hτ ω).X.T
  rw [(motion S τ hτ ω).graph ht]
  linarith

lemma beam_j (hs : 0 < s) (hn : s ≠ (Z.beam S A hτ ω).T) :
    (Z.beam S A hτ ω).j s = (S.X ω).j (τ+s) :=
  (motion S τ hτ ω).focus s hs (Z.beam_ne S A hτ ω hs hn)

/-- Rotation is applied to the entire translated momentum identity, including
the trace from the affine side and the mixed current. -/
def carrier : Carrier (Z.beam S A hτ ω) where
  W s := Turn.vec (Z.angle ω) (w S τ ω s)
  Jm s := Turn.vec (Z.angle ω) (mixed S τ ω s)
  columns s := Turn.vec (Z.angle ω) (col S τ ω s)
  γ s := Turn.vec (Z.angle ω) (flux S τ ω s)
  hγ s hs := by
    rw [Z.beam_M S A hτ ω hs,Current.active,Turn.vec_P,flux,Turn.vec_sub]
  continuous := (vec_continuous _).comp_continuousOn (motion S τ hτ ω).continuous
  momentum s hs hn i := by
    have hd := Turn.vec_deriv (Z.angle ω) ((motion S τ hτ ω).momentum s hs hn) i
    refine hd.congr_deriv ?_
    change Turn.vec (Z.angle ω) (expansion (motion S τ hτ ω).X s *ᵥ total S τ ω s -
      P (E (motion S τ hτ ω).X s) (mixed S τ ω s)) i = _
    rw [Turn.vec_sub,Pi.sub_apply,Z.beam_generator,Z.beam_frame,Turn.vec_P,Turn.vec_P,
      ← Turn.vec_add,Turn.matrix_vec,total,(motion S τ hτ ω).coframe s hs.le]
  decay := by
    have h := ((vec_continuous (Z.angle ω)).tendsto _).comp (motion S τ hτ ω).decay
    simpa only [Turn.vec,Matrix.mulVec_zero,Function.comp_def] using h
  slow i := by
    refine ((tendsto_const_nhds
      (x := Turn.vec (Z.angle ω) (project (axes ω) (tgrad S.u (sky ω))) i)).div_atTop
        tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop ((S.X ω).T - τ)] with t ht
    simp [col,show ¬ τ+t < (S.X ω).T by linarith]


lemma carrier_price (hs : 0 ≤ s) :
    sq (P ((Z.beam S A hτ ω).M s) ((Z.carrier S A hτ ω).W s)) /
      (Z.beam S A hτ ω).ρ s + (Z.beam S A hτ ω).ρ s * A.e S τ ω s =
      A.price S τ ω s := by
  rw [Z.beam_M S A hτ ω hs,Z.beam_ρ S A hτ ω hs,Current.active]
  simp only [carrier,Turn.vec_P,sq,Turn.vec_norm,Current.price,kinetic]

def excess (s : ℝ) :=
  let N := Z.beam S A hτ ω
  A.excess S τ ω Z s (N.IX s) (N.π₀ s)

lemma carrier_excess (hs : 0 < s) (hn : s ≠ (Z.beam S A hτ ω).T) :
    (Z.carrier S A hτ ω).terms s (A.e S τ ω s) =
      Z.excess S A hτ ω s + A.payment S τ ω Z s := by
  rw [Current.payment,Z.φ_grad ω hs.le]
  simp only [excess,Current.excess,Carrier.terms,Beam.Uvec,Beam.Y,Beam.row,Beam.q,
    Beam.F,Beam.G,Beam.l,Beam.C,Beam.r,Z.beam_M S A hτ ω hs.le,Z.beam_t S A hτ ω hs.le,
    Z.beam_j S A hτ ω hs hn,Z.beam_y,sub_add_cancel]
  rfl


/-- The full radial density after subtracting electric work. -/
def remainder (s : ℝ) :=
  let N := Z.beam S A hτ ω
  (Z.carrier S A hτ ω).square s + N.dir s + N.optical s + Z.excess S A hτ ω s

lemma remainder_nonneg {Q : ℝ} (hl : A.Laws S τ Z Q)
    (hs : 0 < s) (hn : s ≠ (Z.beam S A hτ ω).T) :
    0 ≤ Z.remainder S A hτ ω s :=
  add_nonneg (add_nonneg (add_nonneg ((Z.carrier S A hτ ω).square_nonneg hs)
    ((Z.beam S A hτ ω).dir_nonneg hs)) ((Z.beam S A hτ ω).optical_nonneg hs))
      (hl.cone ω s hs (Z.beam_ne S A hτ ω hs hn) _ _)

/-- The differential charged identity on each smooth piece. -/
lemma charged_diff (hs : 0 < s) (hn : s ≠ (Z.beam S A hτ ω).T) :
    HasDerivAt (Z.carrier S A hτ ω).totalFlux
      (A.price S τ ω s - A.payment S τ ω Z s - (Z.carrier S A hτ ω).angular s -
        Z.remainder S A hτ ω s) s := by
  refine ((Z.carrier S A hτ ω).total_diff hs hn (A.e S τ ω s)).congr_deriv ?_
  rw [Z.carrier_price S A hτ ω hs.le,Z.carrier_excess S A hτ ω hs hn,remainder]
  ring

end Test

end RN


end

end NullPenrose.ShearedFit
