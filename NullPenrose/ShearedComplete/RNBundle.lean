module

public import NullPenrose.ShearedComplete.RNBeam
public import NullPenrose.ShearedComplete.RNProfiles
public import NullPenrose.Restart.Motion

/-!
# From the translated finite data to charged generator tests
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

namespace Test

variable {θ : Voltage} (Z : Test θ) (S : Physical) (A : Current)
  {τ : ℝ} (hτ : 0 ≤ τ) (ω : Angle)

lemma d_sq : Z.d ω ^ 2 = Z.y (sky ω) := Real.sq_sqrt (dot_self_nonneg' _)

def beam : Beam where
  θ := θ
  a := Z.a
  d := Z.d ω
  H := Z.H ω
  hd := Real.sqrt_nonneg _
  h := by rw [Z.d_sq]; exact Z.domain ω
  X := D3Ray.appended (Turn.ray (Z.angle ω) (motion S τ hτ ω).X)
  inner s := if τ < (S.X ω).T then project (Z.basis ω) (A.star (τ+s,sky ω)) else 0
  hi := by
    by_cases ht : τ < (S.X ω).T
    · simp only [ite_eq_left ht]
      apply continuous_pi
      intro i
      exact (A.smooth.continuous.comp
        ((continuous_const.add continuous_id).prodMk continuous_const)).dotProduct continuous_const
    · simp only [ht, ite_false]; exact continuous_const

lemma beam_M {s : ℝ} (hs : 0 ≤ s) :
    (Z.beam S A hτ ω).M s = Current.active S τ ω Z s := by
  change E (Turn.ray (Z.angle ω) (motion S τ hτ ω).X) s = _
  rw [turn_E,(motion S τ hτ ω).coframe s hs]
  rfl

lemma beam_u : (Z.beam S A hτ ω).u = shifted S τ (sky ω) :=
  (motion S τ hτ ω).u.trans (congrArg (fun u => u+τ) (S.radius ω))

lemma beam_t {s : ℝ} (hs : 0 ≤ s) :
    (Z.beam S A hτ ω).t s = A.rotated S τ ω Z s := by
  by_cases ht : τ < (S.X ω).T
  · have he : (Z.beam S A hτ ω).T = (S.X ω).T - τ := (motion S τ hτ ω).graph ht
    simp only [Beam.t,he,lt_sub_iff_add_lt',Current.rotated]
    simp only [beam,ite_eq_left ht,TailCurrent.empty]
  have hn : ¬ τ+s < (S.X ω).T := by linarith
  simp [Beam.t,Current.rotated,beam,ht,hn,TailCurrent.empty]

lemma beam_y : (Z.beam S A hτ ω).y = Z.y (sky ω) := Z.d_sq ω

lemma beam_c : (Z.beam S A hτ ω).c = c θ Z.a (Z.y (sky ω)) := by
  rw [Beam.c,Z.beam_y]; rfl

lemma beam_L : (Z.beam S A hτ ω).L = Lker θ Z.a (Z.y (sky ω)) := by
  rw [Beam.L,Z.beam_y]; rfl

lemma beam_ρ {s : ℝ} (hs : 0 ≤ s) :
    (Z.beam S A hτ ω).ρ s = volume S τ ω s := by
  let B := Z.beam S A hτ ω
  change B.X.ρ s = _
  rw [← B.X.r_sq hs, volume]
  change (Turn.ray (Z.angle ω) (motion S τ hτ ω).X).r s ^ 2 = _
  rw [Turn.ray_r,(motion S τ hτ ω).trace s hs]

end Test

structure Fitted {θ : Voltage} (S : Physical) (A : Current) {τ : ℝ} (hτ : 0 ≤ τ)
    (Z : Test θ) (ζ : ℂ) : Prop where
  fit : (∫ ω, c θ Z.a (Z.y (sky ω)) ∂skyProb) = mean (shifted S τ)
  plus : ∀ ω, (Z.beam S A hτ ω).ζ = ζ

end RN


end

end NullPenrose.ShearedFit
