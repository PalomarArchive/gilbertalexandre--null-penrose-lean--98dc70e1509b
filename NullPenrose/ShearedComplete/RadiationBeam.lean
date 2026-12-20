module

public import NullPenrose.ShearedComplete.RadiationTail
public import NullPenrose.ShearedComplete.D3Comparison

/-!
# The complete radiative comparison in its adapted frame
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


namespace Radiation

variable (A : Radiation) (S : Complete) {θ : Voltage} (h : A.Regular)
  (Z : Test θ) (ω : Angle)

def beam : Beam where
  θ := θ
  a := Z.a
  d := Z.d ω
  H := Z.H ω
  hd := Real.sqrt_nonneg _
  h := by rw [Z.d_sq]; exact Z.domain ω
  X := (S.X ω).rotated (Z.angle ω)
  inner := A.rotated Z ω
  hi := (A.tail h Z ω).continuous
  tail := A.tail h Z ω

lemma beam_ρ (s : ℝ) : (A.beam S h Z ω).ρ s = (S.X ω).ρ s :=
  (S.X ω).rotated_ρ _ s

lemma beam_M (s : ℝ) :
    (A.beam S h Z ω).M s = Turn.matrix (Z.angle ω) ((S.X ω).M s) :=
  (S.X ω).rotated_M _ s

lemma beam_A (s : ℝ) :
    (A.beam S h Z ω).A s = Turn.matrix (Z.angle ω) ((S.X ω).A s) :=
  (S.X ω).rotated_A _ s

lemma beam_y : (A.beam S h Z ω).y = Z.y (sky ω) := Z.d_sq ω
lemma beam_c : (A.beam S h Z ω).c = c θ Z.a (Z.y (sky ω)) := by
  rw [Beam.c,A.beam_y]; rfl

lemma beam_L : (A.beam S h Z ω).L = Lker θ Z.a (Z.y (sky ω)) := by
  rw [Beam.L,A.beam_y]; rfl


lemma beam_t (s : ℝ) : (A.beam S h Z ω).t s = A.rotated Z ω s := by
  rw [Beam.t]; split <;> rfl

structure Matched (ζ : ℂ) : Prop where
  fit : (∫ ω, c θ Z.a (Z.y (sky ω)) ∂skyProb) = mean S.u
  plus : ∀ ω, (A.beam S h Z ω).ζ = ζ

end Radiation

end RN


end

end NullPenrose.ShearedFit
