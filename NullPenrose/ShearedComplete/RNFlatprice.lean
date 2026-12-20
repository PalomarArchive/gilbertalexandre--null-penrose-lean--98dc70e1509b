module

public import NullPenrose.ShearedComplete.RNMean
public import NullPenrose.Restart.Matching

/-!
# Charged squares and the extremal restart inequality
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


lemma voltage_nonneg (θ : Voltage) : 0 ≤ 1 - θ.val ^ 2 := by
  nlinarith [θ.property.1,θ.property.2]

lemma mass_pos (θ : Voltage) {a : ℝ} (ha : 0 < a) : 0 < mass2 θ a :=
  mul_pos (by positivity) ha

variable {θ : Voltage} {S : Physical} {A : Current} {τ Q : ℝ}
  {hτ : 0 ≤ τ} {Z : Test θ} {ζ : ℂ}

/-- The charged identity for every fitted pair. The initial-area square
is absent in the extremal case. The comparison mass is positive in both cases. -/
theorem squares_for (hf : Fitted S A hτ Z ζ) (hcut : τ = 0 ∨ θ.val = 1)
    (hl : A.Laws S τ Z Q) :
    Integrable (Z.gap S A hτ) skyProb ∧
    (∀ ω, IntegrableOn (Z.remainder S A hτ ω) (Ioi 0)) ∧
    (∫ ω, (S.X ω).u ∂skyProb) + τ +
        (∫ ω, (∫ s in Ioi (0:ℝ), A.price S τ ω s) ∂skyProb) -
      ((1-θ.val^2)*S.aC + 2*θ.val*Q) =
    (1-θ.val^2)*(Z.a-S.aC)^2/(2*Z.a) +
      mass2 θ Z.a/2 * Complex.normSq ζ + ∫ ω, Z.gap S A hτ ω ∂skyProb := by
  obtain ⟨hi,he⟩ := hf.meanGap hcut hl
  refine ⟨hi,fun ω => (Z.radial S A hτ ω hl).1,?_⟩
  unfold Test.gap at he ⊢
  rw [he]
  field_simp [Z.ha.ne']
  ring

/-- The charged comparison fitted to the measured sky, including a restart
beyond any subset of the graph at extremal voltage. -/
theorem squares (hτ : 0 ≤ τ) (hcut : τ = 0 ∨ θ.val = 1)
    (hl : ∀ Z : Test θ, A.Laws S τ Z Q) :
    ∃ (Z : Test θ) (ζ : ℂ), Fitted S A hτ Z ζ ∧
    Integrable (Z.gap S A hτ) skyProb ∧
    (∀ ω, IntegrableOn (Z.remainder S A hτ ω) (Ioi 0)) ∧
    (∫ ω, (S.X ω).u ∂skyProb) + τ +
        (∫ ω, (∫ s in Ioi (0:ℝ), A.price S τ ω s) ∂skyProb) -
      ((1-θ.val^2)*S.aC + 2*θ.val*Q) =
    (1-θ.val^2)*(Z.a-S.aC)^2/(2*Z.a) +
      mass2 θ Z.a/2 * Complex.normSq ζ + ∫ ω, Z.gap S A hτ ω ∂skyProb := by
  obtain ⟨Z,ζ,hf⟩ := fit S A hτ hcut
  exact ⟨Z,ζ,hf,squares_for hf hcut (hl Z)⟩


lemma shift_nonneg (Z : Test θ) (S : Physical) :
    0 ≤ (1-θ.val^2)*(Z.a-S.aC)^2/(2*Z.a) :=
  div_nonneg (mul_nonneg (voltage_nonneg θ) (sq_nonneg _))
    (mul_pos (by norm_num) Z.ha).le

lemma voltage_loss_nonneg (Z : Test θ) (ζ : ℂ) :
    0 ≤ mass2 θ Z.a/2 * Complex.normSq ζ :=
  mul_nonneg (half_pos (mass_pos θ Z.ha)).le (Complex.normSq_nonneg _)

/-- The flat price bound, also for every translated extremal comparison. -/
theorem flatprice (hτ : 0 ≤ τ) (hcut : τ = 0 ∨ θ.val = 1)
    (hl : ∀ Z : Test θ, A.Laws S τ Z Q) :
    (1-θ.val^2)*S.aC + 2*θ.val*Q ≤
      (∫ ω, (S.X ω).u ∂skyProb) + τ +
        ∫ ω, (∫ s in Ioi (0:ℝ), A.price S τ ω s) ∂skyProb := by
  obtain ⟨Z,ζ,_,_,_,he⟩ := squares hτ hcut hl
  rw [← sub_nonneg,he]
  exact add_nonneg (add_nonneg (shift_nonneg Z S) (voltage_loss_nonneg Z ζ))
    (integral_nonneg (fun ω => Z.gap_nonneg S A hτ ω (hl Z)))

/-- At equality the optical loss vanishes on almost every ray. -/
lemma Fitted.gap_zero (hf : Fitted S A hτ Z ζ)
    (hcut : τ = 0 ∨ θ.val = 1) (hl : A.Laws S τ Z Q)
    (he : (1-θ.val^2)*S.aC + 2*θ.val*Q =
      (∫ ω, (S.X ω).u ∂skyProb) + τ +
        ∫ ω, (∫ s in Ioi (0:ℝ), A.price S τ ω s) ∂skyProb) :
    ζ = 0 ∧ ∀ᵐ ω ∂skyProb, Z.gap S A hτ ω = 0 := by
  obtain ⟨hi,_,hh⟩ := squares_for hf hcut hl
  rw [he,sub_self] at hh
  have hg := Z.gap_nonneg S A hτ
  have hn : 0 ≤ ∫ ω, Z.gap S A hτ ω ∂skyProb := integral_nonneg (fun ω => hg ω hl)
  have hs := shift_nonneg Z S
  have hz := voltage_loss_nonneg Z ζ
  constructor
  · have hp : mass2 θ Z.a/2 * Complex.normSq ζ = 0 := by linarith
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left
      (half_pos (mass_pos θ Z.ha)).ne')
  · exact (integral_eq_zero_iff_of_nonneg (fun ω => hg ω hl) hi).mp (by linarith)

end RN


end

end NullPenrose.ShearedFit
