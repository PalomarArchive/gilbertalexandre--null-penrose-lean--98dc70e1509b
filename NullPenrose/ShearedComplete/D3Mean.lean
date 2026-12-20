module

public import NullPenrose.ShearedComplete.D3Comparison

/-!
# Averaging the complete comparison identity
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


namespace Complete

/-- The analytic facts needed for sky averaging. They are independent of
the optical and energy inequalities, and will be proved by angular transport. -/
structure Cancellation (S : Complete) : Prop where
  initial : Continuous (fun ω => (S.X ω).ρ 0)
  slow : S.Slow
  radial : ∀ Z ω, IntegrableOn (S.angular Z ω) (Ioi 0)
  zero : ∀ Z, HasMean (fun ω => ∫ t in Ioi (0:ℝ), S.angular Z ω t) 0

variable {S : Complete} {Z : Test uncharged} {ζ : ℂ}

lemma area_mean (hc : S.Cancellation) :
    HasMean (fun ω => (S.X ω).ρ 0) (S.area ^ 2) := by
  refine ⟨integrable_skyProb hc.initial.continuousOn,?_⟩
  exact (Real.sq_sqrt (integral_nonneg (fun ω => ((S.X ω).ρ_pos le_rfl).le))).symm

lemma lower_integrable (hc : S.Cancellation) (hl : S.Laws) : Integrable S.lower skyProb :=
  integrable_skyProb ((hc.initial.mul (hl.hp.comp continuous_nVec)).continuousOn)

lemma mean_u (S : Complete) :
    HasMean (fun ω => (S.X ω).u) (∫ ω, (S.X ω).u ∂skyProb) := by
  refine ⟨?_,rfl⟩
  simp_rw [S.radius]
  exact integrable_skyProb (S.delay.continuous.comp continuous_nVec).continuousOn

def InitialPressure (S : Complete) := ∀ x ∈ S2, 0 ≤ S.p x

lemma lower_nonneg (hp : S.InitialPressure) (ω : Angle) : 0 ≤ S.lower ω :=
  mul_nonneg ((S.X ω).ρ_pos le_rfl).le (hp _ (nVec_dot_self _ _))

lemma mismatch_nonneg (S : Complete) (Z : Test uncharged) :
    0 ≤ (Z.a-S.area)^2/(2*Z.a) :=
  div_nonneg (sq_nonneg _) (mul_pos (by norm_num) Z.ha).le

lemma fitnorm_nonneg (Z : Test uncharged) (ζ : ℂ) :
    0 ≤ Z.a/2 * Complex.normSq ζ :=
  mul_nonneg (half_pos Z.ha).le (Complex.normSq_nonneg _)

namespace Matched

variable (hf : S.Matched Z ζ)

include hf

lemma meanDifference :
    HasMean (fun ω => (S.beam Z ω).c - (S.beam Z ω).u) 0 := by
  have hc : HasMean (fun ω => c uncharged Z.a (Z.y (sky ω))) (mean S.u) :=
    ⟨integrable_skyProb Z.c_cont.continuousOn,hf.fit⟩
  have hu : HasMean (fun ω => S.u (sky ω)) (mean S.u) :=
    ⟨integrable_skyProb (S.delay.continuous.comp continuous_nVec).continuousOn,rfl⟩
  exact (hc.sub hu).congr (fun ω => by rw [S.beam_c,show (S.beam Z ω).u = S.u (sky ω) from S.radius ω]) (sub_self _)

lemma meanPair :
    HasMean (fun ω => pair ζ (S.beam Z ω).PCfar) 0 := by
  have hr := (hf.meanDifference.sub (Z.meanDiv.scale (1/2))).scale ζ.re
  have hi := Z.meanCurl.scale (ζ.im/2)
  refine (hr.sub hi).congr (fun ω => ?_) (by ring)
  change _ = pair ζ (((_ - _ : ℝ) : ℂ) - Matrix2x2.plus (Z.H ω))
  rw [Z.plus_H]
  simp [pair]
  ring


lemma meanFar :
    HasMean (fun ω => (S.beam Z ω).operatorFar - (S.beam Z ω).loss +
      (S.beam Z ω).u)
      ((1-uncharged.val^2)*Z.a/2 + mass2 uncharged Z.a/2 * Complex.normSq ζ) := by
  have hb : HasMean Z.correction 0 := Z.bochner
  have ht := ((HasMean.const ((1-uncharged.val^2)*Z.a/2)).add hb).sub Z.meanDiv
  have hd := (hf.meanDifference.add (HasMean.const (mass2 uncharged Z.a/2))).scale (Complex.normSq ζ)
  refine ((ht.add hd).add (hf.meanPair.scale 2)).congr (fun ω => ?_) (by ring)
  rw [Beam.operatorFar,hf.plus ω,S.beam_c,S.beam_L,Test.correction]
  have he : (S.beam Z ω).H = Z.H ω := rfl
  rw [he,Z.plus_H,show (S.beam Z ω).mass = mass2 uncharged Z.a from rfl,
    show (S.beam Z ω).θ = uncharged from rfl,show (S.beam Z ω).a = Z.a from rfl]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.I_re]
  ring




theorem meanGap (hl : S.Laws) (hc : S.Cancellation) :
    HasMean (S.gap Z)
      ((∫ ω, (S.X ω).u ∂skyProb) + (∫ ω, S.cost ω ∂skyProb) -
        (Z.a^2 + S.area^2)/(2*Z.a) - Z.a/2 * Complex.normSq ζ) := by
  have hp : HasMean S.cost (∫ ω, S.cost ω ∂skyProb) := ⟨hl.angular,rfl⟩
  refine ((((S.mean_u.add hp).sub (hc.zero Z)).sub hf.meanFar).sub
    ((area_mean hc).scale (1/(2*Z.a)))).congr (fun ω => ?_) ?_
  · rw [show (S.beam Z ω).u = (S.X ω).u from rfl]
    linear_combination (S.radial Z ω hl hc.slow (hc.radial Z ω)).2
  · rw [mass2,show uncharged.val = 0 from rfl]
    field_simp [Z.ha.ne']
    ring

theorem squares (hl : S.Laws) (hc : S.Cancellation) :
    Integrable (S.gap Z) skyProb ∧
    (∀ ω, IntegrableOn (S.remainder Z ω) (Ioi 0)) ∧
    2*S.energy - S.area =
      (Z.a-S.area)^2/(2*Z.a) + Z.a/2 * Complex.normSq ζ +
        ∫ ω, S.lower ω + S.gap Z ω ∂skyProb := by
  obtain ⟨hi,he⟩ := hf.meanGap hl hc
  refine ⟨hi,fun ω => (S.radial Z ω hl hc.slow (hc.radial Z ω)).1,?_⟩
  rw [integral_add (lower_integrable hc hl) hi,he,energy]
  field_simp [Z.ha.ne']
  ring


theorem bound (hl : S.Laws) (hc : S.Cancellation) (hp : S.InitialPressure) :
    S.area ≤ 2*S.energy := by
  rw [← sub_nonneg,(hf.squares hl hc).2.2]
  exact add_nonneg (add_nonneg (S.mismatch_nonneg Z) (fitnorm_nonneg Z ζ))
    (integral_nonneg (fun ω => add_nonneg (lower_nonneg hp ω) (S.gap_nonneg Z ω hl)))


theorem gap_zero (hl : S.Laws) (hc : S.Cancellation) (hp : S.InitialPressure)
    (he : 2*S.energy = S.area) :
    Z.a = S.area ∧ ζ = 0 ∧ (∀ x ∈ S2, S.p x = 0) ∧ ∀ᵐ ω ∂skyProb, S.gap Z ω = 0 := by
  obtain ⟨hi,_,hh⟩ := hf.squares hl hc
  rw [he,sub_self,integral_add (lower_integrable hc hl) hi] at hh
  have hg := fun ω => S.gap_nonneg Z ω hl
  have hn : 0 ≤ ∫ ω, S.gap Z ω ∂skyProb := integral_nonneg hg
  have ht : 0 ≤ ∫ ω, S.lower ω ∂skyProb := integral_nonneg (lower_nonneg hp)
  have hs := S.mismatch_nonneg Z
  have hz := fitnorm_nonneg Z ζ
  refine ⟨?_,?_,?_,(integral_eq_zero_iff_of_nonneg hg hi).mp (by linarith)⟩
  · have h : (Z.a-S.area)^2/(2*Z.a) = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right
      (mul_pos (by norm_num) Z.ha).ne'))
  · have h : Z.a/2 * Complex.normSq ζ = 0 := by linarith
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (half_pos Z.ha).ne')
  · intro x hx
    refine sky_zero hl.hp ?_ hx
    filter_upwards [(integral_eq_zero_iff_of_nonneg (lower_nonneg hp)
      (lower_integrable hc hl)).mp (by linarith)] with ω h
    exact (mul_eq_zero.mp h).resolve_left ((S.X ω).ρ_pos le_rfl).ne'

end Matched

end Complete

end RN


end

end NullPenrose.ShearedFit
