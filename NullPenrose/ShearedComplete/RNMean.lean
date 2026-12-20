module

public import NullPenrose.ShearedComplete.RNAngularIntegral
public import NullPenrose.ShearedComplete.RNBochner
public import NullPenrose.Restart.Angular

/-!
# Mean values of the terms in the charged squares identity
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


def HasMean (f : Angle → ℝ) (a : ℝ) :=
  Integrable f skyProb ∧ (∫ ω, f ω ∂skyProb) = a

namespace HasMean

variable {f g : Angle → ℝ} {a b : ℝ}

lemma const (a : ℝ) : HasMean (fun _ => a) a := by
  refine ⟨integrable_const _,?_⟩
  simp

lemma add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun ω => f ω + g ω) (a+b) :=
  ⟨hf.1.fun_add hg.1,(integral_add hf.1 hg.1).trans (by rw [hf.2,hg.2])⟩

lemma sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun ω => f ω - g ω) (a-b) :=
  ⟨hf.1.sub hg.1,(integral_sub hf.1 hg.1).trans (by rw [hf.2,hg.2])⟩

lemma scale (c : ℝ) (hf : HasMean f a) :
    HasMean (fun ω => c * f ω) (c*a) :=
  ⟨hf.1.const_mul _,(integral_const_mul c f).trans (by rw [hf.2])⟩

lemma congr (hf : HasMean f a) (he : ∀ ω, f ω = g ω) (hab : a = b) :
    HasMean g b := funext he ▸ hab ▸ hf

end HasMean


lemma meanArea (S : Physical) :
    HasMean (fun ω => (S.X ω).r 0 ^ 2) (S.aC ^ 2) := by
  refine ⟨S.area_integrable,?_⟩
  exact (Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))).symm

lemma meanU (S : Physical) :
    HasMean (fun ω => (S.X ω).u) (∫ ω, (S.X ω).u ∂skyProb) := by
  refine ⟨?_,rfl⟩
  simp_rw [S.radius]
  exact integrable_skyProb (S.delay.continuous.comp continuous_nVec).continuousOn

lemma meanShift (S : Physical) (τ : ℝ) :
    mean (shifted S τ) = (∫ ω, (S.X ω).u ∂skyProb) + τ := by
  have he := ((meanU S).add (HasMean.const τ)).2
  simp_rw [S.radius] at he ⊢
  exact he

namespace Test

variable {θ : Voltage} (Z : Test θ)

lemma meanDiv :
    HasMean (fun ω => divS Z.b ω.1 ω.2) 0 :=
  ⟨integrable_skyProb (continuous_divS (Z.hb.of_le (by norm_num))).continuousOn,
    integral_divS_skyProb (Z.hb.of_le (by norm_num)) Z.htan⟩

lemma meanCurl :
    HasMean (fun ω => curlS Z.b ω.1 ω.2) 0 :=
  ⟨integrable_skyProb (continuous_curlS (Z.hb.of_le (by norm_num))).continuousOn,
    integral_curlS_skyProb (Z.hb.of_le (by norm_num))⟩

lemma c_cont :
    Continuous (fun ω => c θ Z.a (Z.y (sky ω))) := by
  have hy : Continuous (fun ω => Z.y (sky ω)) := Z.smooth_y.continuous.comp continuous_nVec
  exact continuous_iff_continuousAt.mpr fun ω =>
    (Z.domain ω).smooth_c.continuousAt.comp (f := fun ω => (Z.a,Z.y (sky ω)))
      (continuousAt_const.prodMk (hy.continuousAt (x := ω)))

lemma plus_H (ω : Angle) :
    plus (Z.H ω) = ((divS Z.b ω.1 ω.2 / 2 : ℝ) : ℂ) +
      ((curlS Z.b ω.1 ω.2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [H,plus_Hadapt,plus_Hframe]


lemma meanLower (S : Physical) (A : Current) {τ : ℝ} (hτ : 0 ≤ τ)
    (hcut : τ = 0 ∨ θ.val = 1) :
    HasMean (fun ω => (1-θ.val^2)*(Z.beam S A hτ ω).ρ 0/(2*Z.a))
      ((1-θ.val^2)*S.aC^2/(2*Z.a)) := by
  rcases hcut with h|h
  · subst τ
    refine ((meanArea S).scale ((1-θ.val^2)/(2*Z.a))).congr (fun ω => ?_) (by ring)
    rw [Z.beam_ρ S A hτ ω le_rfl,volume,zero_add]
    ring
  · simpa only [h,one_pow,sub_self,zero_mul,zero_div] using HasMean.const 0

lemma meanBeam (S : Physical) (A : Current) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasMean (fun ω => (Z.beam S A hτ ω).u) ((∫ ω, (S.X ω).u ∂skyProb) + τ) :=
  ((meanU S).add (HasMean.const τ)).congr (fun ω => (motion S τ hτ ω).u.symm) rfl

end Test


namespace Fitted

variable {θ : Voltage} {S : Physical} {A : Current} {τ : ℝ} {hτ : 0 ≤ τ}
  {Z : Test θ} {ζ : ℂ} (hf : Fitted S A hτ Z ζ)

include hf

lemma meanDifference :
    HasMean (fun ω => (Z.beam S A hτ ω).c - (Z.beam S A hτ ω).u) 0 := by
  have hc : HasMean (fun ω => c θ Z.a (Z.y (sky ω))) (mean (shifted S τ)) :=
    ⟨integrable_skyProb Z.c_cont.continuousOn,hf.fit⟩
  have hu : HasMean (fun ω => shifted S τ (sky ω)) (mean (shifted S τ)) :=
    ⟨integrable_skyProb ((shift_smooth S τ).continuous.comp continuous_nVec).continuousOn,rfl⟩
  exact (hc.sub hu).congr (fun ω => by rw [Z.beam_c,Z.beam_u]) (sub_self _)

lemma meanPair :
    HasMean (fun ω => pair ζ (Z.beam S A hτ ω).PCfar) 0 := by
  have hr := (hf.meanDifference.sub (Z.meanDiv.scale (1/2))).scale ζ.re
  have hi := Z.meanCurl.scale (ζ.im/2)
  refine (hr.sub hi).congr (fun ω => ?_) (by ring)
  change _ = pair ζ (((_ - _ : ℝ) : ℂ) - Matrix2x2.plus (Z.H ω))
  rw [Z.plus_H]
  simp [pair]
  ring


lemma meanFar :
    HasMean (fun ω => (Z.beam S A hτ ω).operatorFar - (Z.beam S A hτ ω).loss +
      (Z.beam S A hτ ω).u)
      ((1-θ.val^2)*Z.a/2 + mass2 θ Z.a/2 * Complex.normSq ζ) := by
  have hb : HasMean Z.correction 0 := Z.bochner
  have ht := ((HasMean.const ((1-θ.val^2)*Z.a/2)).add hb).sub Z.meanDiv
  have hd := (hf.meanDifference.add (HasMean.const (mass2 θ Z.a/2))).scale (Complex.normSq ζ)
  refine ((ht.add hd).add (hf.meanPair.scale 2)).congr (fun ω => ?_) (by ring)
  rw [Beam.operatorFar,hf.plus ω,Z.beam_c,Z.beam_L,Test.correction]
  have he : (Z.beam S A hτ ω).H = Z.H ω := rfl
  rw [he,Z.plus_H,show (Z.beam S A hτ ω).mass = mass2 θ Z.a from rfl,
    show (Z.beam S A hτ ω).θ = θ from rfl,show (Z.beam S A hτ ω).a = Z.a from rfl]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.I_re]
  ring


lemma meanGap {Q : ℝ} (hcut : τ = 0 ∨ θ.val = 1) (hl : A.Laws S τ Z Q) :
    HasMean (Z.gap S A hτ)
      ((∫ ω, (S.X ω).u ∂skyProb) + τ +
        (∫ ω, (∫ s in Ioi (0:ℝ), A.price S τ ω s) ∂skyProb) - 2*θ.val*Q -
        (1-θ.val^2)*(Z.a^2 + S.aC^2)/(2*Z.a) - mass2 θ Z.a/2 * Complex.normSq ζ) := by
  have hp : HasMean (fun ω => ∫ s in Ioi (0:ℝ), A.price S τ ω s)
      (∫ ω, (∫ s in Ioi (0:ℝ), A.price S τ ω s) ∂skyProb) := ⟨hl.angular,rfl⟩
  have hw : HasMean (fun ω => ∫ s in Ioi (0:ℝ), A.payment S τ ω Z s)
      (2*θ.val*Q) := ⟨hl.skyWork,hl.charge⟩
  have hd : HasMean (Z.skyTerm S τ) 0 := Z.sky_cancellation S τ hτ
  have hu := Z.meanBeam S A hτ
  refine (((((hu.add hp).sub hw).sub hd).sub hf.meanFar).sub
    (Z.meanLower S A hτ hcut)).congr (fun ω => ?_) ?_
  · rw [Test.gap]
    linear_combination (Z.radial S A hτ ω hl).2
  · field_simp [Z.ha.ne']
    ring

end Fitted

end RN


end

end NullPenrose.ShearedFit
