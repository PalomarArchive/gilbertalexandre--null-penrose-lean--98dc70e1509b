module

public import NullPenrose.ShearedComplete.FitGreen
public import NullPenrose.ShearedComplete.RNRigidity
public import NullPenrose.ShearedComplete.D3Comparison

/-!
# Uniqueness of the sphere div–curl inverse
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


namespace AngularRegularity

open NullPenrose.Potential.Schauder NullPenrose.SphereGreenOperator


lemma zero_vector {B : V3 → V3} (hB : ContDiff ℝ 2 B)
    (ht : ∀ x ∈ S2, B x ⬝ᵥ x = 0) (hd : ∀ a b, divS B a b = 0)
    (hc : ∀ a b, curlS B a b = 0) :
    ∀ x ∈ S2, B x = 0 := by
  let f (ω : Angle) := 2 * detS B ω.1 ω.2 - sqS B ω.1 ω.2
  have he : (∫ ω, f ω ∂skyProb) = 0 := bochner_integral hB ht
  have hi : Integrable f skyProb := by
    have hn : Continuous f := by
      simpa only [f,mul_zero,add_zero,mul_one] using
        (continuous_bochner_integrand (χ := fun _ => 1) (χ' := fun _ => 0)
          (U := Set.univ) hB (fun y _ => hasDerivAt_const y 1) continuousOn_const
          (fun _ _ => mem_univ _))
    exact integrable_skyProb hn.continuousOn
  have hs (ω : Angle) : 2 * detS B ω.1 ω.2 ≤ 0 := by
    rw [← det_Hframe,Matrix2x2.det_eq,plus_Hframe,hd,hc]
    simp [Complex.normSq_nonneg]
  have hn (ω : Angle) : f ω ≤ 0 :=
    sub_nonpos.mpr ((hs ω).trans (dot_self_nonneg' _))
  intro x hx
  have hg : ∀ᵐ ω ∂skyProb, B (sky ω) ⬝ᵥ B (sky ω) = 0 := by
    have hz : (∫ ω, -f ω ∂skyProb) = 0 := by rw [integral_neg,he,neg_zero]
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => neg_nonneg.mpr (hn ω))
      hi.neg).mp hz] with ω hw
    have hω : f ω = 0 := neg_eq_zero.mp hw
    exact le_antisymm ((sub_eq_zero.mp hω).symm.trans_le (hs ω)) (dot_self_nonneg' _)
  exact dotProduct_self_eq_zero.mp
    (sky_zero (hB.continuous.dotProduct hB.continuous) hg hx)


section Uniqueness

variable {θ : Voltage} {Z : Test θ} {f g : SF}

structure Source (Z : Test θ) (f g : SF) : Prop where
  divergence : ∀ ω : Angle, divS Z.b ω.1 ω.2 = f (skyPt ω)
  curl : ∀ ω : Angle, curlS Z.b ω.1 ω.2 = g (skyPt ω)

lemma Source.averages (h : Source Z f g) : Fit.avg f = 0 ∧ Fit.avg g = 0 := by
  unfold Fit.avg
  simp_rw [← h.divergence,← h.curl]
  exact ⟨Z.meanDiv.2,Z.meanCurl.2⟩

lemma Source.unique (h : Source Z f g) (hf : Regular 2 (greenE f))
    (hg : Regular 2 (greenE g)) : ∀ x ∈ S2, Z.b x = vector f g x := by
  have hd (a b) : divS Z.b a b = divS (vector f g) a b := by
    rw [(vector_equations hf hg a b).1,h.averages.1,sub_zero]
    exact h.divergence (a,b)
  have hc (a b) : curlS Z.b a b = curlS (vector f g) a b := by
    rw [(vector_equations hf hg a b).2,h.averages.2,sub_zero]
    exact h.curl (a,b)
  have he : ContDiff ℝ 2 (vector f g) := by simpa using vector_smooth hf hg
  have hz : ContDiff ℝ 2 (Z.b - vector f g) := Z.hb.sub he
  have ht : ∀ x ∈ S2, (Z.b - vector f g) x ⬝ᵥ x = 0 := by
    intro x hx
    rw [Pi.sub_apply,sub_dotProduct,Z.htan x hx,vector_tangent f g hx,sub_zero]
  intro x hx
  apply sub_eq_zero.mp
  refine zero_vector hz ht ?_ ?_ _ hx
  · intro a b
    simp only [divS,fderiv_sub (Z.hb.differentiable (by norm_num) _)
      (he.differentiable (by norm_num) _),sub_apply,
      sub_dotProduct]
    have hh := hd a b
    unfold divS at hh
    linarith
  intro a b
  simp only [curlS,fderiv_sub (Z.hb.differentiable (by norm_num) _)
    (he.differentiable (by norm_num) _),sub_apply,sub_dotProduct]
  have hh := hc a b
  unfold curlS at hh
  linarith


def replace (Z : Test θ) (B : V3 → V3) (hB : ContDiff ℝ 2 B)
    (he : ∀ x ∈ S2, Z.b x = B x) : Test θ where
  a := Z.a
  b := B
  ha := Z.ha
  hb := hB
  htan x hx := by rw [← he x hx]; exact Z.htan x hx
  sub ω := by
    unfold sqS
    rw [← he _ (nVec_dot_self _ _)]
    exact Z.sub ω

variable {Y : Test θ} (he : ∀ x ∈ S2, Z.b x = Y.b x)
include he

lemma same_angle (ω : Angle) : Z.angle ω = Y.angle ω := by
  simp only [Test.angle,ψ,bC,he _ (nVec_dot_self ω.1 ω.2)]

lemma same_H (ω : Angle) : Z.H ω = Y.H ω := by
  have hz : ∀ x : V3, x ⬝ᵥ x = 1 → (Z.b - Y.b) x = 0 :=
    fun x hx => sub_eq_zero.mpr (he x hx)
  obtain ⟨ha,hb⟩ := NullPenrose.ShearedComplete.fderiv_frame_zero hz
    ((Z.hb.sub Y.hb).differentiable (by norm_num)) ω.1 ω.2
  simp only [fderiv_sub (Z.hb.differentiable (by norm_num) _)
    (Y.hb.differentiable (by norm_num) _),sub_apply,sub_eq_zero] at ha hb
  have hp : ψ Z.b ω.1 ω.2 = ψ Y.b ω.1 ω.2 := same_angle he ω
  simp only [Test.H,Hadapt,hp,Hframe,ha,hb]

end Uniqueness

section Transfer

variable {S : Complete} {Z Y : Test uncharged}

lemma same_beam (S : Complete) (he : ∀ x ∈ S2, Z.b x = Y.b x) (ha : Z.a = Y.a)
    (ω : Angle) : S.beam Z ω = S.beam Y ω := by
  have hy : Z.y (sky ω) = Y.y (sky ω) := by
    rw [Test.y,Test.y,he (sky ω) (nVec_dot_self _ _)]
  simp only [Complete.beam,Test.d,hy,ha,same_H he,same_angle he]

lemma same_fit {ζ : ℂ} (hf : S.Matched Z ζ)
    (he : ∀ x ∈ S2, Z.b x = Y.b x) (ha : Z.a = Y.a) : S.Matched Y ζ := by
  have hy (ω : Angle) : Z.y (sky ω) = Y.y (sky ω) := by
    rw [Test.y,Test.y,he (sky ω) (nVec_dot_self _ _)]
  refine ⟨?_,fun ω => ?_⟩
  · simp_rw [← ha,← hy]
    exact hf.fit
  rw [← same_beam S he ha]
  exact hf.plus ω

end Transfer

end AngularRegularity

end RN


end

end NullPenrose.ShearedFit
