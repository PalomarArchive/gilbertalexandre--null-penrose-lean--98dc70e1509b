module

public import NullPenrose.ShearedComplete.RadiationCarrier
public import NullPenrose.ShearedComplete.RadiationMatching
public import NullPenrose.ShearedComplete.RNFlatprice
public import NullPenrose.ShearedComplete.D3Inequality

/-!
# Sky average of the complete charged comparison with radiation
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

open Complete

variable {A : Radiation} {S : Complete} {θ : Voltage} {h : A.Regular}
  {Z : Test θ} {ζ : ℂ} {Q : ℝ}

lemma shift_nonneg (Z : Test θ) (S : Complete) :
    0 ≤ (1-θ.val^2)*(Z.a-S.area)^2/(2*Z.a) :=
  div_nonneg (mul_nonneg (voltage_nonneg θ) (sq_nonneg _))
    (mul_pos (by norm_num) Z.ha).le

def AngularZero (S : Complete) (Z : Test θ) : Prop :=
    (∀ ω, IntegrableOn (angular Z S ω) (Ioi 0)) ∧
    HasMean (fun ω => ∫ s in Ioi (0:ℝ), angular Z S ω s) 0

namespace Matched

variable (hf : A.Matched S h Z ζ)

include hf

lemma meanDifference :
    HasMean (fun ω => (A.beam S h Z ω).c - (A.beam S h Z ω).u) 0 := by
  have hc : HasMean (fun ω => c θ Z.a (Z.y (sky ω))) (mean S.u) :=
    ⟨integrable_skyProb Z.c_cont.continuousOn,hf.fit⟩
  have hu : HasMean (fun ω => S.u (sky ω)) (mean S.u) :=
    ⟨integrable_skyProb (S.delay.continuous.comp continuous_nVec).continuousOn,rfl⟩
  exact (hc.sub hu).congr (fun ω => by rw [A.beam_c,show (A.beam S h Z ω).u = S.u (sky ω) from S.radius ω]) (sub_self _)

lemma meanPair :
    HasMean (fun ω => pair ζ (A.beam S h Z ω).PCfar) 0 := by
  have hr := (hf.meanDifference.sub (Z.meanDiv.scale (1/2))).scale ζ.re
  have hi := Z.meanCurl.scale (ζ.im/2)
  refine (hr.sub hi).congr (fun ω => ?_) (by ring)
  change _ = pair ζ (((_ - _ : ℝ) : ℂ) - Matrix2x2.plus (Z.H ω))
  rw [Z.plus_H]
  simp [pair]
  ring


lemma meanFar :
    HasMean (fun ω => (A.beam S h Z ω).operatorFar - (A.beam S h Z ω).loss +
      (A.beam S h Z ω).u)
      ((1-θ.val^2)*Z.a/2 + mass2 θ Z.a/2 * Complex.normSq ζ) := by
  have hb : HasMean Z.correction 0 := Z.bochner
  have ht := ((HasMean.const ((1-θ.val^2)*Z.a/2)).add hb).sub Z.meanDiv
  have hd := (hf.meanDifference.add (HasMean.const (mass2 θ Z.a/2))).scale (Complex.normSq ζ)
  refine ((ht.add hd).add (hf.meanPair.scale 2)).congr (fun ω => ?_) (by ring)
  rw [Beam.operatorFar,hf.plus ω,A.beam_c,A.beam_L,Test.correction]
  have he : (A.beam S h Z ω).H = Z.H ω := rfl
  rw [he,Z.plus_H,show (A.beam S h Z ω).mass = mass2 θ Z.a from rfl,
    show (A.beam S h Z ω).θ = θ from rfl,show (A.beam S h Z ω).a = Z.a from rfl]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.I_re]
  ring


variable (hl : S.Laws) (hc : S.Cancellation) (hw : A.Laws S Z Q) (hz : AngularZero S Z)

include hl hc hw hz

theorem meanGap :
    HasMean (A.gap S h Z)
      ((∫ ω, (S.X ω).u ∂skyProb) + (∫ ω, S.cost ω ∂skyProb) - 2 * θ.val * Q -
        (1-θ.val^2) * (Z.a^2 + S.area^2)/(2*Z.a) -
        mass2 θ Z.a/2 * Complex.normSq ζ) := by
  have hp : HasMean S.cost (∫ ω, S.cost ω ∂skyProb) := ⟨hl.angular,rfl⟩
  have he : HasMean (fun ω => ∫ s in Ioi (0:ℝ), A.payment S Z ω s) (2 * θ.val * Q) :=
    ⟨hw.skyWork,hw.charge⟩
  refine (((((S.mean_u.add hp).sub he).sub hz.2).sub hf.meanFar).sub
    ((area_mean hc).scale ((1-θ.val^2)/(2*Z.a)))).congr (fun ω => ?_) ?_
  · rw [show (A.beam S h Z ω).u = (S.X ω).u from rfl]
    linear_combination (A.radial S h Z ω hl hc.slow hw (hz.1 ω)).2
  · field_simp [Z.ha.ne']
    ring

theorem squares :
    Integrable (A.gap S h Z) skyProb ∧
    (∀ ω, IntegrableOn (A.remainder S h Z ω) (Ioi 0)) ∧
    2*S.energy - ((1-θ.val^2)*S.area + 2*θ.val*Q) =
      (1-θ.val^2)*(Z.a-S.area)^2/(2*Z.a) + mass2 θ Z.a/2 * Complex.normSq ζ +
        ∫ ω, S.lower ω + A.gap S h Z ω ∂skyProb := by
  obtain ⟨hi,he⟩ := hf.meanGap hl hc hw hz
  refine ⟨hi,fun ω => (A.radial S h Z ω hl hc.slow hw (hz.1 ω)).1,?_⟩
  rw [integral_add (lower_integrable hc hl) hi,he,energy]
  field_simp [Z.ha.ne']
  ring


theorem bound (hp : S.InitialPressure) :
    (1-θ.val^2)*S.area + 2*θ.val*Q ≤ 2*S.energy := by
  rw [← sub_nonneg,(hf.squares hl hc hw hz).2.2]
  exact add_nonneg (add_nonneg (shift_nonneg Z S) (voltage_loss_nonneg Z ζ))
    (integral_nonneg (fun ω => add_nonneg (lower_nonneg hp ω) (A.gap_nonneg S h Z ω hw)))

theorem gap_zero (hp : S.InitialPressure) (he : 2*S.energy = (1-θ.val^2)*S.area + 2*θ.val*Q) :
    ζ = 0 ∧ (∀ x ∈ S2, S.p x = 0) ∧ ∀ᵐ ω ∂skyProb, A.gap S h Z ω = 0 := by
  obtain ⟨hi,_,hh⟩ := hf.squares hl hc hw hz
  rw [he,sub_self,integral_add (lower_integrable hc hl) hi] at hh
  have hg := fun ω => A.gap_nonneg S h Z ω hw
  have hn : 0 ≤ ∫ ω, A.gap S h Z ω ∂skyProb := integral_nonneg hg
  have ht : 0 ≤ ∫ ω, S.lower ω ∂skyProb := integral_nonneg (lower_nonneg hp)
  have hs := shift_nonneg Z S
  have hloss := voltage_loss_nonneg Z ζ
  refine ⟨?_,?_,(integral_eq_zero_iff_of_nonneg hg hi).mp (by linarith)⟩
  · have h : mass2 θ Z.a/2 * Complex.normSq ζ = 0 := by linarith
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (half_pos (mass_pos θ Z.ha)).ne')
  · intro x hx
    refine sky_zero hl.hp ?_ hx
    filter_upwards [(integral_eq_zero_iff_of_nonneg (lower_nonneg hp)
      (lower_integrable hc hl)).mp (by linarith)] with ω h
    exact (mul_eq_zero.mp h).resolve_left ((S.X ω).ρ_pos le_rfl).ne'

end Matched


/-- Complete charged Penrose inequality, before optimization over voltage. -/
theorem bound (A : Radiation) (S : D3Smooth) (h : A.Regular) (θ : Voltage)
    (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)
    (hw : ∀ Z : Test θ, A.Laws S.toComplete Z Q) :
    (1-θ.val^2)*S.toComplete.area + 2*θ.val*Q ≤ 2*S.toComplete.energy := by
  obtain ⟨Z,ζ,hf⟩ := A.fit S h θ
  exact hf.bound hl S.layered.cancellation (hw Z) (cancellation Z S) hp

end Radiation

end RN


end

end NullPenrose.ShearedFit
