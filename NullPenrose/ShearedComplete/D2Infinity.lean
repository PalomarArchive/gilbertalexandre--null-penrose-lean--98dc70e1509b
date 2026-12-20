module

public import NullPenrose.ShearedComplete.D2Optics

/-!
# The conformal intercept is real in a parallel frame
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


lemma plus_tendsto {M : ℝ → M2} {N : M2}
    (h : ∀ i j, Tendsto (fun t => M t i j) atTop (𝓝 (N i j))) :
    Tendsto (fun t => plus (M t)) atTop (𝓝 (plus N)) := by
  simp only [plus,Complex.mk_eq_add_mul_I]
  exact ((((h 0 0).add (h 1 1)).div_const _).ofReal).add
    ((((h 1 0).sub (h 0 1)).div_const _).ofReal.mul_const _)

namespace Datum

variable (S : Datum) (ω : Angle)

def limit := block (axes ω) (S.G (sky ω))

lemma conformal_limit :
    Tendsto (fun s : ℝ => plus (S.outside.M ω s) - (s:ℂ)) atTop (𝓝 (plus (S.limit ω))) := by
  have h := plus_tendsto (M := fun s => S.outside.M ω s - s • (1:M2))
    (N := S.limit ω) (S.endCondition.intercept ω)
  simpa only [plus_sub,plus_smul,plus_one,mul_one] using h

lemma shear_limit :
    Tendsto (fun s => minus (S.outside.M ω s)) atTop (𝓝 (minus (S.limit ω))) := by
  have h := NonzeroImpactRay.tendsto_minusOf (A := fun s => S.outside.M ω s - s • (1:M2))
    (B := S.limit ω) (S.endCondition.intercept ω)
  simpa only [NonzeroImpactRay.minus_sub',minus_smul,
    show minus (1:M2) = 0 by apply Complex.ext <;> simp [minus],mul_zero,sub_zero] using h


lemma conformal_derivative :
    Tendsto (fun s : ℝ => (s:ℂ) * (plus (S.outside.V ω s) - 1)) atTop (𝓝 0) := by
  have h := plus_tendsto (M := fun s => s • (S.outside.V ω s - (1:M2)))
    (N := 0) (S.endCondition.derivative ω)
  simpa only [plus_sub,plus_smul,plus_one,
    show plus (0:M2) = 0 by apply Complex.ext <;> simp [plus]] using h

lemma shear_derivative :
    Tendsto (fun s : ℝ => (s:ℂ) * minus (S.outside.V ω s)) atTop (𝓝 0) := by
  have h := NonzeroImpactRay.tendsto_minusOf (A := fun s => s • (S.outside.V ω s - (1:M2)))
    (B := 0) (S.endCondition.derivative ω)
  simpa only [NonzeroImpactRay.minus_sub',minus_smul,
    show minus (1:M2) = 0 by apply Complex.ext <;> simp [minus],
    show minus (0:M2) = 0 by apply Complex.ext <;> simp [minus],sub_zero] using h


lemma pair_limit :
    Tendsto (fun s : ℝ => pairing (S.outside.M ω s) (S.outside.V ω s) - (s:ℂ)) atTop
      (𝓝 ((starRingEnd ℂ) (plus (S.limit ω)))) := by
  have hc := (Complex.continuous_conj.tendsto _).comp (S.conformal_limit ω)
  have hb := (Complex.continuous_conj.tendsto _).comp (S.shear_limit ω)
  have ha := scaled_limit (f := fun t => plus (S.outside.V ω t) - 1) (S.conformal_derivative ω)
  have hd := scaled_limit (f := fun t => minus (S.outside.V ω t)) (S.shear_derivative ω)
  have h := (hc.add ((S.conformal_derivative ω).add (hc.mul ha))).sub (hb.mul hd)
  simp only [mul_zero,add_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards with t
  simp only [Function.comp_apply,pairing,map_sub,Complex.conj_ofReal]
  ring

lemma real_intercept : plus (S.limit ω) = (S.u (sky ω) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re,u,sky,tr_block (U := axes ω) (axes_frame ω)]
    simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
    rfl
  have h := (Complex.continuous_im.tendsto _).comp (S.pair_limit ω)
  have ht := h.congr' (f₂ := fun _ => (0:ℝ)) (by
    filter_upwards [eventually_ge_atTop (S.T (sky ω))] with s hs
    simp only [Function.comp_apply,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact S.outside.twist ω (S.upper ω _ hs))
  simpa using tendsto_nhds_unique ht tendsto_const_nhds

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
