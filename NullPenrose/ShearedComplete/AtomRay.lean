module

public import NullPenrose.ShearedComplete.AtomOptics

/-!
# The complete atom-free optical ray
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


namespace Atom


namespace Sheet

variable (S : Sheet) (ω : Angle)

def limit := block (axes ω) (S.G (sky ω))

lemma conformal_limit :
    Tendsto (fun s : ℝ => plus (S.M ω s) - (s:ℂ)) atTop (𝓝 (plus (S.limit ω))) := by
  have h := D2.plus_tendsto (M := fun s => S.M ω s - s • (1:M2))
    (N := S.limit ω) (S.intercept ω)
  simpa only [plus_sub,plus_smul,plus_one,mul_one] using h

lemma shear_limit :
    Tendsto (fun s => minus (S.M ω s)) atTop (𝓝 (minus (S.limit ω))) := by
  have h := NonzeroImpactRay.tendsto_minusOf (A := fun s => S.M ω s - s • (1:M2))
    (B := S.limit ω) (S.intercept ω)
  simpa only [NonzeroImpactRay.minus_sub',minus_smul,
    show minus (1:M2) = 0 by apply Complex.ext <;> simp [minus],mul_zero,sub_zero] using h


lemma conformal_derivative :
    Tendsto (fun s : ℝ => (s:ℂ) * (plus (S.V ω s) - 1)) atTop (𝓝 0) := by
  have h := D2.plus_tendsto (M := fun s => s • (S.V ω s - (1:M2)))
    (N := 0) (S.derivative ω)
  simpa only [plus_sub,plus_smul,plus_one,
    show plus (0:M2) = 0 by apply Complex.ext <;> simp [plus]] using h

lemma shear_derivative :
    Tendsto (fun s : ℝ => (s:ℂ) * minus (S.V ω s)) atTop (𝓝 0) := by
  have h := NonzeroImpactRay.tendsto_minusOf (A := fun s => s • (S.V ω s - (1:M2)))
    (B := 0) (S.derivative ω)
  simpa only [NonzeroImpactRay.minus_sub',minus_smul,
    show minus (1:M2) = 0 by apply Complex.ext <;> simp [minus],
    show minus (0:M2) = 0 by apply Complex.ext <;> simp [minus],sub_zero] using h


lemma pair_limit :
    Tendsto (fun s : ℝ => pairing (S.M ω s) (S.V ω s) - (s:ℂ)) atTop
      (𝓝 ((starRingEnd ℂ) (plus (S.limit ω)))) := by
  have hc := (Complex.continuous_conj.tendsto _).comp (S.conformal_limit ω)
  have hb := (Complex.continuous_conj.tendsto _).comp (S.shear_limit ω)
  have ha := scaled_limit (f := fun t => plus (S.V ω t) - 1) (S.conformal_derivative ω)
  have hd := scaled_limit (f := fun t => minus (S.V ω t)) (S.shear_derivative ω)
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
    filter_upwards [S.past] with s hs
    simp only [Function.comp_apply,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact S.twist ω (hs _ (nVec_dot_self _ _)))
  simpa using tendsto_nhds_unique ht tendsto_const_nhds


def X : D3Ray where
  T := S.start (sky ω)
  hT := (S.least (sky ω)).choose_spec.2.1
  cuts := S.marked (sky ω)
  finite := S.marked_finite (sky ω)
  start := (S.least (sky ω)).choose_spec.1
  first := (S.least (sky ω)).choose_spec.2.2
  α s := plus (S.M ω s)
  β s := minus (S.M ω s)
  α₁ s := plus (S.V ω s)
  β₁ s := minus (S.V ω s)
  j := S.j ω
  u := S.u (sky ω)
  offset := minus (S.limit ω)
  continuousOn_α := (cont_plus (S.Mc ω)).continuousOn
  continuousOn_β := (cont_minus (S.Mc ω)).continuousOn
  hα₁c := (cont_plus (S.Vc ω)).continuousOn
  hα s _ _ := deriv_plus (S.dM ω s)
  hβ s _ _ := deriv_minus (S.dM ω s)
  hdet s hs := sub_pos.mp ((Matrix2x2.det_eq _).symm ▸ S.orientation ω s hs)
  hj0 s _ := S.j_nonneg ω s
  flux := (S.pair_cont ω).continuousOn
  second_off := by
    intro s hs hn
    have ho := S.avoids hs hn
    have hv := S.dV ω ho
    refine ⟨_,_,deriv_plus hv,deriv_minus hv,?_,S.twist ω ho⟩
    have hh := S.twist_second ω ho
    rw [Matrix2x2.det_eq] at hh
    exact hh
  α_lim := by
    have h := S.conformal_limit ω
    rw [S.real_intercept ω] at h
    exact h
  β_lim := S.shear_limit ω
  α₁_lim := S.conformal_derivative ω
  β₁_lim := S.shear_derivative ω

lemma X_M (s : ℝ) : (S.X ω).M s = S.M ω s := ofPM_decompose _
lemma X_V (s : ℝ) : (S.X ω).Dm s = S.V ω s := ofPM_decompose _
lemma X_ρ (s : ℝ) : (S.X ω).ρ s = (S.M ω s).det := by rw [← (S.X ω).M_det,S.X_M]
lemma X_A (s : ℝ) : (S.X ω).A s = S.A ω s := by
  rw [D3Ray.A,S.X_M,S.X_V,Raw.A,inverse,Matrix.mul_smul]

end Sheet

end Atom

end RN


end

end NullPenrose.ShearedFit
