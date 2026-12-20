module

public import NullPenrose.ShearedComplete.ResolutionScreen

/-!
# Strict upper bound from two measured monopoles on an arbitrary shearing sheet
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


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open scoped ContDiff

namespace Resolution

/-- The electric field is measured at the last cut. The upper bound has no
hypothesis on charge transport or the values of the fields in the interior
beyond the uncharged cone condition and cross-focusing equation. -/
theorem strict_upper (S : ScreenMetric) (W : Base → V3) (e p X : Base → ℝ) {ν E : ℝ}
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))
    (hc : S.Cross S.intrinsicGauss W e p ν) (hν : 0 ≤ ν)
    (hX : ∀ x ∈ S2, X (S.T x,x)^2 ≤ e (S.T x,x))
    (hq : (∫ w : ℝ × ℝ, X (S.T (nVec w.1 w.2),nVec w.1 w.2) ∂skyProb) ≠ 0)
    (hm : (∫ w : ℝ × ℝ, S.rawMeasured W p ν w.1 w.2 ∂skyProb) = E) :
    S.aC + ν * S.aC ^ 3 < E := by
  have hl := S.invariant W e p hW he hp hd hp₀ hc hν
  have ht := S.rest_iff W e p hW he hp hd hp₀ hc hν
  have hne : (SkyMomentum.energy (S.rawMeasured W p ν)) ≠
      √(‖SkyMomentum.dipole (S.rawMeasured W p ν)‖ ^ 2 + mν ν S.aC ^ 2) := by
    intro hh
    obtain ⟨v,t,_,h⟩ := ht.mp hh
    have hz (w : ℝ × ℝ) : X (S.T (nVec w.1 w.2),nVec w.1 w.2) = 0 := by
      have hx := SphereGreenOperator.RotFamily.nVec_mem_S2 w.1 w.2
      have h₁ := (h w _ ⟨(S.hT _ hx).le,le_rfl⟩).2.2.2.2.2.2
      have h₂ := hX _ hx
      rw [h₁] at h₂
      nlinarith
    exact hq (by simp_rw [hz]; rw [integral_zero])
  have hlow : mν ν S.aC ≤ √(‖SkyMomentum.dipole (S.rawMeasured W p ν)‖ ^ 2 + mν ν S.aC ^ 2) :=
    (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have h := lt_of_le_of_lt hlow (lt_of_le_of_ne hl (Ne.symm hne))
  rw [SkyMomentum.energy,hm,mν] at h
  linarith

theorem pressure_mean {g f : ℝ × ℝ → ℝ} {R ν E : ℝ} (hr : 0 < R)
    (hi : Integrable g skyProb)
    (hg : ∀ w, g w = R + R^2 * f w + ν * R^3)
    (hf : (∫ w, f w ∂skyProb) = (E - R - ν*R^3) / R^2) :
    (∫ w, g w ∂skyProb) = E := by
  have ha : Integrable (fun _ => R) skyProb := integrable_const _
  have hb : Integrable (fun _ => ν * R ^ 3) skyProb := integrable_const _
  have hj : Integrable f skyProb := by
    refine (((hi.sub hb).sub ha).div_const (R^2)).congr ?_
    filter_upwards with w
    simp only [Pi.sub_apply,hg,add_sub_cancel_right,add_sub_cancel_left]
    field_simp [hr.ne']
  have hk := hj.const_mul (R^2)
  simp_rw [hg]
  rw [integral_add (ha.fun_add hk) hb,integral_add ha hk,ChargedResolution.integral_const_sky,
    ChargedResolution.integral_const_sky,integral_const_mul,hf,mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
  ring

end Resolution

end

end NullPenrose.ShearedFit
