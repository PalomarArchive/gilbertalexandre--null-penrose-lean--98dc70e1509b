module

public import NullPenrose.ShearedComplete.ExteriorDelay

/-!
# Radial extension with the prescribed tangential differential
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


namespace Exterior

lemma regular_nrm {x : V3} (hx : x ⬝ᵥ x ≠ 0) : DifferentiableAt ℝ nrm x :=
  (contDiffAt_nrm (k := 1) hx).differentiableAt (by simp)

lemma nrm_near {x : V3} (hx : x ⬝ᵥ x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ⬝ᵥ y ≠ 0 :=
  (contDiff_dot_self (k := 1)).continuous.continuousAt.eventually_ne hx

lemma nrm_tangent {x : V3} (hx : x ⬝ᵥ x ≠ 0) (v : V3) :
    fderiv ℝ nrm x v ⬝ᵥ nrm x = 0 := by
  have hd := (regular_nrm hx).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_deriv x v) (by simp)
  have hu := hasDerivAt_dot hd hd
  have hi := (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq (f₁ :=
    fun t : ℝ => nrm (x + t • v) ⬝ᵥ nrm (x + t • v)) (by
      have hh : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
        simpa only [zero_smul,add_zero] using (line_deriv x v).continuousAt.tendsto
      filter_upwards [hh.eventually (nrm_near hx)] with t ht using nrm_dot_self ht)
  have he := hu.unique hi
  simp only [Function.comp_apply,zero_smul,add_zero] at he
  rw [dotProduct_comm (nrm x)] at he
  linarith


lemma nrm_on_tangent {x : V3} (hx : x ⬝ᵥ x = 1) {v : V3} (hv : x ⬝ᵥ v = 0) :
    fderiv ℝ nrm x v = v := by
  have hn : x ⬝ᵥ x ≠ 0 := by rw [hx]; norm_num
  have hd := (regular_nrm hn).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_deriv x v) (by simp)
  have hu := hasDerivAt_dot (line_deriv x v) (line_deriv x v)
  simp only [zero_smul,add_zero,dotProduct_comm v x,hv] at hu
  have he := ((hu.sqrt (by simp [hx])).inv (by simp [hx])).smul (line_deriv x v)
  exact hd.unique (he.congr_deriv (by simp [hx]))


def radialExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : V3 → E) (x : V3) : E := cutoff x • Y (nrm x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : V3 → E}

lemma radialExt_eq {x : V3} (hx : x ⬝ᵥ x = 1) (Y : V3 → E) :
    radialExt Y x = Y x := by
  rw [radialExt,cutoff_of_unit hx,nrm_of_unit hx,one_smul]

lemma radialExt_smooth {n : ℕ∞}
    (hY : ∀ x : V3, x ⬝ᵥ x ≠ 0 → ContDiffAt ℝ n (Y ∘ nrm) x) :
    ContDiff ℝ n (radialExt Y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ⬝ᵥ x = 0
  · refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
    have h : ∀ᶠ y in 𝓝 x, y ⬝ᵥ y < 1/4 :=
      (contDiff_dot_self (k := 1)).continuous.continuousAt.eventually
        (Iio_mem_nhds (show x ⬝ᵥ x < 1/4 by rw [hx]; norm_num))
    filter_upwards [h] with y hy
    rw [radialExt,cutoff,Real.smoothTransition.zero_of_nonpos (by linarith),zero_smul]
  exact contDiff_cutoff.contDiffAt.smul (hY _ hx)


lemma radialExt_derivative {x : V3} (hx : x ⬝ᵥ x = 1) {v : V3} (hv : x ⬝ᵥ v = 0)
    (hy : DifferentiableAt ℝ Y x) :
    fderiv ℝ (radialExt Y) x v = fderiv ℝ Y x v := by
  have hh : ∀ᶠ y in 𝓝 x, 1/2 < y ⬝ᵥ y :=
    (contDiff_dot_self (k := 1)).continuous.continuousAt.eventually
      (Ioi_mem_nhds (show 1/2 < x ⬝ᵥ x by rw [hx]; norm_num))
  have he : radialExt Y =ᶠ[𝓝 x] Y ∘ nrm := by
    filter_upwards [hh] with y hy
    rw [radialExt,cutoff,Real.smoothTransition.one_of_one_le (by linarith),one_smul]
    rfl
  have hd : DifferentiableAt ℝ Y (nrm x) := by rwa [nrm_of_unit hx]
  rw [he.fderiv_eq,fderiv_comp _ hd (regular_nrm (by rw [hx]; norm_num)),
    ContinuousLinearMap.comp_apply,nrm_on_tangent hx hv,nrm_of_unit hx]

end Exterior

end RN


end

end NullPenrose.ShearedFit
