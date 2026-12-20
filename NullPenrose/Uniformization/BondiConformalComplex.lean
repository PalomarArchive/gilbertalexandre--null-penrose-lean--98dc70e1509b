module

public import NullPenrose.Uniformization.GlobalUniformization

/-!
# Smoothness of a continuously differentiable planar similarity

Near a point with nonzero conformal differential, continuity of the
derivative fixes the choice between the Cauchy–Riemann equations and
their conjugates. Local holomorphy then gives all finite orders of
real differentiability.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace NullPenrose.Uniformization.Global

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace ComplexConjugate
open Complex
open CK.Chart (point point_unit)

namespace ConformalSky

variable {g : ℂ → ℂ} {z : ℂ}

lemma conjugate_equation (hd : DifferentiableAt ℝ g z)
    (hc : DifferentiableAt ℂ (g ∘ conj) (conj z)) :
    fderiv ℝ g z I = -(I • fderiv ℝ g z 1) := by
  have hv := (differentiableAt_complex_iff_differentiableAt_real.mp hc).2
  have hq : fderiv ℝ conj (conj z) = _ := conjCLE.fderiv
  have hd' : DifferentiableAt ℝ conj (conj z) := conjCLE.differentiableAt
  have hd'' : DifferentiableAt ℝ g (conj (conj z)) := by simpa using hd
  rw [fderiv_comp _ hd'' hd',hq] at hv
  simpa using congrArg Neg.neg hv

lemma analytic (hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w) : AnalyticAt ℂ g z := by
  apply DifferentiableOn.analyticAt _ (show {w | DifferentiableAt ℂ g w} ∈ 𝓝 z from hd)
  exact fun _ hw => DifferentiableAt.differentiableWithinAt hw

theorem complex_smooth (hs : ContDiffAt ℝ 1 g z)
    (hc : ∀ᶠ w in 𝓝 z, ConformalAt g w) : ContDiffAt ℝ ∞ g z := by
  have hd := hs.continuousAt_fderiv one_ne_zero
  have h₁ := hd.clm_apply (continuousAt_const (y := I))
  have h₂ := continuousAt_const (y := I) |>.smul
    (hd.clm_apply (continuousAt_const (y := (1:ℂ))))
  by_cases he : fderiv ℝ g z I = I • fderiv ℝ g z 1
  · have hi := (conformalAt_iff_isConformalMap_fderiv.mp hc.self_of_nhds).injective
    have hn : fderiv ℝ g z I ≠ 0 := by
      intro h
      exact I_ne_zero (hi (h.trans (map_zero _).symm))
    have hne : fderiv ℝ g z I + I • fderiv ℝ g z 1 ≠ 0 := by
      rw [← he,← two_mul]
      exact mul_ne_zero (two_ne_zero' ℂ) hn
    have hh : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w := by
      filter_upwards [hc,(h₁.add h₂).eventually_ne hne] with w hw hm
      refine (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp hw).1.resolve_right
        fun hx => hm ?_
      change fderiv ℝ g w I + I • fderiv ℝ g w 1 = 0
      rw [conjugate_equation hw.differentiableAt hx,neg_add_cancel]
    exact ((analytic hh).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hne : fderiv ℝ g z I - I • fderiv ℝ g z 1 ≠ 0 := sub_ne_zero.mpr he
  have hh : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (g ∘ conj) (conj w) := by
    filter_upwards [hc,(h₁.sub h₂).eventually_ne hne] with w hw hm
    refine (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp hw).1.resolve_left
      fun hx => hm ?_
    exact sub_eq_zero.mpr (differentiableAt_complex_iff_differentiableAt_real.mp hx).2
  have ht : ∀ᶠ w in 𝓝 (conj z), DifferentiableAt ℂ (g ∘ conj) w := by
    have hq : Tendsto conj (𝓝 (conj z)) (𝓝 z) := by
      simpa using! conjCLE.continuous.tendsto (conj z)
    simpa using hq.eventually hh
  have hq : ContDiffAt ℝ ∞ conj z := conjCLE.contDiff.contDiffAt
  have hg : ContDiffAt ℝ ∞ (g ∘ conj) (conj z) := ((analytic ht).restrictScalars (𝕜 := ℝ)).contDiffAt
  exact (hg.comp z hq).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp)

lemma inner_plane (u v : ℂ) : ⟪u,v⟫ = planeDot u v := by
  change (v * conj u).re = _
  simp [Complex.mul_re,planeDot,mul_comm]

end ConformalSky

end NullPenrose.Uniformization.Global
end
