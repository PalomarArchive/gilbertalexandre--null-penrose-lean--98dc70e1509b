module

public import NullPenrose.Uniformization.GlobalComplex

/-!
# Integration of the conformal differential

The integrating factor is an exponential and cannot vanish. The
derivative is a complex multiplication off a compact set and has
a nonzero limit at infinity.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Complex Bornology

/-- The planar map with its realized conformal differential. -/
structure Coordinate {m : ℕ} (D : Plane m) (k : ℕ) where
  f : ℂ → ℂ
  A : ℂ → ℂ
  a : ℂ
  smooth : ContDiff ℝ k f
  nonzero : ∀ z, A z ≠ 0
  limit : Tendsto A (cobounded ℂ) (𝓝 a)
  regular : a ≠ 0
  derivative : ∀ z, HasFDerivAt f (row (A z) (A z * D.tau z)) z

theorem Plane.coordinate {k : ℕ} (D : Plane (k+3)) (hk : 1 ≤ k) :
    Nonempty (Coordinate D (k+2)) := by
  obtain ⟨u,v,hu,hv,h,⟨c,hc⟩,⟨d,hd⟩⟩ := D.primitives hk
  let w := combine u v
  let A (z : ℂ) := exp (w z)
  let L (z : ℂ) := row (A z) (A z * D.tau z)
  have hw : ContDiff ℝ (k+1 : ℕ) w := combine_smooth hu hv
  have hA : ContDiff ℝ (k+1 : ℕ) A := hw.cexp
  have hB : ContDiff ℝ (k+1 : ℕ) D.tau :=
    D.tau_smooth.of_le (by exact_mod_cast (show k+1 ≤ k+3 by omega))
  have hL : ContDiff ℝ (k+1 : ℕ) L := row_smooth hA (hA.mul hB)
  have hc' : Tendsto w (cobounded ℂ) (𝓝 (c • (1:ℂ) + d • I)) :=
    (hc.smul_const (1:ℂ)).add (hd.smul_const I)
  have hclosed (z x y : ℂ) : fderiv ℝ L z x y = fderiv ℝ L z y x := by
    have hn : ((k+1:ℕ):WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have he := D.complex_system h (by omega) (hu.differentiable hn z) (hv.differentiable hn z)
    exact row_closed (hA.differentiable hn z) ((hA.mul hB).differentiable hn z)
      (exp_closed (hw.differentiable hn z) (hB.differentiable hn z) he) x y
  obtain ⟨f,hf,hf'⟩ := integrate (by omega) hL hclosed
  exact ⟨⟨f,A,_,hf,fun z => exp_ne_zero _,hc'.cexp,exp_ne_zero _,hf'⟩⟩


namespace Coordinate

variable {m k : ℕ} {D : Plane m} (P : Coordinate D k)

lemma value (z u : ℂ) : fderiv ℝ P.f z u = P.A z * (↑u.re + ↑u.im * D.tau z) := by
  rw [(P.derivative z).fderiv,row_apply]
  simp only [Complex.real_smul]
  ring

lemma derivative_zero (z u : ℂ) (h : fderiv ℝ P.f z u = 0) : u = 0 := by
  rw [P.value] at h
  have he := (mul_eq_zero.mp h).resolve_left (P.nonzero z)
  have hi := congrArg Complex.im he
  simp only [Plane.tau,add_im,ofReal_im,mul_im,ofReal_re,zero_mul,add_zero,combine_im,zero_add,zero_im] at hi
  have him := (mul_eq_zero.mp hi).resolve_right (D.pos z).ne'
  have hr := congrArg Complex.re he
  rw [him] at hr
  apply Complex.ext
  · simpa using hr
  · exact him

lemma invertible (z : ℂ) : (fderiv ℝ P.f z).IsInvertible := by
  let L := fderiv ℝ P.f z
  have hi : Injective L := by
    intro u v he
    exact sub_eq_zero.mp (P.derivative_zero z _ (by rw [map_sub]; exact sub_eq_zero.mpr he))
  have hs : Surjective L := LinearMap.injective_iff_surjective.mp (show Injective L.toLinearMap from hi)
  exact ⟨ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs),rfl⟩

lemma exterior : ∀ᶠ z in cobounded ℂ, ∀ u, fderiv ℝ P.f z u = P.A z * u := by
  filter_upwards [D.tau_outside] with z hz
  intro u
  rw [P.value,hz,re_add_im]

lemma holomorphic : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ P.f z := by
  filter_upwards [P.exterior] with z hz
  have hd := (P.derivative z).differentiableAt
  apply (hd.hasFDerivAt.complexOfReal_hasFDerivAt ?_).differentiableAt
  rw [hz,hz]
  simp [mul_comm]

end Coordinate

end

end NullPenrose.Uniformization.Global
