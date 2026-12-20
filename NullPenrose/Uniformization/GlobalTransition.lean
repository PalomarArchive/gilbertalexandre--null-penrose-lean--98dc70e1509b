module

public import NullPenrose.Uniformization.GlobalIsothermal

/-!
# Pullbacks and changes of angular gauge

A smooth isothermal map for one metric is a valid coordinate change
for every positive metric. The argument uses only injectivity on
tangent vectors and the chain rule.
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



variable {q : V3 → End3} {φ ψ : V3 → V3} {k : ℕ}

lemma tangent_change (hs : ContDiff ℝ 1 φ) (hm : MapsTo φ S2 S2) {x v : V3}
    (hx : x ⬝ᵥ x = 1) (hv : v ⬝ᵥ x = 0) :
    fderiv ℝ φ x v ⬝ᵥ φ x = 0 := by
  let y : Sph := ⟨CK.lift x,mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one hx)⟩
  have hy : pt y = x := rfl
  have hr : HasFDerivAt radial (project x) x := by
    have h := ((radial_smooth (shell_ne (shell_pt y))).differentiableAt one_ne_zero).hasFDerivAt
    rw [fderiv_radial_pt,hy] at h
    exact h
  have hl := hr.comp_hasDerivAt_of_eq 0 ((SphericalExp.line_deriv v).const_add x)
    (by simp)
  rw [project_eq (by rw [dotProduct_comm]; exact hv)] at hl
  have he : radial x = x := by rw [← hy,radial_pt]
  have hh := (hs.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (by simp [he])
  have hd := hasDerivAt_dot hh hh
  have ht (t : ℝ) : φ (radial (x + t • v)) ⬝ᵥ φ (radial (x + t • v)) = 1 := hm (radial_unit _)
  simp only [comp_apply,ht,zero_smul,add_zero,he] at hd
  have hn := hd.unique (hasDerivAt_const _ _)
  rw [dotProduct_comm (φ x)] at hn
  linarith

lemma IsothermalAt.nonzero {x v : V3} (h : IsothermalAt q φ x)
    (hv : v ⬝ᵥ x = 0) (hn : v ≠ 0) : fderiv ℝ φ x v ≠ 0 := by
  obtain ⟨c,hc,he⟩ := h
  have ht := he v v hv hv
  intro hz
  rw [hz,dotProduct_zero] at ht
  exact hn (eq_zero_of_dot_self_le (le_of_mul_le_mul_left (by rw [mul_zero]; exact ht.ge) hc))


def back (φ : V3 → V3) (q : V3 → End3) (x : V3) : End3 :=
  (transpose (fderiv ℝ φ x)).comp ((q (φ x)).comp (fderiv ℝ φ x))

lemma back_dot (x u v : V3) : back φ q x u ⬝ᵥ v =
    q (φ x) (fderiv ℝ φ x u) ⬝ᵥ fderiv ℝ φ x v := by
  rw [back,ContinuousLinearMap.comp_apply,transpose_dot,ContinuousLinearMap.comp_apply]

lemma back_smooth (hφ : ContDiff ℝ (k+1 : ℕ) φ) (hq : ContDiff ℝ k q) :
    ContDiff ℝ k (back φ q) := by
  have hd : ContDiff ℝ k (fderiv ℝ φ) := hφ.fderiv_right (by rw [Nat.cast_succ])
  exact (transpose.contDiff.comp hd).clm_comp
    ((hq.comp (hφ.of_le (by rw [Nat.cast_succ];simp))).clm_comp hd)

lemma back_iff (x : V3) : RoundAt (back φ q) x ↔ IsothermalAt q φ x := by
  simp only [RoundAt,IsothermalAt,back_dot]

lemma back_riemannian {h : V3 → End3} (hφ : ContDiff ℝ 1 φ) (hm : MapsTo φ S2 S2)
    (hi : ∀ x, x ⬝ᵥ x = 1 → IsothermalAt h φ x) (hq : Riemannian q) :
    Riemannian (back φ q) := by
  constructor
  · intro x hx u v hu hv
    rw [back_dot,back_dot]
    exact hq.symm _ (hm hx) _ _ (tangent_change hφ hm hx hu) (tangent_change hφ hm hx hv)
  intro x hx u hu hn
  rw [back_dot]
  exact hq.positive _ (hm hx) _ (tangent_change hφ hm hx hu) ((hi _ hx).nonzero hu hn)

lemma back_comp (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) (x : V3)
    (h : IsothermalAt (back φ q) ψ x) : IsothermalAt q (φ ∘ ψ) x := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c,hc,fun u v hu hv => ?_⟩
  rw [comp_apply,fderiv_comp _ (hφ.differentiable one_ne_zero _)
    (hψ.differentiable one_ne_zero _),ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,← back_dot]
  exact he u v hu hv

lemma rotation_bij (T : SkyRot) : BijOn T.R S2 S2 := by
  refine ⟨fun x hx => (T.hdot x x).trans hx, fun x _ y _ h => ?_, fun x hx => ?_⟩
  · rw [← inv_left T x,h,inv_left]
  exact ⟨T.Rinv x,(inv_dot T x x).trans hx,T.hinv _⟩

lemma rotated (T : SkyRot) (x : V3)
    (h : IsothermalAt q φ (T.R x)) (hs : ContDiff ℝ 1 φ) :
    IsothermalAt q (φ ∘ T.R) x := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c,hc,fun u v hu hv => ?_⟩
  rw [comp_apply,fderiv_comp _ (hs.differentiable one_ne_zero _) T.R.differentiableAt,
    T.R.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  rw [he _ _ ((T.hdot u x).trans hu) ((T.hdot v x).trans hv),T.hdot]

end

end NullPenrose.Uniformization.Global
