module

public import NullPenrose.Uniformization.GlobalGradients

/-!
# Closed forms and rotational tests

Stokes' formula implies that smooth exact forms annihilate all
rotated gradients. Conversely, the normalized polynomial tests detect
pointwise closedness of every C¹ tangent representative.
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



open Matrix
open NullPenrose.Characteristic (grad grad_dot contDiff_grad)

/-- Intrinsic closedness of the one-form represented by an ambient field. -/
def ClosedForm (X : V3 → V3) : Prop :=
  ∀ x, x ⬝ᵥ x = 1 → ∀ u v, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
    fderiv ℝ X x u ⬝ᵥ v = fderiv ℝ X x v ⬝ᵥ u

def TangentForm (X : V3 → V3) : Prop :=
  ∀ x, x ⬝ᵥ x = 1 → X x ⬝ᵥ x = 0

lemma ClosedForm.of_curl {X : V3 → V3} (h : ∀ θ φ, curlS X θ φ = 0) : ClosedForm X := by
  intro x hx u v hu hv
  obtain ⟨θ,φ,rfl⟩ := exists_nVec_eq hx
  have h₁ := (frameS θ φ).decomp u
  have h₂ := (frameS θ φ).decomp v
  rw [hu,zero_smul,add_zero] at h₁
  rw [hv,zero_smul,add_zero] at h₂
  have h₃ := h θ φ
  rw [curlS,sub_eq_zero] at h₃
  rw [h₁,h₂]
  simp only [map_add,map_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,h₃]
  ring

lemma spin_div (φ : Smooth) (θ ψ : ℝ) :
    divS (fun x => x ⨯₃ grad φ.val x) θ ψ = 0 := by
  have hφ : ContDiff ℝ 2 φ.val := φ.smooth.of_le (by simp)
  have hd := (contDiff_grad hφ).differentiable one_ne_zero
  let x := nVec θ ψ
  have hs (u v : V3) :
      fderiv ℝ (grad φ.val) x u ⬝ᵥ v = fderiv ℝ (fderiv ℝ φ.val) x u v := by
    let H := ContinuousLinearMap.apply ℝ ℝ v
    have he : (dotLV v) ∘ grad φ.val = H ∘ (fderiv ℝ φ.val) := by
      funext y
      change v ⬝ᵥ grad φ.val y = _
      rw [dotProduct_comm,grad_dot]
      rfl
    have hh := congrArg (fun g => fderiv ℝ g x u) he
    simp only [fderiv_comp _ (dotLV v).differentiableAt (hd _), fderiv_comp _ H.differentiableAt
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply] at hh
    rw [dotProduct_comm]
    exact hh
  rw [divS_cross_field (contDiff_grad hφ),curlS,hs,hs,
    hφ.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _,sub_self,neg_zero]


def spin (φ : Smooth) (x : V3) := x ⨯₃ grad φ.val x

lemma spin_smooth (φ : Smooth) : ContDiff ℝ 1 (spin φ) :=
  by
    have h : ContDiff ℝ 2 φ.val := φ.smooth.of_le (by simp)
    exact contDiff_cross_field (k := 1) (contDiff_grad h)

lemma spin_tangent (φ : Smooth) : TangentForm (spin φ) := fun _ _ => cross_self_dot _ _

lemma exact_spin (φ ψ : Smooth) :
    ∫ x, spin φ (pt x) ⬝ᵥ slope ψ (pt x) ∂skyMeasure = 0 := by
  have ht (x : Sph) : project (pt x) (spin φ (pt x)) = spin φ (pt x) :=
    project_eq (by rw [dotProduct_comm]; exact cross_self_dot _ _)
  have hh := integral_mul_divS ψ.c1 (spin_smooth φ) (spin_tangent φ)
  have hd (θ ψ : ℝ) : divS (spin φ) θ ψ = 0 := spin_div φ θ ψ
  simp only [hd,mul_zero,integral_zero,eq_neg_iff_add_eq_zero,zero_add] at hh
  have hc : Continuous (fun x : Sph => spin φ (pt x) ⬝ᵥ slope ψ (pt x)) :=
    ((spin_smooth φ).continuous.comp continuous_pt).dotProduct
      ((slope_cont ψ).comp continuous_pt)
  rw [integral_skyMeasure hc.aestronglyMeasurable]
  have he (y : Sph) : spin φ (pt y) ⬝ᵥ slope ψ (pt y) =
      fderiv ℝ ψ.val (pt y) (spin φ (pt y)) := by
    rw [dotProduct_comm,slope_dot,ht]
  simp_rw [he]
  exact hh

lemma smooth_tests {D : SF} (h : ∀ φ : Smooth,
    ∫ x, D x * φ.val (pt x) ∂skyMeasure = 0) : D = 0 := by
  have he (x : Sph) (n : ℕ) : smoothen n (incl D) x = 0 := by
    rw [smoothen_incl]
    exact h ⟨Mollifier.kernel n (pt x),Mollifier.smooth n (pt x)⟩
  ext x
  have ht := ((ContinuousMap.evalCLM ℝ x).continuous.tendsto _).comp (smoothen_tendsto D)
  exact tendsto_nhds_unique ht (by
    change Tendsto (fun n => smoothen n (incl D) x) atTop (𝓝 (0:ℝ))
    simp only [he]
    exact tendsto_const_nhds)

lemma spin_dual (φ : Smooth) (u x : V3) :
    spin φ x ⬝ᵥ u = -fderiv ℝ φ.val x (x ⨯₃ u) := by
  rw [spin,← grad_dot]
  simp only [dot3,cross_apply]
  simp
  ring

lemma closed_of_tests {X : V3 → V3} (hX : ContDiff ℝ 1 X) (hx : TangentForm X)
    (h : ∀ φ : Smooth, ∫ x, spin φ (pt x) ⬝ᵥ X (pt x) ∂skyMeasure = 0) :
    ClosedForm X := by
  let D := trace (curlA X) (continuous_curlA hX)
  have he : D = 0 := by
    apply smooth_tests
    intro φ
    have hd := φ.c1.continuous.comp continuous_pt
    have hh := (spin_smooth φ).continuous.comp continuous_pt
    have hb := hX.continuous.comp continuous_pt
    have hg := h φ
    rw [integral_skyMeasure (f := fun x => spin φ (pt x) ⬝ᵥ X (pt x))
      (hh.dotProduct hb).aestronglyMeasurable] at hg
    simp only [spin_dual,pt_skyPt,integral_neg,neg_eq_zero] at hg
    rw [integral_skyMeasure (f := fun x => D x * φ.val (pt x))
      (D.continuous.mul hd).aestronglyMeasurable]
    have h₁ (z : ℝ × ℝ) : D (skyPt z) * φ.val (pt (skyPt z)) =
        φ.val (nVec z.1 z.2) * curlS X z.1 z.2 := by
      rw [mul_comm,curlS_eq_curlA]
      rfl
    simp_rw [h₁]
    rw [integral_mul_curlS φ.c1 hX hx]
    exact hg
  apply ClosedForm.of_curl
  intro θ ψ
  rw [curlS_eq_curlA]
  exact DFunLike.congr_fun he (skyPt (θ,ψ))

end

end NullPenrose.Uniformization.Global
