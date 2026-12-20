module

public import NullPenrose.Uniformization.BondiScaledAlgebra

/-!
# Smooth composition and tails in differentiated estimates

The derivative and the Euler derivative obey the same bilinear
product rule. This gives decay estimates for smooth functions of
small tensors, including the angular square root and the rotation by
the integrated spin.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

open Asymptotics
open scoped ContDiff

namespace ScaledOrder
variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n k : ℕ} {F : Base3 → Y} {f : Y → Z}

lemma order (h : ScaledOrder n k F) : Order n k F := by
  induction k generalizing Y with
  | zero => exact ⟨h.continuous,h.value⟩
  | succ k ih => exact ⟨h.diff,h.value,ih h.ambient⟩

lemma compose (h : ScaledOrder 0 k F)
    (ht : ∀ x, ∃ y, Tendsto F (skyEnd x) (𝓝 y))
    (hf : ContDiff ℝ k f) : ScaledOrder 0 k (f ∘ F) := by
  induction k generalizing Z with
  | zero =>
    refine ⟨hf.continuous.comp h.continuous,uniform_iff.mpr fun x => ?_⟩
    obtain ⟨y,hy⟩ := ht x
    simp only [pow_zero,one_mul]
    exact ((hf.continuous.tendsto _).comp hy).norm.isBigO_one ℝ
  | succ k ih =>
    have hv : Uniform 0 (f ∘ F) := by
      rw [uniform_iff]
      intro x
      obtain ⟨y,hy⟩ := ht x
      simp only [pow_zero,one_mul]
      exact ((hf.continuous.tendsto _).comp hy).norm.isBigO_one ℝ
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at hf
    have hc := ih h.lower hf.2.2
    have he : fderiv ℝ (f ∘ F) = fun z =>
        (fderiv ℝ f (F z)).comp (fderiv ℝ F z) :=
      funext fun z => fderiv_comp z (hf.1 _) (h.diff z)
    refine ⟨hf.1.comp h.diff,hv,?_,?_⟩
    · rw [he]
      exact hc.bilinear h.ambient (ContinuousLinearMap.compL ℝ Base3 Y Z)
    have hr : radial (f ∘ F) = fun z => fderiv ℝ f (F z) (radial F z) := by
      funext z
      rw [radial,he,ContinuousLinearMap.comp_apply,radial,map_smul]
    rw [hr]
    exact hc.bilinear h.dilation (ContinuousLinearMap.apply ℝ Z).flip

lemma preserve (h : ScaledOrder (n+1) (k+1) F) (hf : ContDiff ℝ (k+1) f) (h₀ : f 0 = 0) :
    ScaledOrder (n+1) (k+1) (f ∘ F) := by
  rw [contDiff_succ_iff_fderiv] at hf
  have hv : Uniform (n+1) (f ∘ F) := by
    rw [uniform_iff]
    intro x
    have he := (hf.1 0).isBigO_sub.comp_tendsto (h.value.zero x)
    simp only [Function.comp_def,h₀,sub_zero] at he
    have ha := ((isBigO_refl (fun z : Base3 => z.1 ^ (n+1)) _).mul he.norm_norm).trans
      (uniform_iff.mp h.value x)
    exact ha
  have hc := (h.lower.weaken (Nat.zero_le _)).compose
    (fun x => ⟨_,h.value.zero x⟩) hf.2.2
  have he : fderiv ℝ (f ∘ F) = fun z =>
      (fderiv ℝ f (F z)).comp (fderiv ℝ F z) :=
    funext fun z => fderiv_comp z (hf.1 _) (h.diff z)
  refine ⟨hf.1.comp h.diff,hv,?_,?_⟩
  · rw [he]
    exact (hc.bilinear h.ambient (ContinuousLinearMap.compL ℝ Base3 Y Z)).weaken (by omega)
  have hr : radial (f ∘ F) = fun z => fderiv ℝ f (F z) (radial F z) := by
    funext z
    rw [radial,he,ContinuousLinearMap.comp_apply,radial,map_smul]
  rw [hr]
  exact (hc.bilinear h.dilation (ContinuousLinearMap.apply ℝ Z).flip).weaken (by omega)

lemma tail [CompleteSpace Y] (h : ScaledOrder (n+1) k F) (hn : 0 < n) :
    ScaledOrder n k (primitive F) := by
  induction k generalizing Y with
  | zero => exact ⟨primitive_continuous hn h.continuous h.value,
      h.value.primitive_order hn h.continuous⟩
  | succ k ih =>
    have hc : ContDiff ℝ 1 F := by
      simpa using (h.order.of_le (Nat.succ_le_succ (Nat.zero_le k))).smooth
    have hd := primitive_deriv hn hc h.value h.ambient.value
    refine ⟨fun z => (hd z).differentiableAt,h.value.primitive_order hn h.continuous,?_,?_⟩
    · rw [show fderiv ℝ (primitive F) = primitive (fderiv ℝ F) from funext fun z =>
        (hd z).fderiv]
      have : CompleteSpace (Base3 →L[ℝ] Y) := ContinuousLinearMap.instCompleteSpace
      exact ih h.ambient
    have hr : radial (primitive F) = fun z => z.1 • -F z := by
      funext z
      rw [radial,primitive_radial hn hc h.value h.ambient.value]
    rw [hr]
    exact h.lower.neg.radius

lemma clm {L : Base3 → Y →L[ℝ] Z} {m : ℕ} (h : ScaledOrder n k L)
    (g : ScaledOrder m k F) : ScaledOrder (n+m) k (fun z => L z (F z)) :=
  h.bilinear g (ContinuousLinearMap.apply ℝ Z).flip

lemma div_const {g : Base3 → ℝ} (h : ScaledOrder n k g) (a : ℝ) :
    ScaledOrder n k (fun z => g z / a) := by
  simp only [div_eq_mul_inv]
  exact h.mul (const _)

end ScaledOrder

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
