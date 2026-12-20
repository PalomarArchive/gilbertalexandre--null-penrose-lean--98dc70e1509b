module

public import NullPenrose.Uniformization.SobolevAngular
public import NullPenrose.Uniformization.BondiSection

/-!
# Classical coefficients in the angular geometry

The weak gradient from the first-order Sobolev graph agrees with the
projected derivative of a classical ambient trace and permits testing
the divergence of any continuously differentiable tangential field.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open MeasureTheory Filter Topology
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Sobolev

variable {α : Exponent} [S : FunctionScale α]

structure ClassicalGradient (D : Gradient) : Prop where
  trace : ∀ (f : Scalar) (k : Fin 3) (F : V3 → ℝ), ContDiff ℝ 1 F →
    (∀ x, f x = F (pt x)) →
    ∀ᵐ x ∂skyMeasure, D.op f x k = tangentD k F (pt x)
  parts : ∀ (f : Scalar) (X : Fin 3 → V3 → ℝ), (∀ k, ContDiff ℝ 1 (X k)) →
    (∀ x : Sph, ∑ k, pt x k * X k (pt x) = 0) →
    (∫ x, f x * roundDiv X x ∂skyMeasure) =
      -(∫ x, ∑ k, D.op f x k * X k (pt x) ∂skyMeasure)

theorem classical_sobolev (p : Sobolev.Index) :
    @ClassicalGradient (alpha p) (scale p) (bondiGradient p) := by
  let s := scale p
  exact ⟨fun f k _ hF hf => gradient_ae f k hF hf,
    fun f _ hX ht => divergence_parts f hX ht⟩

variable {D : Gradient}

lemma gradient_product_integrable (f : Scalar) (X : Fin 3 → V3 → ℝ)
    (hX : ∀ k, Continuous (X k)) (D : Gradient) :
    Integrable (fun x => ∑ k, D.op f x k * X k (pt x)) skyMeasure := by
  apply integrable_finsetSum
  intro k _
  have h : Integrable (fun x => D.op f x k) skyMeasure :=
    (EuclideanSpace.proj k : Fit.E3 →L[ℝ] ℝ).integrable_comp (form_integrable _)
  simp_rw [mul_comm]
  exact h.bdd_mul ((hX k).comp continuous_pt).aestronglyMeasurable
    (.of_forall fun x => (trace (X k) (hX k)).norm_coe_le_norm x)

lemma tested_divergence (hD : ClassicalGradient D) (f : Scalar)
    {X : Fin 3 → V3 → ℝ} (hX : ∀ k, ContDiff ℝ 1 (X k))
    (ht : ∀ x : Sph, ∑ k, pt x k * X k (pt x) = 0) :
    Avg (fun x => ∑ k, D.op f x k * X k (pt x))
      (-(∫ x, f x * roundDiv X x ∂skyMeasure)) := by
  refine ⟨gradient_product_integrable f X (fun k => (hX k).continuous) D, ?_⟩
  rw [hD.parts f X hX ht, neg_neg]

end

end NullPenrose.Uniformization.Bondi
