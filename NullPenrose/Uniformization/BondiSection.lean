module

public import NullPenrose.Uniformization.BondiCurvature
public import NullPenrose.Uniformization.BondiShearDivergence

/-!
# Angular geometry of a luminosity section

The angular hypotheses are identities in the original generator
labels. They determine the estimates used both in the radial
equations and in replacing the measured null weights.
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

variable {α : Exponent} [S : FunctionScale α]

namespace Gradient

variable (D : Gradient)

def sectionCost := 12 + 2 * ‖D.op‖ + D.curvatureCost + D.shearCost

lemma sectionCost_large : 12 ≤ D.sectionCost := by
  unfold sectionCost
  linarith [D.curvatureCost_pos, D.shearCost_pos, norm_nonneg D.op]

lemma sectionCost_pos : 0 < D.sectionCost := lt_of_lt_of_le (by norm_num) D.sectionCost_large

lemma curvatureCost_le : D.curvatureCost ≤ D.sectionCost := by
  unfold sectionCost
  linarith [D.shearCost_pos, norm_nonneg D.op]

lemma shearCost_le : D.shearCost ≤ D.sectionCost := by
  unfold sectionCost
  linarith [D.curvatureCost_pos, norm_nonneg D.op]

lemma gradientCost_le : 2 * ‖D.op‖ ≤ D.sectionCost := by
  unfold sectionCost
  linarith [D.curvatureCost_pos, D.shearCost_pos]

end Gradient

/-- Geometric data on one angular section with `D` the round gradient,
`A` the angular metric, `B` its radial derivative, `w` the connection
and `Y` the divergence of the shear. -/
structure Section (D : Gradient) (A B : M) (w Y : OneForm) (F : AngularData) : Prop where
  covariant : Covariant A
  determinant : UnitArea A
  tangent : Tangent w
  curvature : WeakCurvature D A (density F.hk)
  divergence : WeakDivergence D A w (density F.hd)
  square : ∀ᵐ x ∂skyMeasure, F.sq x = dualSquare A x (w x)
  shear : ShearDivergence D A B Y

variable {D : Gradient} {A B : M} {w Y : OneForm} {F : AngularData}

theorem Section.estimates (h : Section D A B w Y F) (hs : ‖A - round‖ ≤ 1/24) :
    F.Estimates D.sectionCost ‖A - round‖ ‖w‖ ‖density F.hz‖ ‖P w‖ := by
  have h₁ := D.sectionCost_large
  have h₂ := D.curvatureCost_le
  refine ⟨norm_nonneg _, le_mul_of_one_le_left (norm_nonneg _) (by linarith),
    (h.curvature.norm h.covariant h.determinant hs).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)),
    (h.divergence.norm hs).trans (mul_le_mul_of_nonneg_right D.gradientCost_le (norm_nonneg _)),
    (square_average hs h.tangent F.hs h.square).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)),
    (h.curvature.low h.covariant h.determinant hs).mono
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)), ?_⟩
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (h.divergence.low h.tangent).mono (mul_le_mul_of_nonneg_right h₁ (by positivity))

theorem Section.connection {g : ℝ → M} {t : ℝ}
    (h : Section D (g t) B w Y F) (hs : ‖g t - round‖ ≤ 1/24)
    (hd : HasDerivAt g B t) (hc : ∀ᶠ r in 𝓝 t, Covariant (g r))
    (hu : ∀ᶠ r in 𝓝 t, UnitArea (g r)) :
    ‖Y‖ ≤ D.sectionCost * ‖B‖ ∧
    ‖P Y‖ ≤ D.sectionCost * (‖g t - round‖ * ‖B‖) :=
  ⟨(h.shear.norm hs (covariant_deriv hd hc)).trans
    (mul_le_mul_of_nonneg_right D.shearCost_le (norm_nonneg _)),
    (h.shear.projected hs hd hc hu).trans (mul_le_mul_of_nonneg_right D.shearCost_le
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))⟩

end NullPenrose.Uniformization.Bondi
