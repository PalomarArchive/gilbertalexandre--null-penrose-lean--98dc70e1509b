module

public import NullPenrose.Uniformization.GlobalPlane

/-!
# The first-order conformal system

Applying the elliptic Hodge decomposition and integrating the two
closed forms supplies real functions u and v. They make the complex
coframe exp(u + iv)(dx + (a + ib)dy) closed on the plane.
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



open Bornology
open scoped Matrix
open CK.Chart (point point_unit den B C speed)

lemma cross_B (z : ℂ) (u : V3) :
    (point z ⨯₃ u) ⬝ᵥ B z = u ⬝ᵥ C z := by
  rw [dotProduct_comm,← triple_product_permutation,← cross_anticomm,Chart.cross_B,neg_neg]

lemma cross_C (z : ℂ) (u : V3) :
    (point z ⨯₃ u) ⬝ᵥ C z = -(u ⬝ᵥ B z) := by
  rw [dotProduct_comm,← triple_product_permutation,← cross_anticomm,Chart.cross_C,dotProduct_neg]

lemma dchart_dx {u : ℂ → ℝ} {X : V3 → V3}
    (h : ∀ z, HasFDerivAt u (chartForm X point z) z) (z : ℂ) :
    dx u z = speed z * (X (point z) ⬝ᵥ B z) := by
  rw [dx,(h z).fderiv,chartForm_apply,dpoint]
  simp [dotProduct_smul]

lemma dchart_dy {u : ℂ → ℝ} {X : V3 → V3}
    (h : ∀ z, HasFDerivAt u (chartForm X point z) z) (z : ℂ) :
    dy u z = speed z * (X (point z) ⬝ᵥ C z) := by
  rw [dy,(h z).fderiv,chartForm_apply,dpoint]
  simp [dotProduct_smul]


namespace Plane

variable {k : ℕ} (H : Plane k)

lemma forcing_B (z : ℂ) : speed z * (H.forcing (point z) ⬝ᵥ B z) =
    dx H.a z - H.a z * H.ratio z := by
  rw [forcing_point,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,dotProduct_comm (C z),Chart.BC,Chart.B_sq]
  linear_combination (dx H.a z - H.a z * H.ratio z) * speed_den z

lemma forcing_C (z : ℂ) : speed z * (H.forcing (point z) ⬝ᵥ C z) = H.ratio z := by
  rw [forcing_point,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,Chart.BC,Chart.C_sq]
  linear_combination (H.ratio z) * speed_den z

def conjugate (X : V3 → V3) (x : V3) := x ⨯₃ (H.elliptic x (X x) - H.forcing x)

def System (u v : ℂ → ℝ) : Prop :=
  ∀ z, dy u z - H.a z * dx u z + H.b z * dx v z = dx H.a z ∧
    dy v z - H.a z * dx v z - H.b z * dx u z = dx H.b z

theorem solves {X : V3 → V3} {u v : ℂ → ℝ}
    (hu : ∀ z, HasFDerivAt u (chartForm (H.conjugate X) point z) z)
    (hv : ∀ z, HasFDerivAt v (chartForm X point z) z) : H.System u v := by
  intro z
  have hp := H.pos z
  rw [dchart_dx hu,dchart_dy hu,dchart_dx hv,dchart_dy hv,conjugate,
    cross_B,cross_C,sub_dotProduct,sub_dotProduct,H.elliptic_point,tri_B,tri_C,
    mul_sub,H.forcing_C,mul_neg,mul_sub,H.forcing_B,ratio]
  constructor <;> field_simp <;> ring

theorem primitives (D : Plane (k+3)) (hk : 1 ≤ k) :
    ∃ u v : ℂ → ℝ, ContDiff ℝ (k+1 : ℕ) u ∧ ContDiff ℝ (k+1 : ℕ) v ∧ D.System u v ∧
      (∃ c, Tendsto u (cobounded ℂ) (𝓝 c)) ∧ (∃ c, Tendsto v (cobounded ℂ) (𝓝 c)) := by
  have ha : ContDiff ℝ (k+2 : ℕ) D.elliptic :=
    D.elliptic_smooth.of_le (by exact_mod_cast (show k+2 ≤ k+3 by omega))
  have hb : ContDiff ℝ (k+2 : ℕ) D.forcing := forcing_smooth D
  obtain ⟨X,hX,_,hc,hq⟩ := hodge hk ha hb D.elliptic_pos
  have he : ContDiff ℝ k (D.conjugate X) := by
    have he' : ContDiff ℝ k (fun x => D.elliptic x (X x) - D.forcing x) :=
      ((ha.of_le (by exact_mod_cast Nat.le_add_right k 2)).clm_apply hX).sub
        (hb.of_le (by exact_mod_cast Nat.le_add_right k 2))
    exact contDiff_cross_field (k := ↑k) he'
  obtain ⟨u,hu,hu',lu⟩ := primitive hk he hq
  obtain ⟨v,hv,hv',lv⟩ := primitive hk hX hc
  exact ⟨u,v,hu,hv,D.solves hu' hv',lu,lv⟩

end Plane

end

end NullPenrose.Uniformization.Global
