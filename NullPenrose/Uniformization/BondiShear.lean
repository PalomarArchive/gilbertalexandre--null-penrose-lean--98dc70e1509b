module

public import NullPenrose.Uniformization.BondiTrace

/-!
# Actual shear and nonaffinity of a luminosity end

For an area-preserving family, the tangential cofactor is the inverse.
The shape operator `S = h⁻¹ h′ / 2` is trace free, so
`tr(S²) = −det(h′)/2`. This gives a quadratic estimate in the angular
algebra without a separate uniform inverse-metric hypothesis.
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

variable {A B : M} {x : Sph} {u v : V3}


/-- The two-dimensional adjugate of a tangential symmetric form. -/
def cofactor (A : M) : M := fun p => Sky.tr A * round p - A p

lemma cofactor_mat (A : M) (x : Sph) (u : V3) :
    mat (cofactor A) x u = Sky.tr A x • project (pt x) u - mat A x u := by
  rw [← mat_round]
  ext i
  simp only [mat_apply, cofactor, Fin.sum_univ_three, Scalar.sub_apply, Scalar.mul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma cofactor_covariant (ha : Covariant A) : Covariant (cofactor A) := by
  constructor
  · intro x
    rw [cofactor_mat, project_self, ha.normal, smul_zero, sub_zero]
  intro x u v
  simp only [cofactor_mat, sub_dotProduct, smul_dotProduct, project_symm (pt x) u v, ha.symm x u v]

lemma comp_cofactor_component (ha : Covariant A) (hb : Covariant B) (F : Frame u v (pt x))
    (p : V3) :
    mat (cofactor A) x (mat B x p) ⬝ᵥ u =
      (mat A x v ⬝ᵥ v) * (mat B x p ⬝ᵥ u) - (mat A x u ⬝ᵥ v) * (mat B x p ⬝ᵥ v) ∧
    mat (cofactor A) x (mat B x p) ⬝ᵥ v =
      (mat A x u ⬝ᵥ u) * (mat B x p ⬝ᵥ v) - (mat A x u ⬝ᵥ v) * (mat B x p ⬝ᵥ u) := by
  have hu : pt x ⬝ᵥ u = 0 := by rw [dotProduct_comm, F.hux]
  have hv : pt x ⬝ᵥ v = 0 := by rw [dotProduct_comm, F.hvx]
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, F.huv]
  simp only [← tensorComp_mat, component_product (cofactor A) hb F, cofactor_mat,
    sub_dotProduct, smul_dotProduct, smul_eq_mul, project_eq hu, project_eq hv,
    tr_frame (ha.normal x) F, F.hu, F.hv, F.huv, hvu, ha.symm x v u]
  constructor <;> ring

theorem cofactor_inverse (ha : Covariant A) (h : UnitArea A) (x : Sph) (p : V3) :
    mat (cofactor A) x (mat A x p) = project (pt x) p := by
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  have he (q : V3) := comp_cofactor_component ha ha F q
  have h₁ : mat (cofactor A) x (mat A x u) = u := by
    conv_lhs => rw [F.decomp (mat (cofactor A) x (mat A x u))]
    have he₁ : mat (cofactor A) x (mat A x u) ⬝ᵥ u = 1 := by
      rw [(he u).1]
      linarith only [h x u v F]
    have he₂ : mat (cofactor A) x (mat A x u) ⬝ᵥ v = 0 := by rw [(he u).2]; ring
    rw [he₁, he₂, tangential (cofactor_covariant ha)]
    simp
  have h₂ : mat (cofactor A) x (mat A x v) = v := by
    conv_lhs => rw [F.decomp (mat (cofactor A) x (mat A x v))]
    have he₁ : mat (cofactor A) x (mat A x v) ⬝ᵥ u = 0 := by
      rw [(he v).1, ha.symm x v u]
      ring
    have he₂ : mat (cofactor A) x (mat A x v) ⬝ᵥ v = 1 := by
      rw [(he v).2, ha.symm x v u]
      linarith only [h x u v F]
    rw [he₁, he₂, tangential (cofactor_covariant ha)]
    simp
  have hu : pt x ⬝ᵥ u = 0 := by rw [dotProduct_comm, F.hux]
  have hv : pt x ⬝ᵥ v = 0 := by rw [dotProduct_comm, F.hvx]
  rw [F.decomp p]
  simp only [map_add, map_smul, h₁, h₂, project_self, project_eq hu, project_eq hv,
    ha.normal x, map_zero]

/-- Endomorphism `h⁻¹ h′/2` on the tangent bundle. -/
def shear (A B : M) := (1/2 : ℝ) • tensorComp (cofactor A) B

lemma shear_mat (A B : M) (x : Sph) (p : V3) :
    mat (shear A B) x p = (1/2 : ℝ) • mat (cofactor A) x (mat B x p) := by
  rw [shear, mat_smul, smul_apply, tensorComp_mat]

lemma shear_normal (A : M) (hb : Covariant B) (x : Sph) :
    mat (shear A B) x (pt x) = 0 := by
  rw [shear_mat, hb.normal, map_zero, smul_zero]

lemma twice_trace_shear (ha : Covariant A) (hb : Covariant B) :
    (2 : ℝ) • Sky.tr (shear A B) = mixedDet A B := by
  ext x
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  simp only [Scalar.smul_apply, tr_frame (shear_normal A hb x) F, mixedDet_frame ha hb F,
    shear_mat, smul_dotProduct, smul_eq_mul, (comp_cofactor_component ha hb F u).1,
    (comp_cofactor_component ha hb F v).2, hb.symm x v u]
  ring

lemma trace_square_frame (hn : mat A x (pt x) = 0) (F : Frame u v (pt x)) :
    Sky.tr (tensorComp A A) x = (Sky.tr A x) ^ 2 - 2 *
      ((mat A x u ⬝ᵥ u) * (mat A x v ⬝ᵥ v) - (mat A x u ⬝ᵥ v) * (mat A x v ⬝ᵥ u)) := by
  have hn' : mat (tensorComp A A) x (pt x) = 0 := by rw [tensorComp_mat, hn, map_zero]
  rw [tr_frame hn' F, tr_frame hn F, tensorComp_mat, tensorComp_mat]
  conv_lhs => rw [F.decomp (mat A x u), F.decomp (mat A x v)]
  simp only [map_add, map_smul, hn, smul_zero, add_zero, add_dotProduct, smul_dotProduct,
    smul_eq_mul]
  ring

lemma determinant_shear_frame (ha : Covariant A) (hb : Covariant B)
    (h : UnitArea A) (F : Frame u v (pt x)) :
    (mat (shear A B) x u ⬝ᵥ u) * (mat (shear A B) x v ⬝ᵥ v) -
      (mat (shear A B) x u ⬝ᵥ v) * (mat (shear A B) x v ⬝ᵥ u) = mixedDet B B x / 8 := by
  have he := h x u v F
  simp only [mixedDet_frame hb hb F, shear_mat, smul_dotProduct, smul_eq_mul,
    (comp_cofactor_component ha hb F u).1, (comp_cofactor_component ha hb F u).2,
    (comp_cofactor_component ha hb F v).1, (comp_cofactor_component ha hb F v).2, hb.symm x v u]
  linear_combination ((mat B x u ⬝ᵥ u) * (mat B x v ⬝ᵥ v) - (mat B x u ⬝ᵥ v) ^ 2) / 4 * he

def shearSq (A B : M) := Sky.tr (tensorComp (shear A B) (shear A B))

lemma shear_square (ha : Covariant A) (hb : Covariant B) (h : UnitArea A)
    (hd : mixedDet A B = 0) :
    shearSq A B = (-1/4 : ℝ) • mixedDet B B := by
  have hz := (twice_trace_shear ha hb).trans hd
  have h0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  ext x
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  rw [shearSq, trace_square_frame (shear_normal A hb x) F,
    determinant_shear_frame ha hb h F, h0, Scalar.zero_apply, Scalar.smul_apply]
  ring

/-- The scalar nonaffinity, with the manuscript's choice of twice
outgoing matter flux. -/
def nonaffinity (r : ℝ) (A B : M) (j : Scalar) : Scalar :=
  (r / 2) • (shearSq A B + (2:ℝ) • j)

theorem shear_sq_norm (ha : Covariant A) (hb : Covariant B) (h : UnitArea A)
    (hd : mixedDet A B = 0) : ‖shearSq A B‖ ≤ 9/2 * ‖B‖ ^ 2 := by
  rw [shear_square ha hb h hd, norm_smul]
  refine (mul_le_mul_of_nonneg_left (mixedDet_norm _ _) (norm_nonneg _)).trans_eq ?_
  norm_num [Real.norm_eq_abs]
  ring

theorem nonaffinity_norm {g : ℝ → M} {t : ℝ} (ht : 0 ≤ t) (j : Scalar)
    (hd : HasDerivAt g B t)
    (hc : ∀ᶠ r in 𝓝 t, Covariant (g r)) (h : ∀ᶠ r in 𝓝 t, UnitArea (g r)) :
    ‖nonaffinity t (g t) B j‖ ≤ 3 * t * (‖B‖ ^ 2 + ‖j‖) := by
  have hs := shear_sq_norm hc.self_of_nhds (covariant_deriv hd hc) h.self_of_nhds
    (area_deriv hd hc h).1
  rw [nonaffinity, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hs le_rfl))
    (by positivity)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  linarith only [mul_nonneg ht (norm_nonneg j), mul_nonneg ht (sq_nonneg ‖B‖)]

end NullPenrose.Uniformization.Bondi
