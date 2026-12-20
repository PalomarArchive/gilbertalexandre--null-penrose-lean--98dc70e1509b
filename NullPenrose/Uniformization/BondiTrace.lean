module

public import NullPenrose.Uniformization.SkyTensors

/-!
# The luminosity determinant and its first variation

The polar form of twice the two-dimensional determinant is
`tr A tr B − tr (A B)`. This identity gives both quadratic trace
estimates, including the differentiated estimate needed for the
connection projection.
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

/-- Composition in the ambient sky representation. -/
def tensorComp (A B : M) : M := fun p =>
  ∑ j, A (j, p.2) * B (p.1, j)

lemma tensorComp_mat (A B : M) (x : Sph) (u : V3) :
    mat (tensorComp A B) x u = mat A x (mat B x u) := by
  ext i
  simp only [mat_apply, tensorComp, Fin.sum_univ_three, Scalar.add_apply, Scalar.mul_apply]
  ring

lemma tensorComp_norm (A B : M) : ‖tensorComp A B‖ ≤ 3 * (‖A‖ * ‖B‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  unfold tensorComp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    (norm_mul_le _ _).trans (mul_le_mul (norm_le_pi_norm A (j, p.2))
      (norm_le_pi_norm B (p.1, j)) (norm_nonneg _) (norm_nonneg _))).trans_eq ?_)
  simp

lemma trace_norm (A : M) : ‖Sky.tr A‖ ≤ 3 * ‖A‖ := by
  unfold Sky.tr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    norm_le_pi_norm A (i,i)).trans_eq ?_)
  simp

def mixedDet (A B : M) : Scalar := Sky.tr A * Sky.tr B - Sky.tr (tensorComp A B)

lemma mixedDet_norm (A B : M) : ‖mixedDet A B‖ ≤ 18 * (‖A‖ * ‖B‖) := by
  unfold mixedDet
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul (trace_norm A) (trace_norm B) (norm_nonneg _)
      (by positivity)))
    ((trace_norm _).trans (mul_le_mul_of_nonneg_left (tensorComp_norm A B)
      (by norm_num)))).trans_eq ?_)
  ring

lemma tangential (h : Covariant A) (x : Sph) (p : V3) : mat A x p ⬝ᵥ pt x = 0 := by
  rw [h.symm, h.normal, zero_dotProduct]

lemma component_product (A : M) (hb : Covariant B)
    (F : Frame u v (pt x)) (p q : V3) :
    mat (tensorComp A B) x p ⬝ᵥ q =
      (mat B x p ⬝ᵥ u) * (mat A x u ⬝ᵥ q) + (mat B x p ⬝ᵥ v) * (mat A x v ⬝ᵥ q) := by
  rw [tensorComp_mat]
  conv_lhs => rw [F.decomp (mat B x p)]
  simp only [map_add, map_smul, tangential hb, zero_smul, add_zero, add_dotProduct,
    smul_dotProduct, smul_eq_mul]

lemma mixedDet_frame (ha : Covariant A) (hb : Covariant B) (F : Frame u v (pt x)) :
    mixedDet A B x = (mat A x u ⬝ᵥ u) * (mat B x v ⬝ᵥ v) +
      (mat A x v ⬝ᵥ v) * (mat B x u ⬝ᵥ u) - 2 * (mat A x u ⬝ᵥ v) * (mat B x u ⬝ᵥ v) := by
  have hn : mat (tensorComp A B) x (pt x) = 0 := by rw [tensorComp_mat, hb.normal, map_zero]
  unfold mixedDet
  simp only [Scalar.sub_apply, Scalar.mul_apply, tr_frame (ha.normal x) F,
    tr_frame (hb.normal x) F, tr_frame hn F, component_product A hb F,
    ha.symm x v u, hb.symm x v u]
  ring

/-- Unit determinant in every oriented orthonormal tangent frame. -/
def UnitArea (A : M) : Prop := ∀ (x : Sph) (u v : V3), Frame u v (pt x) →
  (mat A x u ⬝ᵥ u) * (mat A x v ⬝ᵥ v) - (mat A x u ⬝ᵥ v) ^ 2 = 1

lemma round_area : UnitArea round := by
  intro x u v F
  have hu : pt x ⬝ᵥ u = 0 := by rw [dotProduct_comm, F.hux]
  have hv : pt x ⬝ᵥ v = 0 := by rw [dotProduct_comm, F.hvx]
  simp [mat_round, project_eq hu, project_eq hv, F.hu, F.hv, F.huv]

lemma perturbation (ha : Covariant A) : Covariant (A - round) :=
  H.sub_mem ha round_covariant

lemma area_trace (ha : Covariant A) (h : UnitArea A) :
    Sky.tr (A - round) = (-1/2 : ℝ) • mixedDet (A - round) (A - round) := by
  ext x
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  have hu : pt x ⬝ᵥ u = 0 := by rw [dotProduct_comm, F.hux]
  have hv : pt x ⬝ᵥ v = 0 := by rw [dotProduct_comm, F.hvx]
  have hb := perturbation ha
  rw [tr_frame (hb.normal x) F, Scalar.smul_apply, mixedDet_frame hb hb F]
  simp only [mat_sub, sub_apply, mat_round, project_eq hu, project_eq hv, sub_dotProduct,
    F.hu, F.hv, F.huv]
  linarith only [h x u v F]

theorem area_trace_norm (ha : Covariant A) (h : UnitArea A) :
    ‖Sky.tr (A - round)‖ ≤ 9 * ‖A - round‖ ^ 2 := by
  rw [area_trace ha h, norm_smul]
  refine (mul_le_mul_of_nonneg_left (mixedDet_norm _ _) (norm_nonneg _)).trans_eq ?_
  norm_num [Real.norm_eq_abs]
  ring

variable {g : ℝ → M} {t : ℝ}

lemma mat_deriv (hd : HasDerivAt g B t) (x : Sph) (u : V3) :
    HasDerivAt (fun s => mat (g s) x u) (mat B x u) t := by
  let L := (ContinuousLinearMap.apply ℝ V3 u).comp (matL x)
  exact L.hasFDerivAt.comp_hasDerivAt t hd

lemma component_deriv (hd : HasDerivAt g B t) (x : Sph) (u v : V3) :
    HasDerivAt (fun s => mat (g s) x u ⬝ᵥ v) (mat B x u ⬝ᵥ v) t := by
  simp_rw [dotProduct_comm _ v]
  exact (dotLV v).hasFDerivAt.comp_hasDerivAt t (mat_deriv hd x u)

lemma covariant_deriv (hd : HasDerivAt g B t) (h : ∀ᶠ r in 𝓝 t, Covariant (g r)) :
    Covariant B := by
  constructor
  · intro x
    exact (mat_deriv hd x (pt x)).unique ((hasDerivAt_const t (0 : V3)).congr_of_eventuallyEq
      (h.mono fun _ hr => hr.normal x))
  intro x u v
  exact (component_deriv hd x u v).unique ((component_deriv hd x v u).congr_of_eventuallyEq
    (h.mono fun _ hr => hr.symm x u v))

lemma area_deriv_frame (hd : HasDerivAt g B t) (h : ∀ᶠ r in 𝓝 t, UnitArea (g r))
    (F : Frame u v (pt x)) :
    (mat (g t) x u ⬝ᵥ u) * (mat B x v ⬝ᵥ v) + (mat (g t) x v ⬝ᵥ v) * (mat B x u ⬝ᵥ u) -
      2 * (mat (g t) x u ⬝ᵥ v) * (mat B x u ⬝ᵥ v) = 0 := by
  have hd' := ((component_deriv hd x u u).mul (component_deriv hd x v v)).sub
    ((component_deriv hd x u v).pow 2)
  have he := hd'.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    (h.mono fun _ hr => hr x u v F))
  norm_num at he
  linarith only [he]

theorem area_deriv (hd : HasDerivAt g B t)
    (hc : ∀ᶠ r in 𝓝 t, Covariant (g r)) (h : ∀ᶠ r in 𝓝 t, UnitArea (g r)) :
    mixedDet (g t) B = 0 ∧ Sky.tr B = -mixedDet (g t - round) B := by
  have hb := covariant_deriv hd hc
  have ha := hc.self_of_nhds
  constructor
  · ext x
    obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
    rw [mixedDet_frame ha hb F, Scalar.zero_apply]
    exact area_deriv_frame hd h F
  ext x
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  have hu : pt x ⬝ᵥ u = 0 := by rw [dotProduct_comm, F.hux]
  have hv : pt x ⬝ᵥ v = 0 := by rw [dotProduct_comm, F.hvx]
  change Sky.tr B x = -(mixedDet (g t - round) B x)
  rw [tr_frame (hb.normal x) F, mixedDet_frame (perturbation ha) hb F]
  simp only [mat_sub, sub_apply, mat_round, project_eq hu, project_eq hv, sub_dotProduct,
    F.hu, F.hv, F.huv]
  linarith only [area_deriv_frame hd h F]

theorem area_deriv_norm (hd : HasDerivAt g B t)
    (hc : ∀ᶠ r in 𝓝 t, Covariant (g r)) (h : ∀ᶠ r in 𝓝 t, UnitArea (g r)) :
    ‖Sky.tr B‖ ≤ 18 * (‖g t - round‖ * ‖B‖) := by
  rw [(area_deriv hd hc h).2, norm_neg]
  exact mixedDet_norm _ _

end NullPenrose.Uniformization.Bondi
