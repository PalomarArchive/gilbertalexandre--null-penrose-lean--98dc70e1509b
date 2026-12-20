module

public import NullPenrose.Uniformization.SkyFirstJets

/-!
# The Banach space of Hölder symmetric tensors on the sphere

Tangential tensors are represented by symmetric ambient matrices killing
the radial direction. Their trace, trace-free parts and the round metric
are constructed in this space. The tests by all projected ambient basis
vectors determine the intrinsic bilinear form.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky

noncomputable section

variable {α : Exponent} [S : FunctionScale α]

open Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK

abbrev Form := V3 →ₗ[ℝ] V3 →ₗ[ℝ] ℝ

/-- The pairing `(u,v) ↦ Xu · Yv`. -/
def pair (X Y : End3) : Form where
  toFun u := ((dotLV (X u)).comp Y).toLinearMap
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change X (u + v) ⬝ᵥ Y w = X u ⬝ᵥ Y w + X v ⬝ᵥ Y w
    rw [map_add, add_dotProduct]
  map_smul' c u := by
    apply LinearMap.ext
    intro w
    change X (c • u) ⬝ᵥ Y w = c • (X u ⬝ᵥ Y w)
    rw [map_smul, smul_dotProduct]

lemma pair_apply (X Y : End3) (u v : V3) : pair X Y u v = X u ⬝ᵥ Y v := rfl

lemma form_ext {P Q : Form} (h : ∀ i j, P (basis i) (basis j) = Q (basis i) (basis j)) :
    P = Q := by
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  rw [← basis_decomp u, ← basis_decomp v]
  simp [map_sum, LinearMap.sum_apply, h]

/-- Symmetric covariant tensors of order two on the sphere. -/
structure Covariant (A : M) : Prop where
  normal : ∀ x, mat A x (pt x) = 0
  symm : ∀ x u v, mat A x u ⬝ᵥ v = mat A x v ⬝ᵥ u

def H : Submodule ℝ M where
  carrier := {A | Covariant A}
  zero_mem' := ⟨by simp [mat_zero], by simp [mat_zero]⟩
  add_mem' := by
    intro A B hA hB
    change Covariant A at hA
    change Covariant B at hB
    refine ⟨fun x => by simp [mat_add, hA.normal, hB.normal], fun x u v => ?_⟩
    simp only [mat_add, add_apply, add_dotProduct, hA.symm x u v, hB.symm x u v]
  smul_mem' := by
    intro c A hA
    change Covariant A at hA
    refine ⟨fun x => by simp [mat_smul, hA.normal], fun x u v => ?_⟩
    simp only [mat_smul, smul_apply, smul_dotProduct, hA.symm x u v]

lemma mat_eval_cont (x : Sph) (u : V3) : Continuous (fun A => mat A x u) :=
  (matL x).continuous.clm_apply continuous_const

lemma mat_pair_cont (x : Sph) (u v : V3) : Continuous (fun A => mat A x u ⬝ᵥ v) := by
  simp_rw [dotProduct_comm _ v]
  exact (dotLV v).continuous.comp (mat_eval_cont x u)

theorem H_closed : IsClosed (H : Set M) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f A hf ha
  have h (n : ℕ) : Covariant (f n) := hf n
  refine (show Covariant A from ⟨fun x => ?_, fun x u v => ?_⟩)
  · exact vanishes_at_limit ha (mat_eval_cont x (pt x)) (fun n => (h n).normal x)
  · exact sub_eq_zero.mp (vanishes_at_limit ha
      ((mat_pair_cont x u v).sub (mat_pair_cont x v u)) (fun n => sub_eq_zero.mpr ((h n).symm x u v)))

instance : CompleteSpace H := H_closed.completeSpace_coe

lemma Covariant.project {A : M} (h : Covariant A) (x : Sph) (u v : V3) :
    mat A x (CK.project (pt x) u) ⬝ᵥ CK.project (pt x) v = mat A x u ⬝ᵥ v := by
  have he : mat A x u ⬝ᵥ pt x = 0 := by rw [h.symm, h.normal, zero_dotProduct]
  rw [project_apply, map_sub, map_smul, h.normal, smul_zero, sub_zero, project_apply,
    dotProduct_sub, dotProduct_smul, he, smul_zero, sub_zero]

lemma Covariant.ext {A B : M} (ha : Covariant A) (hb : Covariant B)
    (h : ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
      mat A x u ⬝ᵥ v = mat B x u ⬝ᵥ v) : A = B := by
  apply M_ext
  intro x
  ext u i
  have he := h x _ _ (project_tan x u) (project_tan x (basis i))
  rw [ha.project, hb.project] at he
  rw [single_dot i (mat A x u), single_dot i (mat B x u)]
  exact he

/-- The trace of a matrix of sky coefficients. -/
def tr (A : M) : Scalar := ∑ i, A (i,i)

lemma tr_apply (A : M) (x : Sph) :
    tr A x = ∑ i, mat A x (basis i) i := by
  simp [tr, mat_basis, Fin.sum_univ_three]

lemma tr_frame {A : M} {x : Sph} (hn : mat A x (pt x) = 0) {u v : V3}
    (F : Frame u v (pt x)) : tr A x = mat A x u ⬝ᵥ u + mat A x v ⬝ᵥ v := by
  rw [tr_apply]
  change ∑ i, mat A x (Pi.single i 1) i = _
  rw [F.trace_eq, hn, zero_dotProduct, add_zero]

lemma field_div (a : W) (x : Sph) :
    divA (extension a.val.1) (pt x) = tr a.val.2 x := by
  have ha : IsJet a.val := a.property
  rw [divA, ha.fderiv_pt, ha.normal, zero_dotProduct, sub_zero, tr_apply]
  rfl

/-- The intrinsic round metric as a matrix of Hölder functions. -/
lemma project_holder : IsTensor (fun x => project (pt x)) := by
  intro i j
  have h : Regular (fun x => pt x ⬝ᵥ basis j) := by
    simp_rw [dotProduct_comm _ (basis j)]
    exact holder_pt (dotLV _)
  exact holder_sub (holder_const (basis j i)) (holder_mul h (holder_coord i))

def round : M := entries _ project_holder

@[simp] lemma mat_round (x : Sph) : mat round x = project (pt x) :=
  mat_entries _ project_holder x

lemma round_covariant : Covariant round := by
  refine ⟨fun x => ?_, fun x u v => ?_⟩
  · rw [mat_round, project_self]
  · rw [mat_round, project_symm]

/-- One half of the trace-free part, the datum for `CK.normalized_inverse`. -/
def datum (A : M) (x : Sph) : End3 :=
  (1/2:ℝ) • (mat A x - (tr A x / 2) • project (pt x))

lemma datum_tensor (A : M) : IsTensor (datum A) := by
  intro i j
  have h : Regular (fun x => tr A x / 2) := by
    simp_rw [div_eq_mul_inv]
    exact holder_mul (tr A).regular (holder_const _)
  exact holder_mul (holder_const _) (holder_sub (mat_holder A i j)
    (holder_mul h (project_holder i j)))

lemma datum_tf {A : M} (ha : Covariant A) (x : Sph) : TF (pt x) (datum A x) := by
  refine ⟨by simp [datum, ha.normal, project_self], fun u v => ?_, fun u v F => ?_⟩
  · simp only [datum, smul_apply, sub_apply, smul_dotProduct, sub_dotProduct, ha.symm x u v,
      project_symm (pt x) u v]
  · have hu : pt x ⬝ᵥ u = 0 := by rw [dotProduct_comm, F.hux]
    have hv : pt x ⬝ᵥ v = 0 := by rw [dotProduct_comm, F.hvx]
    simp only [datum, smul_apply, sub_apply, smul_dotProduct, sub_dotProduct, project_eq hu,
      project_eq hv, F.hu, F.hv, smul_eq_mul, tr_frame (ha.normal x) F]
    ring

lemma datum_apply (A : M) {x : Sph} {u : V3} (hu : pt x ⬝ᵥ u = 0) (v : V3) :
    2 * (datum A x u ⬝ᵥ v) = mat A x u ⬝ᵥ v - tr A x / 2 * (u ⬝ᵥ v) := by
  simp only [datum, smul_apply, sub_apply, smul_dotProduct, sub_dotProduct,
    project_eq hu, smul_eq_mul]
  ring

end

end NullPenrose.Uniformization.Sky
