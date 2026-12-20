module

public import NullPenrose.Characteristic.QuasilinearComposition

/-!
# Uniform sampling of a smooth forcing term
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {N k : ℕ} [NeZero N] {a b ε t : ℝ} {v : Point → F}

def data (N : ℕ) [NeZero N] (v : Point → F) (t : ℝ) (i : Grid N) :=
  v (t,gridPoint i)

def Small (k : ℕ) (v : Point → F) (a b ε : ℝ) : Prop :=
  ∀ l ≤ k, ∀ p : Point, p.1 ∈ Icc a b → ‖iteratedFDeriv ℝ l v p‖ ≤ ε

def difference (N : ℕ) (j : Axis) (v : Point → F) :=
  (N:ℝ) • ((fun p => v (p + (N:ℝ)⁻¹ • step j)) - v)

theorem smooth_difference (h : ContDiff ℝ ∞ v) (N : ℕ) (j : Axis) :
    ContDiff ℝ ∞ (difference N j v) :=
  contDiff_const.smul ((h.comp (contDiff_id.add contDiff_const)).sub h)

theorem periodic_difference (h : ∀ p z, v (translate p z) = v p) (N : ℕ) (j : Axis)
    (p : Point) (z : Axis → ℤ) :
    difference N j v (translate p z) = difference N j v p := by
  rw [difference,Pi.smul_apply,Pi.sub_apply,h,translate_eq,add_right_comm,
    ← translate_eq,h]
  rfl

theorem diff_data (h : ∀ p z, v (translate p z) = v p) (t : ℝ) (j : Axis) :
    diff j (data N v t) = data N (difference N j v) t := by
  funext i
  obtain ⟨z,hz⟩ := gridPoint_shift t i j
  simp only [diff,data,hz,h,difference,Pi.smul_apply,Pi.sub_apply]

theorem Small.difference (h : Small (k+1) v a b ε) (hv : ContDiff ℝ ∞ v) (j : Axis) :
    Small k (Quasilinear.difference N j v) a b ε := by
  intro l hl p hp
  have hf : ContDiff ℝ l v := hv.of_le (by simp)
  have hg : ContDiff ℝ l (fun x => v (x+(N:ℝ)⁻¹ • step j)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have hsub : ContDiff ℝ l ((fun x => v (x+(N:ℝ)⁻¹ • step j))-v) := hg.sub hf
  rw [Quasilinear.difference,iteratedFDeriv_const_smul_apply (a := (N:ℝ)) hsub.contDiffAt,
    iteratedFDeriv_sub_apply hg.contDiffAt hf.contDiffAt,iteratedFDeriv_comp_add_right,
    norm_smul,Real.norm_of_nonneg (mesh_pos N).le]
  let S := Icc a b ×ˢ (univ : Set Space)
  have hc : Convex ℝ S := (convex_Icc _ _).prod convex_univ
  have hd : ∀ x ∈ S, ‖fderiv ℝ (iteratedFDeriv ℝ l v) x‖ ≤ ε := by
    intro x hx
    rw [norm_fderiv_iteratedFDeriv]
    exact h _ (Nat.succ_le_succ hl) x hx.1
  have hy : p+(N:ℝ)⁻¹ • step j ∈ S := by simp [S,step,hp]
  have he := hc.norm_image_sub_le_of_norm_fderiv_le (fun x _ =>
    hv.differentiable_iteratedFDeriv (m := l) (by exact_mod_cast ENat.natCast_lt_top l) x) hd (show p ∈ S from ⟨hp,trivial⟩) hy
  refine (mul_le_mul_of_nonneg_left he (mesh_pos N).le).trans_eq ?_
  rw [add_sub_cancel_left,norm_smul,norm_step,mul_one,Real.norm_of_nonneg (by positivity),
    mul_left_comm, mul_inv_cancel₀ (mesh_pos N).ne', mul_one]

theorem Small.sample (h : Small k v a b ε) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ p z, v (translate p z) = v p) (ht : t ∈ Icc a b) :
    SupBound k (data N v t) ε := by
  intro w hw i
  induction w using List.reverseRecOn generalizing v k with
  | nil =>
    simpa only [norm_iteratedFDeriv_zero,jet_nil,data] using
      h 0 (Nat.zero_le _) (t,gridPoint i) ht
  | append_singleton w j ih =>
    rw [jet_snoc,diff_data hp]
    have hw' : w.length+1 ≤ k := by simpa using hw
    have hh : Small (w.length+1) v a b ε := fun l hl => h l (hl.trans hw')
    exact ih (hh.difference hv j) (smooth_difference hv N j) (periodic_difference hp N j) le_rfl

theorem sampled_bound [FiniteDimensional ℝ F] (hv : ContDiff ℝ ∞ v)
    (hp : ∀ p z, v (translate p z) = v p) (a b : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, SupBound k (data N v t) B := by
  have hh : PeriodicField (fun p : Point × F => v p.1) :=
    ⟨hv.comp contDiff_fst,fun p z _ => hp p z⟩
  obtain ⟨B,hB,hb⟩ := hh.sample_sup a b 0 k
  exact ⟨B,hB,fun N _ t ht => hb N t ht _ (supBound_const k (norm_zero (E := F)).le)⟩

end NullPenrose.Characteristic.Quasilinear
