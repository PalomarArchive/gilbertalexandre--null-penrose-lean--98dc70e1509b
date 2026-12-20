module

public import NullPenrose.Characteristic.QuasilinearRms

/-!
# Finite difference identities and commutators
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {N : ℕ}

def shift (z : Grid N) (u : Grid N → F) (i : Grid N) := u (i+z)

def act (A : Grid N → F →L[ℝ] G) (u : Grid N → F) := fun i => A i (u i)

@[simp] theorem jet_nil (u : Grid N → F) : jet [] u = u := rfl

@[simp] theorem jet_cons (j : Axis) (w : List Axis) (u : Grid N → F) :
    jet (j :: w) u = diff j (jet w u) := rfl

theorem jet_append (w v : List Axis) (u : Grid N → F) :
    jet (w ++ v) u = jet w (jet v u) := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [List.cons_append,jet_cons,ih]

theorem jet_snoc (w : List Axis) (j : Axis) (u : Grid N → F) :
    jet (w ++ [j]) u = jet w (diff j u) := jet_append w [j] u

theorem diff_shift (j : Axis) (z : Grid N) (u : Grid N → F) :
    diff j (shift z u) = shift z (diff j u) := by
  ext i
  simp only [shift,diff,add_right_comm i (Pi.single j 1)]

theorem jet_shift (w : List Axis) (z : Grid N) (u : Grid N → F) :
    jet w (shift z u) = shift z (jet w u) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [jet_cons,ih,diff_shift,jet_cons]

theorem diff_comm (j k : Axis) (u : Grid N → F) :
    diff j (diff k u) = diff k (diff j u) := by
  funext i
  simp only [diff,add_right_comm i (Pi.single j 1),smul_sub]
  abel

theorem jet_diff (w : List Axis) (j : Axis) (u : Grid N → F) :
    jet w (diff j u) = diff j (jet w u) := by
  induction w with
  | nil => rfl
  | cons k w ih => rw [jet_cons,ih,diff_comm,jet_cons]

theorem diff_add (j : Axis) (u v : Grid N → F) :
    diff j (u+v) = diff j u + diff j v := by
  funext i
  simp only [diff, Pi.add_apply, smul_sub, smul_add]
  abel

theorem jet_add (w : List Axis) (u v : Grid N → F) :
    jet w (u+v) = jet w u + jet w v := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [jet_cons,ih,diff_add,jet_cons,jet_cons]

@[simp] theorem jet_zero (w : List Axis) : jet w (0 : Grid N → F) = 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [jet_cons,ih]
    funext i
    simp [diff]

theorem jet_sum {ι : Type*} (w : List Axis) (s : Finset ι) (u : ι → Grid N → F) :
    jet w (∑ i ∈ s, u i) = ∑ i ∈ s, jet w (u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,jet_add,ih]

theorem jet_smul (w : List Axis) (c : ℝ) (u : Grid N → F) :
    jet w (c • u) = c • jet w u := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [jet_cons,ih,jet_cons]
    funext i
    simp only [Pi.smul_apply,diff,← smul_sub, smul_comm (N:ℝ) c]

theorem jet_prod (w : List Axis) (u : Grid N → F) (v : Grid N → G) :
    jet w (fun i => (u i,v i)) = fun i => (jet w u i,jet w v i) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [jet_cons,ih]
    rfl

theorem central_eq (j : Axis) (u : Grid N → F) :
    central j u = (2:ℝ)⁻¹ • (diff j u + shift (-Pi.single j 1) (diff j u)) := by
  funext i
  simp [central,shift,sub_eq_add_neg]

theorem jet_central (w : List Axis) (j : Axis) (u : Grid N → F) :
    jet w (central j u) = central j (jet w u) := by
  rw [central_eq,jet_smul,jet_add,jet_shift,jet_diff,central_eq]

theorem diff_act (j : Axis) (A : Grid N → F →L[ℝ] G) (u : Grid N → F) :
    diff j (act A u) =
      act A (diff j u) + act (diff j A) (shift (Pi.single j 1) u) := by
  funext i
  simp only [act,diff,shift,Pi.add_apply,smul_apply,
    sub_apply,map_smul,map_sub,smul_sub]
  abel

variable [NeZero N]

theorem rms_central_le (j : Axis) (u : Grid N → F) :
    rms (central j u) ≤ rms (diff j u) := by
  rw [central_eq]
  refine (rms_bound_mul (show 0 ≤ (2:ℝ)⁻¹ by norm_num)
    (v := diff j u + shift (-Pi.single j 1) (diff j u)) ?_).trans ?_
  · intro i
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (rms_add_le _ _) (by norm_num)).trans_eq ?_
  rw [show rms (shift (-Pi.single j 1) (diff j u)) = _ from rms_shift _ _]
  ring

theorem rms_act_left (A : Grid N → F →L[ℝ] G) (u : Grid N → F) {C : ℝ}
    (hA : ∀ i, ‖A i‖ ≤ C) : rms (act A u) ≤ C * rms u :=
  rms_bound_mul ((norm_nonneg _).trans (hA 0)) fun i =>
    ((A i).le_opNorm (u i)).trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))

theorem rms_act_right (A : Grid N → F →L[ℝ] G) (u : Grid N → F) {C : ℝ}
    (hu : ∀ i, ‖u i‖ ≤ C) : rms (act A u) ≤ C * rms A :=
  rms_bound_mul ((norm_nonneg _).trans (hu 0)) fun i =>
    ((A i).le_opNorm (u i)).trans (by rw [mul_comm C]; gcongr; exact hu i)

omit [NormedSpace ℝ F] in
@[simp] theorem rms_shift_eq (u : Grid N → F) (z : Grid N) : rms (shift z u) = rms u :=
  rms_shift u z

omit [NeZero N] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem shift_shift (u : Grid N → F) (z y : Grid N) :
    shift z (shift y u) = shift (z+y) u := by
  funext i
  simp [shift,add_assoc]

omit [NeZero N] [NormedAddCommGroup F] [NormedSpace ℝ F] in
@[simp] theorem shift_zero (u : Grid N → F) : shift 0 u = u := by
  funext i
  simp [shift]

end NullPenrose.Characteristic.Quasilinear
