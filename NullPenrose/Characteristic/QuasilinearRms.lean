module

public import NullPenrose.Characteristic.QuasilinearGrid
public import Mathlib.Tactic

/-!
# Normalized square means on a periodic grid
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

variable {F G H : Type*} [NormedAddCommGroup F]
  [NormedAddCommGroup G]
  [NormedAddCommGroup H]
variable {N : ℕ} [NeZero N]

theorem grid_card_pos (N : ℕ) [NeZero N] : 0 < (Fintype.card (Grid N) : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem rms_nonneg (u : Grid N → F) : 0 ≤ rms u := sqrt_nonneg _

theorem rms_sq (u : Grid N → F) : rms u ^ 2 =
    (∑ i, ‖u i‖^2) / Fintype.card (Grid N) :=
  sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (grid_card_pos N).le)

theorem sum_sq_eq (u : Grid N → F) :
    (∑ i, ‖u i‖^2) = Fintype.card (Grid N) * rms u ^ 2 := by
  rw [rms_sq, mul_div_cancel₀ _ (grid_card_pos N).ne']

theorem sum_pair_le (u : Grid N → F) (v : Grid N → G) :
    (∑ i, ‖u i‖ * ‖v i‖) ≤ Fintype.card (Grid N) * rms u * rms v := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)).trans_eq ?_
  rw [sum_sq_eq,sum_sq_eq, sqrt_mul (grid_card_pos N).le, sqrt_mul (grid_card_pos N).le,
    sqrt_sq (rms_nonneg _),sqrt_sq (rms_nonneg _)]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (grid_card_pos N).le, mul_assoc]

theorem rms_le_of_forall {u : Grid N → F} {B : ℝ} (h : ∀ i, ‖u i‖ ≤ B) :
    rms u ≤ B := by
  have hB := (norm_nonneg _).trans (h 0)
  refine sqrt_le_iff.mpr ⟨hB, (div_le_iff₀' (grid_card_pos N)).mpr ?_⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (sq_le_sq₀ (norm_nonneg _) hB).mpr (h i)

@[simp] theorem rms_zero : rms (0 : Grid N → F) = 0 := by simp [rms]

theorem rms_shift (u : Grid N → F) (z : Grid N) : rms (fun i => u (i+z)) = rms u := by
  have he := Fintype.sum_equiv (Equiv.addRight z)
    (fun i => ‖u (i+z)‖^2) (fun i => ‖u i‖^2) (fun _ => rfl)
  unfold rms
  rw [he]

theorem rms_bound_mul {u : Grid N → F} {v : Grid N → G} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖u i‖ ≤ C * ‖v i‖) :
    rms u ≤ C * rms v := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  simp only [mul_pow, ← Finset.mul_sum, sum_sq_eq] at hs
  apply (sq_le_sq₀ (rms_nonneg u) (mul_nonneg hC (rms_nonneg v))).mp
  rw [mul_pow]
  apply (mul_le_mul_iff_right₀ (grid_card_pos N)).mp
  rw [mul_left_comm (Fintype.card (Grid N):ℝ) (C^2)]
  exact hs

theorem rms_bound_add {u : Grid N → F} {v : Grid N → G} {w : Grid N → H}
    (h : ∀ i, ‖u i‖ ≤ ‖v i‖ + ‖w i‖) : rms u ≤ rms v + rms w := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  simp only [add_sq, Finset.sum_add_distrib, sum_sq_eq, mul_assoc (2:ℝ), ← Finset.mul_sum] at hs
  apply (sq_le_sq₀ (rms_nonneg _) (add_nonneg (rms_nonneg _) (rms_nonneg _))).mp
  apply (mul_le_mul_iff_right₀ (grid_card_pos N)).mp
  linarith [sum_pair_le v w]

theorem rms_add_le (u v : Grid N → F) : rms (u+v) ≤ rms u + rms v :=
  rms_bound_add fun _ => norm_add_le _ _

theorem rms_sub_le (u v : Grid N → F) : rms (u-v) ≤ rms u + rms v :=
  rms_bound_add fun _ => norm_sub_le _ _

theorem rms_prod_le (u : Grid N → F) (v : Grid N → G) :
    rms (fun i => (u i,v i)) ≤ rms u + rms v := by
  apply rms_bound_add
  intro i
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem rms_sum_le {ι : Type*} (s : Finset ι) (f : ι → Grid N → F) :
    rms (∑ j ∈ s, f j) ≤ ∑ j ∈ s, rms (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (rms_add_le _ _).trans (add_le_add le_rfl ih)

end NullPenrose.Characteristic.Quasilinear
