module

public import NullPenrose.Characteristic.QuasilinearLimitMesh

/-!
# Discrete Taylor control with both signs of displacement

An integer walk, including the backwards case, compares arbitrary
translates against the forward difference at the starting grid point.
The quadratic estimate is uniform across periodic identifications.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Limit

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : MatrixField F} {f : Point × F × V → F} {v : Point → V} {a b δ : ℝ}

omit [NormedSpace ℝ F] in
theorem march (r : ℤ → F) {A B : ℝ} (hB : 0 ≤ B) (hz : r 0 = 0)
    (hd : ∀ k, ‖r (k+1) - r k‖ ≤ A + B * |(k:ℝ)|) (m : ℤ) :
    ‖r m‖ ≤ A * |(m:ℝ)| + B * (m:ℝ)^2 := by
  induction m using Int.induction_on with
  | zero => simp [hz]
  | succ k ih =>
    have h := hd k
    have hn := norm_add_le (r ((k:ℤ)+1)-r k) (r k)
    rw [sub_add_cancel] at hn
    push_cast at h ih ⊢
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at h ih
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hB (Nat.cast_nonneg (α := ℝ) k)]
  | pred k ih =>
    have h := hd (-(k:ℤ)-1)
    rw [sub_add_cancel,norm_sub_rev] at h
    have hn := norm_add_le (r (-(k:ℤ)-1)-r (-(k:ℤ))) (r (-(k:ℤ)))
    rw [sub_add_cancel] at hn
    push_cast at h ih ⊢
    rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)] at ih
    rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg (α := ℝ) k)] : -(k:ℝ)-1 ≤ 0)] at h ⊢
    nlinarith [mul_nonneg hB (Nat.cast_nonneg (α := ℝ) k)]

variable {N : ℕ} [NeZero N] {u : Grid N → F} {K : ℝ} {j : Axis}

theorem step (i : Grid N) (k : ℤ) (u : Grid N → F) (j : Axis) :
    u (i + (k+1) • Pi.single j 1) - u (i + k • Pi.single j 1) =
      (N:ℝ)⁻¹ • diff j u (i + k • Pi.single j 1) := by
  rw [diff,inv_smul_smul₀ (positive N).ne',add_smul,one_smul,add_assoc]

theorem one_bound (hi : ∀ i, ‖diff j u i‖ ≤ K) (i : Grid N) (m : ℤ) :
    ‖u (i + m • Pi.single j 1) - u i‖ ≤ |(m:ℝ)/(N:ℝ)| * K := by
  let r := fun k : ℤ => u (i + k • Pi.single j 1) - u i
  have h (k : ℤ) : ‖r (k+1)-r k‖ ≤ (N:ℝ)⁻¹*K + 0 * |(k:ℝ)| := by
    dsimp only [r]
    rw [sub_sub_sub_cancel_right,step,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr (positive N)),zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (hi _) (by positivity)
  have he := march r (by simp) (by simp [r]) h m
  rw [abs_div,abs_of_pos (positive N)]
  exact he.trans (le_of_eq (by ring))

theorem two_bound (hk : 0 < K) (hi : ∀ i, ‖diff j (diff j u) i‖ ≤ K)
    (i : Grid N) (m : ℤ) :
    ‖u (i + m • Pi.single j 1) - u i - ((m:ℝ)/(N:ℝ)) • diff j u i‖ ≤
      ((m:ℝ)/(N:ℝ))^2 * K := by
  let r := fun k : ℤ => u (i + k • Pi.single j 1) - u i - ((k:ℝ)/(N:ℝ)) • diff j u i
  have h (k : ℤ) : ‖r (k+1)-r k‖ ≤ 0 + ((N:ℝ)⁻¹^2*K) * |(k:ℝ)| := by
    have he : r (k+1)-r k = (N:ℝ)⁻¹ • (diff j u (i + k • Pi.single j 1) - diff j u i) := by
      dsimp only [r]
      rw [smul_sub,← step,Int.cast_add,Int.cast_one,div_eq_mul_inv,div_eq_mul_inv]
      module
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (positive N))]
    refine (mul_le_mul_of_nonneg_left (one_bound hi i k) (by positivity : (0:ℝ) ≤ (N:ℝ)⁻¹)).trans ?_
    rw [abs_div,abs_of_pos (positive N)]
    exact le_of_eq (by ring)
  exact (march r (by positivity) (by simp [r]) h m).trans (le_of_eq (by ring))

end Limit

end NullPenrose.Characteristic.Quasilinear
