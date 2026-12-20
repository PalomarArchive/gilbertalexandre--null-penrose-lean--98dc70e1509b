module

public import Mathlib

/-!
# A rational midpoint rule with quantitative error

For a polynomial moment of degree `d`, the error in the unnormalized sum of
`n` midpoints is at most `3^d/n`. The estimates use the even and odd parts of
the power across each interval, so no quadrature theorem is required.
-/

@[expose] public section

set_option autoImplicit false

open Finset

noncomputable section

namespace NullPenrose.Characteristic.Latitude

/-- Even and odd parts of a power across one midpoint, with the odd part
scaled as a divided difference. -/
def evenPart (x h : ℚ) (d : ℕ) := ((x + h) ^ d + (x - h) ^ d) / 2

def divided (x h : ℚ) (d : ℕ) := ((x + h) ^ d - (x - h) ^ d) / (2 * h)

lemma even_succ (x h : ℚ) (d : ℕ) :
    evenPart x h (d + 1) = x * evenPart x h d + h ^ 2 * divided x h d := by
  unfold evenPart divided
  rw [pow_succ, pow_succ]
  by_cases hh : h = 0
  · simp [hh]; ring
  field_simp
  ring

lemma divided_succ (x : ℚ) {h : ℚ} (hh : 0 < h) (d : ℕ) :
    divided x h (d + 1) = x * divided x h d + evenPart x h d := by
  unfold evenPart divided
  rw [pow_succ, pow_succ]
  field_simp
  ring

private lemma mul_bound {x y C : ℚ} (hx : |x| ≤ 1) (hy : |y| ≤ C) :
    |x * y| ≤ C := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

lemma midpoint_estimate {x h : ℚ} (hx : |x| ≤ 1) (hh : 0 < h) (hu : h ≤ 1) (d : ℕ) :
    |evenPart x h d| ≤ 3 ^ d ∧ |divided x h d| ≤ 3 ^ d ∧
    |evenPart x h d - x ^ d| ≤ 3 ^ d * h ^ 2 ∧
    |divided x h (d + 1) - (d + 1 : ℚ) * x ^ d| ≤ 3 ^ d * h ^ 2 := by
  induction d with
  | zero =>
    rw [divided_succ x hh 0]
    norm_num [evenPart, divided]
    positivity
  | succ d ih =>
    obtain ⟨hA, hJ, hAE, hJE⟩ := ih
    have hh2 : |h ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg h)]
      exact pow_le_one₀ hh.le hu
    have ha : |evenPart x h (d + 1) - x ^ (d + 1)| ≤ 2 * (3 ^ d * h ^ 2) := by
      rw [even_succ x h, pow_succ x, show x * evenPart x h d + h ^ 2 * divided x h d -
        x ^ d * x = x * (evenPart x h d - x ^ d) + h ^ 2 * divided x h d by ring]
      refine (abs_add_le _ _).trans ?_
      rw [two_mul, abs_mul (h ^ 2), abs_of_nonneg (sq_nonneg h), mul_comm (h ^ 2)]
      exact add_le_add (mul_bound hx hAE) (mul_le_mul_of_nonneg_right hJ (sq_nonneg _))
    refine ⟨?_, ?_, ha.trans ?_, ?_⟩
    · rw [even_succ x h, pow_succ (3 : ℚ) d]
      refine (abs_add_le _ _).trans ((add_le_add (mul_bound hx hA) (mul_bound hh2 hJ)).trans ?_)
      linarith [show (0 : ℚ) ≤ 3 ^ d by positivity]
    · rw [divided_succ x hh, pow_succ (3 : ℚ) d]
      refine (abs_add_le _ _).trans ((add_le_add (mul_bound hx hJ) hA).trans ?_)
      linarith [show (0 : ℚ) ≤ 3 ^ d by positivity]
    · rw [pow_succ (3 : ℚ) d]
      linarith [show (0 : ℚ) ≤ 3 ^ d * h ^ 2 by positivity]
    · rw [divided_succ x hh (d+1), Nat.cast_succ,
        show x * divided x h (d+1) + evenPart x h (d+1) - (d + 1 + 1 : ℚ) * x ^ (d+1) =
          x * (divided x h (d+1) - (d + 1 : ℚ) * x ^ d) +
            (evenPart x h (d+1) - x ^ (d+1)) by ring]
      refine (abs_add_le _ _).trans ((add_le_add (mul_bound hx hJE) ha).trans ?_)
      ring_nf
      exact le_rfl

/-- Midpoint number `i` of the equal subdivision into `n` intervals. -/
def node (n i : ℕ) : ℚ := (2 * (i : ℚ) + 1) / n - 1

def edge (n i : ℕ) : ℚ := 2 * (i : ℚ) / n - 1

/-- Exact average of the monomial on the latitude interval. -/
def moment (d : ℕ) : ℚ := (1 - (-1 : ℚ) ^ (d + 1)) / (2 * (d + 1 : ℚ))

def residual (n d : ℕ) : ℚ := n * moment d - ∑ i ∈ range n, node n i ^ d

lemma node_interior {n i : ℕ} (hi : i < n) : node n i ∈ Set.Ioo (-1 : ℚ) 1 := by
  have hn : (0 : ℚ) < n := by exact_mod_cast Nat.zero_lt_of_lt hi
  have h : (i : ℚ) + 1 ≤ n := by exact_mod_cast hi
  rw [node, Set.mem_Ioo]
  constructor
  · linarith [show 0 < (2 * (i : ℚ) + 1) / n by positivity]
  · have ht : (2 * (i : ℚ) + 1) / n < 2 := by rw [div_lt_iff₀ hn]; linarith
    linarith

lemma node_injective {n : ℕ} (hn : 0 < n) : Function.Injective (node n) := by
  intro i j he
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [node, node, sub_left_inj, div_left_inj₀ hn'.ne'] at he
  exact_mod_cast (by linarith : (i : ℚ) = j)

lemma node_add (n i : ℕ) : node n i + (n : ℚ)⁻¹ = edge n (i + 1) := by
  rw [node, edge, Nat.cast_succ]
  simp only [div_eq_mul_inv]
  ring

lemma node_sub (n i : ℕ) : node n i - (n : ℚ)⁻¹ = edge n i := by
  rw [node, edge]
  simp only [div_eq_mul_inv]
  ring

lemma sum_divided {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (∑ i ∈ range n, divided (node n i) (n : ℚ)⁻¹ (d+1)) =
      (d + 1 : ℚ) * (n * moment d) := by
  simp only [divided, node_add, node_sub]
  rw [← Finset.sum_div, Finset.sum_range_sub (fun i => edge n i ^ (d+1))]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have h₁ : edge n n = 1 := by rw [edge]; field_simp; ring
  have h₀ : edge n 0 = -1 := by simp [edge]
  rw [h₁, h₀, one_pow, moment]
  field_simp

/-- The unnormalized discrepancy decays inversely with the number of points. -/
theorem residual_bound {n : ℕ} (hn : 0 < n) (d : ℕ) :
    |residual n d| * n ≤ 3 ^ d := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hu : (n : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn)
  have hE : (d + 1 : ℚ) * residual n d =
      ∑ i ∈ range n, (divided (node n i) (n : ℚ)⁻¹ (d+1) -
        (d + 1 : ℚ) * node n i ^ d) := by
    rw [residual, mul_sub, Finset.sum_sub_distrib, sum_divided hn, Finset.mul_sum]
  calc
    |residual n d| * n ≤ |(d + 1 : ℚ) * residual n d| * n := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < d + 1)]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (abs_nonneg _) (by simp)) hn'.le
    _ ≤ (∑ _i ∈ range n, 3 ^ d * ((n : ℚ)⁻¹) ^ 2) * n := by
      rw [hE]
      refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun i hi => ?_)) hn'.le
      have hx := node_interior (mem_range.mp hi)
      exact (midpoint_estimate (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) (inv_pos.mpr hn') hu d).2.2.2
    _ = 3 ^ d := by
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp

end NullPenrose.Characteristic.Latitude
