module

public import NullPenrose.Characteristic.LatitudeMoments

/-!
# Exact positive rational latitude quadrature

An odd refinement contains all original midpoints. Correct the residual moment
vector on those fixed nodes by inverting a rational Vandermonde matrix. The
correction is smaller than one for a sufficiently fine refinement, so every
unnormalized weight stays positive.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Matrix

noncomputable section

namespace NullPenrose.Characteristic.Latitude

variable (N : ℕ)
local notation "I" => Fin (N + 1)

/-- Rows correspond to moments, columns to the fixed rational nodes. -/
def system : Matrix I I ℚ :=
  (Matrix.vandermonde (fun j : I => node (N+1) j)).transpose

lemma det_unit : IsUnit (system N).det := by
  rw [system, Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  exact fun i j h => Fin.ext (node_injective (Nat.succ_pos N) h)

def adjust (n : ℕ) : I → ℚ := (system N)⁻¹ *ᵥ (fun d : I => residual n d)

lemma adjust_moment (n : ℕ) (d : I) :
    (∑ j : I, adjust N n j * node (N+1) j ^ (d : ℕ)) = residual n d := by
  have he : system N *ᵥ adjust N n = fun i : I => residual n i := by
    rw [adjust, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_unit N), Matrix.one_mulVec]
  refine Eq.trans ?_ (congrFun he d)
  rw [Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [system, Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm]

def cost : ℚ := ∑ j : I, ∑ d : I, |(system N)⁻¹ j d| * 3 ^ (d : ℕ)

lemma adjust_bound {n : ℕ} (hn : 0 < n) :
    (∑ j : I, |adjust N n j|) * n ≤ cost N := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [sum_mul, cost]
  refine sum_le_sum fun j _ => ?_
  rw [adjust, Matrix.mulVec, dotProduct]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hn'.le).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (residual_bound hn _) (abs_nonneg _)

lemma adjust_small {n : ℕ} (hn : 0 < n) (hs : cost N < n) :
    ∑ j : I, |adjust N n j| < 1 := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  exact (mul_lt_mul_iff_left₀ hn').mp (by rw [one_mul]; exact (adjust_bound N hn).trans_lt hs)

/-- An odd subdivision preserves the original midpoint. -/
def refinement (k : ℕ) := (2*k+1) * (N+1)

def slot (k : ℕ) (j : I) := (2*k+1) * j.val + k

lemma refinement_pos (k : ℕ) : 0 < refinement N k := by unfold refinement; positivity

lemma slot_mem (k : ℕ) (j : I) : slot N k j ∈ range (refinement N k) := by
  rw [mem_range, slot, refinement]
  have h := Nat.mul_le_mul_left (2*k+1) j.isLt
  rw [Nat.mul_succ] at h
  omega

lemma node_slot (k : ℕ) (j : I) :
    node (refinement N k) (slot N k j) = node (N+1) j := by
  unfold node refinement slot
  push_cast
  field_simp
  ring

def weight (k i : ℕ) : ℚ := 1 +
  ∑ j : I, if i = slot N k j then adjust N (refinement N k) j else 0

lemma weight_pos (k : ℕ) (hk : cost N < refinement N k) (i : ℕ) :
    0 < weight N k i := by
  have h : |∑ j : I, if i = slot N k j then adjust N (refinement N k) j else 0| < 1 := by
    refine (abs_sum_le_sum_abs _ _).trans_lt
      (lt_of_le_of_lt (sum_le_sum fun j _ => ?_) (adjust_small N (refinement_pos N k) hk))
    split_ifs <;> simp
  unfold weight
  linarith [(abs_lt.mp h).1]

lemma weighted_sum (k : ℕ) (d : I) :
    ∑ i ∈ range (refinement N k), weight N k i * node (refinement N k) i ^ (d : ℕ) =
      refinement N k * moment d := by
  let n := refinement N k
  have hc (j : I) :
      ∑ i ∈ range n, (if i = slot N k j then adjust N n j else 0) * node n i ^ (d : ℕ) =
        adjust N n j * node (N+1) j ^ (d : ℕ) := by
    simp only [ite_mul, zero_mul, sum_ite_eq']
    rw [ite_eq_left (slot_mem N k j), show node n (slot N k j) = _ from node_slot N k j]
  simp only [weight, add_mul, one_mul, sum_mul]
  rw [sum_add_distrib, sum_comm (s := range (refinement N k)) (t := univ)]
  change (∑ i ∈ range n, node n i ^ (d : ℕ)) +
    (∑ j : I, ∑ i ∈ range n, (if i = slot N k j then adjust N n j else 0) *
      node n i ^ (d : ℕ)) = _
  simp_rw [hc]
  rw [adjust_moment, residual]
  dsimp [n]
  ring

/-- A positive rational rule of any prescribed finite order. -/
theorem rational_rule :
    ∃ n : ℕ, 0 < n ∧ ∃ w : ℕ → ℚ, (∀ i, 0 < w i) ∧
      (∑ i ∈ range n, w i) = n ∧
      ∀ d : ℕ, d ≤ N → ∑ i ∈ range n, w i * node n i ^ d = n * moment d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (cost N)
  have hs : k ≤ refinement N k := by
    rw [refinement, Nat.mul_succ]
    omega
  refine ⟨refinement N k, refinement_pos N k, weight N k,
    weight_pos N k (hk.trans_le (by exact_mod_cast hs)), ?_, fun d hd => ?_⟩
  · simpa [moment] using weighted_sum N k (0 : I)
  · exact weighted_sum N k ⟨d,Nat.lt_succ_of_le hd⟩

end NullPenrose.Characteristic.Latitude
