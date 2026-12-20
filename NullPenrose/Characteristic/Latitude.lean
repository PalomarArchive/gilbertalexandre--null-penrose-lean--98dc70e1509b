module

public import NullPenrose.Characteristic.LatitudeRational

/-!
# Interior latitudes with exact integral multiplicities

Clear the denominators of the rational midpoint quadrature and multiply all
weights by `N+1`. Each ring can then carry more than `N` equally spaced points.
-/

@[expose] public section

set_option autoImplicit false

open Finset

noncomputable section

namespace NullPenrose.Characteristic

namespace Latitude

/-- Clear denominators without changing any ratios of weights. -/
lemma integer_scale (N n : ℕ) (w : ℕ → ℚ) (hw : ∀ i, 0 < w i) :
    ∃ D : ℕ, ∃ W : ℕ → ℕ, ∀ i ∈ range n, N < W i ∧ (W i : ℚ) = D * w i := by
  let M := ∏ i ∈ range n, (w i).den
  let k := fun i => (M / (w i).den) * (w i).num.natAbs
  have hM : 0 < M := prod_pos fun i _ => (w i).den_pos
  refine ⟨(N+1) * M, fun i => (N+1) * k i, fun i hi => ?_⟩
  have hd : (w i).den ∣ M := dvd_prod_of_mem (fun j => (w j).den) hi
  have he : (k i : ℚ) = M * w i := by
    unfold k
    rw [Nat.cast_mul, Nat.cast_natAbs,
      abs_of_pos (Rat.num_pos.mpr (hw i)), ← Rat.den_mul_eq_num, ← mul_assoc,
      ← Nat.cast_mul, Nat.div_mul_cancel hd]
  have hk : 0 < k i := by
    rw [← Nat.cast_pos (α := ℚ), he]
    exact mul_pos (Nat.cast_pos.mpr hM) (hw i)
  constructor
  · exact (Nat.lt_succ_self N).trans_le (Nat.le_mul_of_pos_right _ hk)
  · rw [Nat.cast_mul, he, Nat.cast_mul, mul_assoc]

lemma integer_rule (N : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ W : ℕ → ℕ, (∀ i ∈ range n, N < W i) ∧
      ∀ d : ℕ, d ≤ N → ∑ i ∈ range n, (W i : ℚ) * node n i ^ d =
        (↑(∑ i ∈ range n, W i) : ℚ) * moment d := by
  obtain ⟨n,hn,w,hw,hs,hm⟩ := rational_rule N
  obtain ⟨D,W,hW⟩ := integer_scale N n w hw
  refine ⟨n,hn,W,fun i hi => (hW i hi).1,fun d hd => ?_⟩
  have htot : (↑(∑ i ∈ range n, W i) : ℚ) = D * (n : ℚ) := by
    rw [Nat.cast_sum, ← hs, Finset.mul_sum]
    exact sum_congr rfl fun i hi => (hW i hi).2
  rw [htot, mul_assoc, ← hm d hd, Finset.mul_sum]
  exact sum_congr rfl fun i hi => by rw [(hW i hi).2, mul_assoc]

lemma moment_integral (d : ℕ) :
    (moment d : ℝ) = (∫ z in (-1:ℝ)..1, z ^ d) / 2 := by
  rw [integral_pow, moment, one_pow]
  push_cast
  field_simp

end Latitude

open Latitude

/-- Exact latitude quadrature for the probability measure `dz/2`, with strictly
interior nodes. Each multiplicity is large enough to kill all nonconstant
azimuthal modes of degree at most `N` on its ring. -/
theorem latitude_quadrature (N : ℕ) :
    ∃ t : Finset ℝ, ∃ w : ℝ → ℕ,
      (∀ z ∈ t, z ∈ Set.Ioo (-1 : ℝ) 1 ∧ N < w z) ∧
      0 < ∑ z ∈ t, w z ∧
      ∀ d : ℕ, d ≤ N → ∑ z ∈ t, (w z : ℝ) * z ^ d =
        (↑(∑ z ∈ t, w z) : ℝ) * ((∫ z in (-1:ℝ)..1, z ^ d)/2) := by
  classical
  obtain ⟨n,hn,W,hW,hm⟩ := integer_rule N
  let X := fun i : ℕ => (node n i : ℝ)
  have hx : Function.Injective X := fun _ _ he => node_injective hn (Rat.cast_injective he)
  let w := W ∘ Function.invFun X
  have hw (i : ℕ) : w (X i) = W i := congrArg W (Function.leftInverse_invFun hx i)
  refine ⟨(range n).image X,w,?_,?_,fun d hd => ?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hl,hr⟩ := node_interior (mem_range.mp hi)
    rw [hw]
    exact ⟨⟨by dsimp [X]; exact_mod_cast hl, by dsimp [X]; exact_mod_cast hr⟩, hW i hi⟩
  · rw [sum_image hx.injOn]
    simp_rw [hw]
    exact sum_pos (fun i hi => (Nat.zero_le _).trans_lt (hW i hi)) (nonempty_range_iff.mpr hn.ne')
  · rw [sum_image hx.injOn, sum_image hx.injOn, ← moment_integral]
    simp_rw [hw]
    simpa only [Rat.cast_sum, Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, X] using
      congrArg (fun q : ℚ => (q : ℝ)) (hm d hd)

end NullPenrose.Characteristic
