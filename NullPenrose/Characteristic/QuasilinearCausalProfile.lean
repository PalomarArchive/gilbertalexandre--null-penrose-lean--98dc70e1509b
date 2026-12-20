module

public import NullPenrose.Characteristic.QuasilinearLocalProfile

/-!
# Causality of an angularly tapered null collar

Normal and mixed characteristic errors are of first order in the
transverse distance. A bounded slope of the square-root profile controls
the quadratic angular contribution.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Goursat.Chart

namespace Rect

variable {K τ χ : ℝ} {g : Plane} {B : Space} {C : Coeff}

def rate (K : ℝ) := 6*K + 32*K^3

theorem rate_pos (h : 0 < K) : 0 < rate K := by unfold rate; positivity

structure Bounds (K τ χ : ℝ) (g : Plane) (B : Space) (C : Coeff) : Prop where
  one : 1 ≤ K
  time : 0 ≤ τ
  small : τ ≤ 1
  scale : 8 * τ * K^3 ≤ 1
  size : |χ| ≤ K
  derivatives : ∀ i, |g i| ≤ K
  first : ∀ i : Fin 2, |B i.succ| ≤ K
  second : ∀ i j : Fin 2, |C i.succ j.succ| ≤ K
  symmetric : Symmetric C
  diagonal : 0 ≤ C 0 0
  axis : -(K * (τ * χ^2)) ≤ 1 + B 0 - C 0 0
  drift : ∀ i : Fin 2, |B i.succ - 2*C 0 i.succ| ≤ K * (τ * χ^2)

namespace Bounds

variable (h : Bounds K τ χ g B C)
include h

theorem positive : 0 < K := zero_lt_one.trans_le h.one

theorem weight : 0 ≤ τ * χ^2 := mul_nonneg h.time (sq_nonneg _)

theorem angular (i : Fin 2) :
    |slope τ χ g i.succ| ≤ 2 * τ * |χ| * K := by
  rw [slope_succ, abs_mul,abs_mul,abs_mul,abs_of_nonneg h.time,abs_of_pos zero_lt_two]
  have hτ := h.time
  exact mul_le_mul_of_nonneg_left (h.derivatives i) (by positivity)

theorem angular_small (i : Fin 2) : K * |slope τ χ g i.succ| ≤ 1/4 := by
  have hK := h.positive
  have hτ := h.time
  calc
    _ ≤ K * (2 * τ * |χ| * K) := mul_le_mul_of_nonneg_left (h.angular i) hK.le
    _ ≤ K * (2 * τ * K * K) := by gcongr; exact h.size
    _ ≤ _ := by linarith only [h.scale]

theorem angular_one (i : Fin 2) : |slope τ χ g i.succ| ≤ 1 := by
  linarith only [le_mul_of_one_le_left (abs_nonneg (slope τ χ g i.succ)) h.one, h.angular_small i]

theorem shift :
    -(1/2) ≤ ∑ i : Fin 2, B i.succ * slope τ χ g i.succ := by
  have hx (i : Fin 2) : -(1/4) ≤ B i.succ * slope τ χ g i.succ := by
    apply neg_le.mp
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (h.first i) (abs_nonneg _)).trans (h.angular_small i)
  rw [Fin.sum_univ_two]
  linarith only [hx 0,hx 1]

theorem transverse :
    -(2*K*(τ*χ^2)) ≤ ∑ i : Fin 2, (B i.succ - 2*C 0 i.succ) * slope τ χ g i.succ := by
  have hx (i : Fin 2) : -(K*(τ*χ^2)) ≤
      (B i.succ - 2*C 0 i.succ) * slope τ χ g i.succ := by
    apply neg_le.mp
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.angular_one i)).trans (h.drift i)
  rw [Fin.sum_univ_two]
  linarith only [hx 0,hx 1]

theorem quadratic_term (i j : Fin 2) :
    C i.succ j.succ * slope τ χ g i.succ * slope τ χ g j.succ ≤
      4 * K^3 * (τ * χ^2) := by
  have hK := h.positive
  have hτ := h.time
  calc
    _ ≤ |C i.succ j.succ * slope τ χ g i.succ * slope τ χ g j.succ| := le_abs_self _
    _ ≤ K * (2 * τ * |χ| * K) * (2 * τ * |χ| * K) := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (h.second i j) (h.angular i) (abs_nonneg _) hK.le)
        (h.angular j) (abs_nonneg _) (by positivity)
    _ = (4 * K^3 * τ) * (|χ|^2) * τ := by ring
    _ ≤ _ := by
      rw [sq_abs]
      exact (mul_le_of_le_one_right (by positivity) h.small).trans (le_of_eq (by ring))

theorem quadratic :
    (∑ i : Fin 2, ∑ j : Fin 2,
      C i.succ j.succ * slope τ χ g i.succ * slope τ χ g j.succ) ≤
      16 * K^3 * (τ * χ^2) := by
  simp only [Fin.sum_univ_two]
  linarith only [h.quadratic_term 0 0,h.quadratic_term 0 1,
    h.quadratic_term 1 0,h.quadratic_term 1 1]

omit h in
theorem causal_algebra {s m y z d f q : ℝ} (hK : 0 < K)
    (hm : 0 ≤ m) (hs : s = 1 + rate K * m)
    (hz : 0 ≤ z) (hy : -(K*m) ≤ 1 + y - z) (hd : -(1/2) ≤ d)
    (hf : -(2*K*m) ≤ f) (hq : q ≤ 16*K^3*m) :
    0 ≤ (s-1)*(s+z+d) + s*(1+y-z) + f - q := by
  have hrate := rate_pos hK
  have hs' : 1 ≤ s := by rw [hs]; exact le_add_of_nonneg_right (mul_nonneg hrate.le hm)
  have h₁ := mul_le_mul_of_nonneg_left
    (show s/2 ≤ s+z+d by linarith) (sub_nonneg.mpr hs')
  rw [show s-1 = rate K * m by linarith] at h₁ ⊢
  have h₂ := mul_le_mul_of_nonneg_left hy (zero_le_one.trans hs')
  have h₃ := mul_le_mul_of_nonneg_right hs' (show 0 ≤ (2*K+16*K^3)*m by positivity)
  unfold rate at h₁ ⊢
  linarith only [h₁,h₂,h₃,hf,hq]

theorem normal_speed :
    0 < 1 + rate K * (τ * χ^2) :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (rate_pos h.positive).le h.weight)

/-- The tapered level sets have a causal normal even though the angular
cuts need not be wide compared to the time interval. -/
theorem causal :
    let s := 1 + rate K * (τ * χ^2)
    let n := slope τ χ g
    (∑ i, ∑ j, C i j * n i * n j) ≤ s * (s + ∑ i, B i * n i) := by
  let s := 1 + rate K * (τ * χ^2)
  have h₀ := causal_algebra (s := s) h.positive h.weight rfl h.diagonal h.axis
    h.shift h.transverse h.quadratic
  dsimp only
  simp only [Fin.sum_univ_succ (n := 2), Fin.sum_univ_two, slope_zero,
    h.symmetric (Fin.succ 0) 0, h.symmetric (Fin.succ 1) 0] at h₀ ⊢
  unfold s at h₀
  linarith only [h₀]

end Bounds

end Rect

end Wave

end NullPenrose.Characteristic.Quasilinear
