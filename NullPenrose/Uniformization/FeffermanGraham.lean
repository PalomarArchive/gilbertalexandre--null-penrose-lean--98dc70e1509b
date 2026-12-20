module

public import Mathlib

/-!
# Theorem 16 (`thm:ads`): the Fefferman–Graham boundary charge (`eq:boundary`)

The collar is `g = (L²/z²)(dz² + g_z)`, `g_z = -(1+z²/4)²dt² + (1-z²/4)²γ + z³H + O(z⁴)`,
`tr_γ H_AB = H_tt` (`eq:fg`), and the expanding sheet arrives transversally at the cut `t = t₀`.
All estimates carry explicit constants.

* **The null graph** (`nullGraph0`, `null_graph_expansion`). Dropping angular terms, the null
  equation `(∂_zφ)² + g_z^{tt} = 0` for `g_z^{tt} = -(1+z²/4)^{-2}` is solved by
  `φ₀ = 2 arctan(z/2)` (`nullGraph0_null`), with `0 ≤ φ₀ - (z - z³/12) ≤ z⁵/80`
  (`nullGraph0_expansion`); any graph whose null equation holds up to `O(z³)` satisfies
  `|φ - (z - z³/12)| ≤ (5C/16 + 1/80) z⁴`.
* **The mean curvature** (`meanCurv_expansion`): `L H_N = 2 - (z/2) tr(g_z^{-1}∂_z g_z)` and a trace
  `-2z + 3z²H_tt + O(z³)` give `L H_N = 2 + z² - (3/2)z³H_tt + O(z⁴)`.
* **The charge density** (`F_expansion`): with `θp/2 = (H_U² - H_N²)/4`, `L²K_q = z² + O(z⁴)`,
  `L H_U = O(z³)`, `L² dv_q Z, L²|Z|² = O(z⁴)`:
  `L²(F_τ + 1/L²) = (3/2)z³H_tt + O(z⁴)`; with the uniformized radius
  `r = L(1 - z²/4 + O(z³))/z` (`density_bound`): `|r³(F_τ + ν) - (3L/2)H_tt| ≤ K z`.
* **The limit** (`boundary_charge_tendsto`): averaging over the sky against any bounded weight
  (`1` or `𝐧`), `½⟨𝐥 r³(F_τ + ν)⟩ → (3L/4)⟨𝐥 H_tt⟩ = (3L/16π)∫𝐥 H_tt dΩ` as `z ↓ 0`.
* **The radial densities** (`radial_density`): on a round cut of Reissner–Nordström–(anti-)de
  Sitter, `r³(K + θp/2 + ν) = 2m - Q²/r` exactly; for Schwarzschild–AdS this is `2m`, matching
  `H_tt = 4m/(3L)` (`sads_boundary_value`), and the Schwarzschild–AdS cut family
  `r = L(1 - z²/4)/z` satisfies the hypotheses of `density_bound` (`sads_cut_hypotheses`).
* **Equality** (`ibp_profile`, `vpp_eq_zero_of_tendsto`, `affine_of_vpp_zero`): the identity
  `v(S) - S v'(S) - v(0) = ∫₀^S t(-v'')` and, at equality, the vanishing of these integrals along
  `S → ∞` with `v'' ≤ 0` force `v'' = 0`, so the area radius is affine in the affine parameter.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Real MeasureTheory Set Filter Topology

/-! ## 1. The null graph -/

/-- **The leading-order null graph** `φ₀(z) = 2 arctan(z/2)`. -/
def nullGraph0 (z : ℝ) : ℝ := 2 * Real.arctan (z / 2)

lemma hasDerivAt_nullGraph0 (z : ℝ) : HasDerivAt nullGraph0 (1 / (1 + z ^ 2 / 4)) z := by
  have h := ((Real.hasDerivAt_arctan (z / 2)).comp z ((hasDerivAt_id z).div_const 2)).const_mul 2
  refine h.congr_deriv ?_
  field_simp
  ring

/-- **The null equation** `(φ₀')²(1 + z²/4)² = 1`, i.e. `(∂_zφ)² + g_z^{tt} = 0`. -/
theorem nullGraph0_null (z : ℝ) : (1 / (1 + z ^ 2 / 4)) ^ 2 * (1 + z ^ 2 / 4) ^ 2 = 1 := by
  have : (0 : ℝ) < 1 + z ^ 2 / 4 := by positivity
  field_simp

lemma nullGraph0_zero : nullGraph0 0 = 0 := by simp [nullGraph0]

/-- Monotonicity on `[0, z]` from a nonnegative derivative. -/
lemma le_of_deriv_nonneg_Icc {g g' : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hg : ∀ t ∈ Icc 0 z, HasDerivAt g (g' t) t) (hg' : ∀ t ∈ Icc 0 z, 0 ≤ g' t) :
    g 0 ≤ g z := by
  have hmono : MonotoneOn g (Icc 0 z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc 0 z)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hg t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      exact hg' t (Ioo_subset_Icc_self ht)
  exact hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz

/-- **`0 ≤ 2 arctan(z/2) - (z - z³/12) ≤ z⁵/80`** for `z ≥ 0`. -/
theorem nullGraph0_expansion {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ nullGraph0 z - (z - z ^ 3 / 12) ∧ nullGraph0 z - (z - z ^ 3 / 12) ≤ z ^ 5 / 80 := by
  have hpoly : ∀ t : ℝ, HasDerivAt (fun t => t - t ^ 3 / 12) (1 - t ^ 2 / 4) t := fun t => by
    refine ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 12)).congr_deriv ?_
    push_cast; ring
  have hD : ∀ t : ℝ, HasDerivAt (fun t => nullGraph0 t - (t - t ^ 3 / 12))
      (1 / (1 + t ^ 2 / 4) - (1 - t ^ 2 / 4)) t := fun t =>
    (hasDerivAt_nullGraph0 t).sub (hpoly t)
  have hD' : ∀ t : ℝ, 1 / (1 + t ^ 2 / 4) - (1 - t ^ 2 / 4) = (t ^ 2 / 4) ^ 2 / (1 + t ^ 2 / 4) :=
    fun t => by
      have : (0 : ℝ) < 1 + t ^ 2 / 4 := by positivity
      field_simp
      ring
  constructor
  · have := le_of_deriv_nonneg_Icc hz (fun t _ => hD t) (fun t _ => by rw [hD']; positivity)
    simpa [nullGraph0_zero] using this
  · have h5 : ∀ t : ℝ, HasDerivAt (fun t => t ^ 5 / 80 - (nullGraph0 t - (t - t ^ 3 / 12)))
        (t ^ 4 / 16 - (1 / (1 + t ^ 2 / 4) - (1 - t ^ 2 / 4))) t := fun t => by
      refine (((hasDerivAt_pow 5 t).div_const 80).sub (hD t)).congr_deriv ?_
      push_cast; ring
    have := le_of_deriv_nonneg_Icc hz (fun t _ => h5 t) (fun t _ => by
      rw [hD']
      have hp : (0 : ℝ) < 1 + t ^ 2 / 4 := by positivity
      rw [show t ^ 4 / 16 - (t ^ 2 / 4) ^ 2 / (1 + t ^ 2 / 4) =
        (t ^ 2 / 4) ^ 2 * (t ^ 2 / 4) / (1 + t ^ 2 / 4) by field_simp; ring]
      positivity)
    simp [nullGraph0_zero] at this
    linarith

/-- **Integration of a derivative bound.** If `|f'(t)| ≤ c tⁿ` on `[0, z]` and `f(0) = 0`, then
`|f(z)| ≤ c z^{n+1}/(n+1)`. -/
theorem abs_le_of_deriv_le_pow {f f' : ℝ → ℝ} {c z : ℝ} (n : ℕ) (hz : 0 ≤ z)
    (hf : ∀ t ∈ Icc 0 z, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc 0 z, |f' t| ≤ c * t ^ n)
    (h0 : f 0 = 0) : |f z| ≤ c * z ^ (n + 1) / (n + 1) := by
  have hp : ∀ t : ℝ, HasDerivAt (fun t => c * t ^ (n + 1) / (n + 1)) (c * t ^ n) t := fun t => by
    refine (((hasDerivAt_pow (n + 1) t).const_mul c).div_const ((n : ℝ) + 1)).congr_deriv ?_
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  have h1 := le_of_deriv_nonneg_Icc hz (g := fun t => c * t ^ (n + 1) / (n + 1) - f t)
    (fun t ht => (hp t).sub (hf t ht)) (fun t ht => by
      have := (abs_le.1 (hb t ht)).2; linarith)
  have h2 := le_of_deriv_nonneg_Icc hz (g := fun t => c * t ^ (n + 1) / (n + 1) + f t)
    (fun t ht => (hp t).add (hf t ht)) (fun t ht => by
      have := (abs_le.1 (hb t ht)).1; linarith)
  simp only [h0, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, mul_zero, zero_div, sub_zero, add_zero] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **The null graph to order `z³` (proof of `thm:ads`).** If the graph `t = t₀ + φ(z)` has
`φ(0) = 0`, `φ' > 0` and its null equation holds up to `O(z³)`,
`|(φ')² - (1 + z²/4)^{-2}| ≤ C z³` on `[0, z₀]`, `z₀ ≤ 1`, then
`|φ(z) - (z - z³/12)| ≤ (5C/16 + 1/80) z⁴`. -/
theorem null_graph_expansion {φ φ' : ℝ → ℝ} {C z₀ : ℝ} (hC : 0 ≤ C) (hz₀ : z₀ ≤ 1)
    (hφ : ∀ t ∈ Icc 0 z₀, HasDerivAt φ (φ' t) t) (hpos : ∀ t ∈ Icc 0 z₀, 0 < φ' t)
    (hnull : ∀ t ∈ Icc 0 z₀, |φ' t ^ 2 - (1 / (1 + t ^ 2 / 4)) ^ 2| ≤ C * t ^ 3)
    (h0 : φ 0 = 0) :
    ∀ z ∈ Icc 0 z₀, |φ z - (z - z ^ 3 / 12)| ≤ (5 * C / 16 + 1 / 80) * z ^ 4 := by
  intro z hz
  have hslope : ∀ t ∈ Icc 0 z, |φ' t - 1 / (1 + t ^ 2 / 4)| ≤ 5 / 4 * C * t ^ 3 := by
    intro t ht
    have ht' : t ∈ Icc 0 z₀ := ⟨ht.1, le_trans ht.2 hz.2⟩
    have hb : 0 < 1 / (1 + t ^ 2 / 4) := by positivity
    have ha := hpos t ht'
    have hnt := hnull t ht'
    have hfac : φ' t ^ 2 - (1 / (1 + t ^ 2 / 4)) ^ 2 =
        (φ' t - 1 / (1 + t ^ 2 / 4)) * (φ' t + 1 / (1 + t ^ 2 / 4)) := by ring
    rw [hfac, abs_mul, abs_of_pos (by linarith : 0 < φ' t + 1 / (1 + t ^ 2 / 4))] at hnt
    have hle : |φ' t - 1 / (1 + t ^ 2 / 4)| * (1 / (1 + t ^ 2 / 4)) ≤ C * t ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hnt
    have ht1 : t ≤ 1 := le_trans ht'.2 hz₀
    have hinv : 1 + t ^ 2 / 4 ≤ 5 / 4 := by nlinarith [ht.1]
    have hpos' : (0 : ℝ) < 1 + t ^ 2 / 4 := by positivity
    rw [mul_one_div, div_le_iff₀ hpos'] at hle
    calc |φ' t - 1 / (1 + t ^ 2 / 4)| ≤ C * t ^ 3 * (1 + t ^ 2 / 4) := hle
      _ ≤ C * t ^ 3 * (5 / 4) := by
          apply mul_le_mul_of_nonneg_left hinv; have := ht.1; positivity
      _ = 5 / 4 * C * t ^ 3 := by ring
  have hdiff := abs_le_of_deriv_le_pow 3 hz.1 (f := fun t => φ t - nullGraph0 t)
    (fun t ht => (hφ t ⟨ht.1, le_trans ht.2 hz.2⟩).sub (hasDerivAt_nullGraph0 t)) hslope
    (by simp [h0, nullGraph0_zero])
  obtain ⟨-, h80⟩ := nullGraph0_expansion hz.1
  have h0' := (nullGraph0_expansion hz.1).1
  have hz5 : z ^ 5 ≤ z ^ 4 := by
    have hz1 : z ≤ 1 := le_trans hz.2 hz₀
    have := hz.1
    calc z ^ 5 = z ^ 4 * z := by ring
      _ ≤ z ^ 4 * 1 := mul_le_mul_of_nonneg_left hz1 (by positivity)
      _ = z ^ 4 := by ring
  calc |φ z - (z - z ^ 3 / 12)| = |(φ z - nullGraph0 z) + (nullGraph0 z - (z - z ^ 3 / 12))| := by
        ring_nf
    _ ≤ |φ z - nullGraph0 z| + |nullGraph0 z - (z - z ^ 3 / 12)| := abs_add_le _ _
    _ ≤ 5 / 4 * C * z ^ (3 + 1) / (3 + 1) + z ^ 5 / 80 := by
        rw [abs_of_nonneg h0']
        exact add_le_add (by exact_mod_cast hdiff) h80
    _ ≤ (5 * C / 16 + 1 / 80) * z ^ 4 := by
        have : 0 ≤ C * z ^ 4 := by have := hz.1; positivity
        nlinarith

/-! ## 2. The mean curvature and the charge density -/

/-- **The mean curvature of the cut** (`L H_N = 2 - (z/2) tr(g_z^{-1}∂_z g_z)`): a trace
`-2z + 3z²H_tt + O(z³)` gives `L H_N = 2 + z² - (3/2)z³H_tt + O(z⁴)`. -/
theorem meanCurv_expansion {T z h C : ℝ} (hz : 0 ≤ z)
    (hT : |T - (-2 * z + 3 * z ^ 2 * h)| ≤ C * z ^ 3) :
    |(2 - z / 2 * T) - (2 + z ^ 2 - 3 / 2 * z ^ 3 * h)| ≤ C / 2 * z ^ 4 := by
  rw [show (2 - z / 2 * T) - (2 + z ^ 2 - 3 / 2 * z ^ 3 * h) =
      -(z / 2) * (T - (-2 * z + 3 * z ^ 2 * h)) by ring, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ z / 2)]
  calc z / 2 * |T - (-2 * z + 3 * z ^ 2 * h)| ≤ z / 2 * (C * z ^ 3) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = C / 2 * z ^ 4 := by ring

lemma abs_add7 (a b c d e f g : ℝ) :
    |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  have h1 := abs_add_le (a + b + c + d + e + f) g
  have h2 := abs_add_le (a + b + c + d + e) f
  have h3 := abs_add_le (a + b + c + d) e
  have h4 := abs_add_le (a + b + c) d
  have h5 := abs_add_le (a + b) c
  have h6 := abs_add_le a b
  linarith

/-- The constant of `F_expansion`. -/
def fConst (C M τ : ℝ) : ℝ := (2 + |τ|) * C + C ^ 2 / 2 + (1 + 3 * M + 9 / 4 * M ^ 2) / 4 + (3 + 3 / 2 * M) * C / 2

/-- **The charge density to order `z³` (proof of `thm:ads`).** With
`L H_N = 2 + z² - (3/2)z³h + e_N`, `L H_U = e_U`, `L²K_q = z² + e_K`, `L² dv_q Z = e_D`,
`L²|Z|² = e_Z` (errors `O(z⁴)`, resp. `O(z³)` for `e_U`) and `θp/2 = (H_U² - H_N²)/4`,
`L²(F_τ + 1/L²) = L²K_q + ((L H_U)² - (L H_N)²)/4 + L² dv_q Z + τ L²|Z|² + 1` equals
`(3/2)z³h + O(z⁴)`, for `0 ≤ z ≤ 1`, `|h| ≤ M` and any fixed `τ`. -/
theorem F_expansion {z h M C τ eN eU eK eD eZ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C)
    (hM : |h| ≤ M)
    (hN : |eN| ≤ C * z ^ 4) (hU : |eU| ≤ C * z ^ 3) (hK : |eK| ≤ C * z ^ 4)
    (hD : |eD| ≤ C * z ^ 4) (hZ : |eZ| ≤ C * z ^ 4) :
    |(z ^ 2 + eK) + (eU ^ 2 - (2 + z ^ 2 - 3 / 2 * z ^ 3 * h + eN) ^ 2) / 4 + eD + τ * eZ + 1 -
      3 / 2 * z ^ 3 * h| ≤ fConst C M τ * z ^ 4 := by
  have hE : (z ^ 2 + eK) + (eU ^ 2 - (2 + z ^ 2 - 3 / 2 * z ^ 3 * h + eN) ^ 2) / 4 + eD +
      τ * eZ + 1 - 3 / 2 * z ^ 3 * h =
      eK + eU ^ 2 / 4 + -(z ^ 4 * (1 - 3 * z * h + 9 / 4 * z ^ 2 * h ^ 2) / 4) +
        -((2 + z ^ 2 - 3 / 2 * z ^ 3 * h) * eN / 2) + -(eN ^ 2 / 4) + eD + τ * eZ := by
    ring
  rw [hE]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM
  have hha : 0 ≤ |h| := abs_nonneg h
  have hz4 : 0 ≤ z ^ 4 := by positivity
  have hz2 : z ^ 2 ≤ 1 := pow_le_one₀ hz hz1
  have hz3 : z ^ 3 ≤ 1 := pow_le_one₀ hz hz1
  have hz3' : 0 ≤ z ^ 3 := by positivity
  have hz6 : z ^ 6 ≤ z ^ 4 := pow_le_pow_of_le_one hz hz1 (by norm_num)
  have hz8 : z ^ 8 ≤ z ^ 4 := pow_le_pow_of_le_one hz hz1 (by norm_num)
  have hh2 : h ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ hha hM 2
  have hCz : 0 ≤ C * z ^ 4 := mul_nonneg hC hz4
  have t2 : |eU ^ 2 / 4| ≤ C ^ 2 / 4 * z ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    have h1 : eU ^ 2 ≤ (C * z ^ 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hU 2
    have h2 : (C * z ^ 3) ^ 2 = C ^ 2 * z ^ 6 := by ring
    have h3 : C ^ 2 * z ^ 6 ≤ C ^ 2 * z ^ 4 := mul_le_mul_of_nonneg_left hz6 (sq_nonneg C)
    linarith
  have hzh : |z * h| ≤ M := by
    rw [abs_mul, abs_of_nonneg hz]
    calc z * |h| ≤ 1 * M := mul_le_mul hz1 hM hha zero_le_one
      _ = M := one_mul M
  have hz2h2 : z ^ 2 * h ^ 2 ≤ M ^ 2 := by
    calc z ^ 2 * h ^ 2 ≤ 1 * M ^ 2 := mul_le_mul hz2 hh2 (sq_nonneg h) zero_le_one
      _ = M ^ 2 := one_mul _
  have hin : |1 - 3 * z * h + 9 / 4 * z ^ 2 * h ^ 2| ≤ 1 + 3 * M + 9 / 4 * M ^ 2 := by
    have e1 : |3 * z * h| ≤ 3 * M := by
      rw [show 3 * z * h = 3 * (z * h) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      linarith
    have e2 : |9 / 4 * z ^ 2 * h ^ 2| ≤ 9 / 4 * M ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have e3 : |1 - 3 * z * h| ≤ 1 + 3 * M := by
      have := abs_sub (1 : ℝ) (3 * z * h); rw [abs_one] at this; linarith
    have := abs_add_le (1 - 3 * z * h) (9 / 4 * z ^ 2 * h ^ 2)
    linarith
  have t3 : |-(z ^ 4 * (1 - 3 * z * h + 9 / 4 * z ^ 2 * h ^ 2) / 4)| ≤
      (1 + 3 * M + 9 / 4 * M ^ 2) / 4 * z ^ 4 := by
    rw [abs_neg, abs_div, abs_mul, abs_of_nonneg hz4, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := mul_le_mul_of_nonneg_left hin hz4
    linarith
  have hBb : |2 + z ^ 2 - 3 / 2 * z ^ 3 * h| ≤ 3 + 3 / 2 * M := by
    have e1 : |3 / 2 * z ^ 3 * h| ≤ 3 / 2 * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg hz3', abs_of_pos (by norm_num : (0:ℝ) < 3 / 2)]
      have : z ^ 3 * |h| ≤ 1 * M := mul_le_mul hz3 hM hha zero_le_one
      linarith
    have e2 : |2 + z ^ 2| ≤ 3 := by rw [abs_of_nonneg (by positivity)]; linarith
    have := abs_sub (2 + z ^ 2) (3 / 2 * z ^ 3 * h)
    linarith
  have t4 : |-((2 + z ^ 2 - 3 / 2 * z ^ 3 * h) * eN / 2)| ≤ (3 + 3 / 2 * M) * C / 2 * z ^ 4 := by
    rw [abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := mul_le_mul hBb hN (abs_nonneg _) (by linarith)
    linarith
  have t5 : |-(eN ^ 2 / 4)| ≤ C ^ 2 / 4 * z ^ 4 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have h1 : eN ^ 2 ≤ (C * z ^ 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hN 2
    have h2 : (C * z ^ 4) ^ 2 = C ^ 2 * z ^ 8 := by ring
    have h3 : C ^ 2 * z ^ 8 ≤ C ^ 2 * z ^ 4 := mul_le_mul_of_nonneg_left hz8 (sq_nonneg C)
    linarith
  have t7 : |τ * eZ| ≤ |τ| * C * z ^ 4 := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hZ (abs_nonneg τ)
  have hsum := abs_add7 eK (eU ^ 2 / 4) (-(z ^ 4 * (1 - 3 * z * h + 9 / 4 * z ^ 2 * h ^ 2) / 4))
    (-((2 + z ^ 2 - 3 / 2 * z ^ 3 * h) * eN / 2)) (-(eN ^ 2 / 4)) eD (τ * eZ)
  have hfc : fConst C M τ * z ^ 4 = C * z ^ 4 + C ^ 2 / 4 * z ^ 4 +
      (1 + 3 * M + 9 / 4 * M ^ 2) / 4 * z ^ 4 + (3 + 3 / 2 * M) * C / 2 * z ^ 4 +
      C ^ 2 / 4 * z ^ 4 + C * z ^ 4 + |τ| * C * z ^ 4 := by
    unfold fConst; ring
  rw [hfc]
  linarith

/-- **The uniformized charge density** (`eq:boundary`). If the uniformized radius has
`r³ = L³q/z³` with `|q - 1| ≤ C z²` (`r = L(1 - z²/4 + O(z³))/z`) and
`|L²(F_τ + ν) - (3/2)z³h| ≤ C z⁴`, then `|r³(F_τ + ν) - (3L/2)h| ≤ L((3/2)CM + (1 + C)C) z` for
`0 < z ≤ 1`, `|h| ≤ M`. -/
theorem density_bound {L z q F h M C : ℝ} (hL : 0 < L) (hz : 0 < z) (hz1 : z ≤ 1) (hC : 0 ≤ C)
    (hM : |h| ≤ M) (hq : |q - 1| ≤ C * z ^ 2)
    (hF : |L ^ 2 * F - 3 / 2 * z ^ 3 * h| ≤ C * z ^ 4) :
    |L ^ 3 * q / z ^ 3 * F - 3 * L / 2 * h| ≤ L * (3 / 2 * C * M + (1 + C) * C) * z := by
  have hz3 : 0 < z ^ 3 := by positivity
  have hid : L ^ 3 * q / z ^ 3 * F - 3 * L / 2 * h =
      3 / 2 * L * h * (q - 1) + L * q * (L ^ 2 * F - 3 / 2 * z ^ 3 * h) / z ^ 3 := by
    field_simp; ring
  rw [hid]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM
  have hz2 : z ^ 2 ≤ z := by nlinarith
  have hqa : |q| ≤ 1 + C := by
    have : |q| ≤ |q - 1| + 1 := by
      calc |q| = |(q - 1) + 1| := by ring_nf
        _ ≤ |q - 1| + |1| := abs_add_le _ _
        _ = |q - 1| + 1 := by rw [abs_one]
    have : C * z ^ 2 ≤ C := by
      have : z ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith
  have a1 : |3 / 2 * L * h * (q - 1)| ≤ L * (3 / 2 * C * M) * z := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3 / 2), abs_of_pos hL]
    calc 3 / 2 * L * |h| * |q - 1| ≤ 3 / 2 * L * M * (C * z ^ 2) := by
          gcongr
      _ ≤ 3 / 2 * L * M * (C * z) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hz2 hC
      _ = L * (3 / 2 * C * M) * z := by ring
  have a2 : |L * q * (L ^ 2 * F - 3 / 2 * z ^ 3 * h) / z ^ 3| ≤ L * ((1 + C) * C) * z := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hL, abs_of_pos hz3, div_le_iff₀ hz3]
    calc L * |q| * |L ^ 2 * F - 3 / 2 * z ^ 3 * h| ≤ L * (1 + C) * (C * z ^ 4) := by
          gcongr
      _ = L * ((1 + C) * C) * z * z ^ 3 := by ring
  calc |3 / 2 * L * h * (q - 1) + L * q * (L ^ 2 * F - 3 / 2 * z ^ 3 * h) / z ^ 3|
      ≤ |3 / 2 * L * h * (q - 1)| + |L * q * (L ^ 2 * F - 3 / 2 * z ^ 3 * h) / z ^ 3| :=
        abs_add_le _ _
    _ ≤ L * (3 / 2 * C * M) * z + L * ((1 + C) * C) * z := add_le_add a1 a2
    _ = L * (3 / 2 * C * M + (1 + C) * C) * z := by ring

/-! ## 3. The limit of the sky average -/

/-- **The boundary charge (`eq:boundary`).** If the densities `ρ_z = r³(F_τ + ν)` on `S_z` are
uniformly within `K z` of `ρ₀ = (3L/2)H_tt`, then for every bounded measurable weight `w` (the
components of `𝐥 = (1, 𝐧)`) the sky averages `∫ ρ_z w dP` converge to `∫ ρ₀ w dP` as `z ↓ 0`. -/
theorem boundary_charge_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {ρ : ℝ → Ω → ℝ} {ρ₀ : Ω → ℝ} {w : Ω → V} {K z₀ : ℝ} (hz₀ : 0 < z₀)
    (hint : ∀ z ∈ Ioo 0 z₀, Integrable (ρ z) P) (hint0 : Integrable ρ₀ P)
    (hw : AEStronglyMeasurable w P) (hwb : ∀ x, ‖w x‖ ≤ 1)
    (hbound : ∀ z ∈ Ioo 0 z₀, ∀ x, |ρ z x - ρ₀ x| ≤ K * z) :
    Tendsto (fun z => ∫ x, ρ z x • w x ∂P) (𝓝[>] 0) (𝓝 (∫ x, ρ₀ x • w x ∂P)) := by
  have hwL : MemLp w ⊤ P := memLp_top_of_bound hw 1 (ae_of_all _ hwb)
  have hKz : Tendsto (fun z : ℝ => K * z) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ => K * z) (𝓝 0) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id).tendsto (0 : ℝ)
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo 0 z₀ := Ioo_mem_nhdsGT hz₀
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hKz
  filter_upwards [hev] with z hz
  have hi1 : Integrable (fun x => ρ z x • w x) P := (hint z hz).smul_of_top_left hwL
  have hi0 : Integrable (fun x => ρ₀ x • w x) P := hint0.smul_of_top_left hwL
  rw [← integral_sub hi1 hi0, norm_norm]
  have hb : ∀ᵐ x ∂P, ‖ρ z x • w x - ρ₀ x • w x‖ ≤ K * z := ae_of_all _ fun x => by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc |ρ z x - ρ₀ x| * ‖w x‖ ≤ K * z * 1 :=
          mul_le_mul (hbound z hz x) (hwb x) (norm_nonneg _)
            (le_trans (abs_nonneg _) (hbound z hz x))
      _ = K * z := mul_one _
  have := norm_integral_le_of_norm_le_const hb
  rwa [probReal_univ, mul_one] at this

/-! ## 4. Radial densities and the Schwarzschild–AdS cut family -/

/-- **The radial charge density.** On a round cut of radius `r` of Reissner–Nordström–(A)dS
(`K = 1/r²`, `θ = 2/r`, `Z = 0`, `p = -(1 - 2m/r + Q²/r² + νr²)/r`),
`r³(K + θp/2 + ν) = 2m - Q²/r`. -/
theorem radial_density (m Q ν : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r ^ 3 * (1 / r ^ 2 + 2 / r * (-(1 - 2 * m / r + Q ^ 2 / r ^ 2 + ν * r ^ 2) / r) / 2 + ν) =
      2 * m - Q ^ 2 / r := by
  field_simp
  ring

/-- **The Schwarzschild–AdS boundary value**: `H_tt = 4m/(3L)` gives `(3L/4)H_tt = m` and
`(3L/2)H_tt = 2m`, the constant radial density. -/
theorem sads_boundary_value {m L : ℝ} (hL : L ≠ 0) :
    3 * L / 4 * (4 * m / (3 * L)) = m ∧ 3 * L / 2 * (4 * m / (3 * L)) = 2 * m := by
  have h3 : 3 * L ≠ 0 := mul_ne_zero (by norm_num) hL
  refine ⟨?_, ?_⟩
  · rw [show 3 * L / 4 * (4 * m / (3 * L)) = m * ((3 * L) / (3 * L)) by ring, div_self h3,
      mul_one]
  · rw [show 3 * L / 2 * (4 * m / (3 * L)) = 2 * m * ((3 * L) / (3 * L)) by ring, div_self h3,
      mul_one]

/-- **The Schwarzschild–AdS cut family satisfies the hypotheses of `density_bound`.** For the
round cuts of radius `r = L(1 - z²/4)/z`, `q = (zr/L)³ = (1 - z²/4)³` has `|q - 1| ≤ z²`, and
`F + ν = 2m/r³` has `|L²(F + ν) - (3/2)z³(4m/(3L))| ≤ (4|m|/L) z⁴` for `0 < z ≤ 1`. -/
theorem sads_cut_hypotheses {m L z : ℝ} (hL : 0 < L) (hz : 0 < z) (hz1 : z ≤ 1) :
    |(z * (L * (1 - z ^ 2 / 4) / z) / L) ^ 3 - 1| ≤ z ^ 2 ∧
      |L ^ 2 * (2 * m / (L * (1 - z ^ 2 / 4) / z) ^ 3) - 3 / 2 * z ^ 3 * (4 * m / (3 * L))| ≤
        4 * |m| / L * z ^ 4 := by
  have hz2 : z ^ 2 ≤ 1 := pow_le_one₀ hz.le hz1
  set a := 1 - z ^ 2 / 4 with hadef
  have ha : 3 / 4 ≤ a := by rw [hadef]; linarith
  have ha0 : 0 < a := by linarith
  have ha1 : a ≤ 1 := by rw [hadef]; nlinarith [sq_nonneg z]
  have h1a : 0 ≤ 1 - a ^ 3 := by
    have : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le ha1
    linarith
  have h1a' : 1 - a ^ 3 ≤ 3 / 4 * z ^ 2 := by
    have e : 1 - a ^ 3 = (z ^ 2 / 4) * (1 + a + a ^ 2) := by rw [hadef]; ring
    have h3 : 1 + a + a ^ 2 ≤ 3 := by nlinarith
    rw [e]
    calc z ^ 2 / 4 * (1 + a + a ^ 2) ≤ z ^ 2 / 4 * 3 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 3 / 4 * z ^ 2 := by ring
  constructor
  · rw [show z * (L * a / z) / L = a by field_simp, abs_le]
    constructor <;> nlinarith
  · have hexpr : L ^ 2 * (2 * m / (L * a / z) ^ 3) - 3 / 2 * z ^ 3 * (4 * m / (3 * L)) =
        2 * m / L * z ^ 3 * (1 - a ^ 3) / a ^ 3 := by
      field_simp; ring
    have ha3 : 27 / 64 ≤ a ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3 / 4) ha 3
      norm_num at this; linarith
    have habs : |2 * m / L * z ^ 3 * (1 - a ^ 3)| = 2 * (|m| / L) * z ^ 3 * (1 - a ^ 3) := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hL, abs_of_nonneg h1a,
        abs_of_pos (pow_pos hz 3), abs_two]
      ring
    have hc : 0 ≤ |m| / L := by positivity
    have hz5 : z ^ 5 ≤ z ^ 4 := pow_le_pow_of_le_one hz.le hz1 (by norm_num)
    have hnum : 2 * (|m| / L) * z ^ 3 * (1 - a ^ 3) ≤ 3 / 2 * (|m| / L) * z ^ 4 := by
      have e1 : 2 * (|m| / L) * z ^ 3 * (1 - a ^ 3) ≤ 2 * (|m| / L) * z ^ 3 * (3 / 4 * z ^ 2) :=
        mul_le_mul_of_nonneg_left h1a' (by positivity)
      have e2 : 2 * (|m| / L) * z ^ 3 * (3 / 4 * z ^ 2) = 3 / 2 * (|m| / L) * z ^ 5 := by ring
      have e3 : 3 / 2 * (|m| / L) * z ^ 5 ≤ 3 / 2 * (|m| / L) * z ^ 4 :=
        mul_le_mul_of_nonneg_left hz5 (by positivity)
      linarith
    have hden : 3 / 2 * (|m| / L) * z ^ 4 ≤ 4 * |m| / L * z ^ 4 * a ^ 3 := by
      have e1 : 4 * |m| / L * z ^ 4 * (27 / 64) ≤ 4 * |m| / L * z ^ 4 * a ^ 3 :=
        mul_le_mul_of_nonneg_left ha3 (by positivity)
      have e2 : 4 * |m| / L * z ^ 4 * (27 / 64) = 27 / 16 * ((|m| / L) * z ^ 4) := by ring
      have e3 : 0 ≤ (|m| / L) * z ^ 4 := by positivity
      nlinarith
    rw [hexpr, abs_div, habs, abs_of_pos (pow_pos ha0 3), div_le_iff₀ (pow_pos ha0 3)]
    linarith

/-! ## 5. The equality case: the area radius is affine -/

/-- **`u_z - r_{i,z} = ϰ(v(S) - S v'(S) - v(0)) = ϰ∫₀^S t(-v'')`** (equality case of `thm:ads`). -/
theorem ibp_profile {v v' v'' : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hv : ∀ t ∈ Icc 0 S, HasDerivAt v (v' t) t) (hv' : ∀ t ∈ Icc 0 S, HasDerivAt v' (v'' t) t)
    (hc : ContinuousOn v'' (Icc 0 S)) :
    v S - S * v' S - v 0 = ∫ t in (0 : ℝ)..S, t * (-v'' t) := by
  have hu : uIcc 0 S = Icc 0 S := uIcc_of_le hS
  have hF : ∀ t ∈ uIcc 0 S, HasDerivAt (fun t => v t - t * v' t) (t * (-v'' t)) t :=
    fun t ht => by
      rw [hu] at ht
      refine ((hv t ht).sub ((hasDerivAt_id' t).mul (hv' t ht))).congr_deriv ?_
      ring
  have hint : IntervalIntegrable (fun t => t * (-v'' t)) volume 0 S :=
    (continuousOn_id.mul hc.neg).intervalIntegrable_of_Icc hS
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  ring

/-- A continuous nonpositive `v''` with `∫₀^S t(-v'') = 0` vanishes on `(0, S)`. -/
theorem vpp_eq_zero_of_integral {v'' : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hc : ContinuousOn v'' (Icc 0 S)) (hneg : ∀ t ∈ Icc 0 S, v'' t ≤ 0)
    (h0 : ∫ t in (0 : ℝ)..S, t * (-v'' t) = 0) : ∀ t ∈ Ioo 0 S, v'' t = 0 := by
  have hfc : ContinuousOn (fun t => t * (-v'' t)) (Icc 0 S) := continuousOn_id.mul hc.neg
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 S ∪ Ioc S 0)] fun t => t * (-v'' t) := by
    rw [Ioc_eq_empty (not_lt.2 hS.le), union_empty]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
    exact mul_nonneg ht.1.le (by linarith [hneg t (Ioc_subset_Icc_self ht)])
  have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn
    (hfc.intervalIntegrable_of_Icc hS.le)).1 h0
  rw [Ioc_eq_empty (not_lt.2 hS.le), union_empty] at hae
  have hae' : (fun t => t * (-v'' t)) =ᵐ[volume.restrict (Ioo 0 S)] (fun _ => (0 : ℝ)) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae
  have heq := Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo (hfc.mono Ioo_subset_Icc_self)
    continuousOn_const
  intro t ht
  have := heq ht
  simp only at this
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h ht.1.ne'
  · linarith

/-- **At equality the profile is affine on every compact interval** (proof of `thm:ads`): if
`v'' ≤ 0` is continuous on `[0, ∞)` and `∫₀^{S_k} t(-v'') → 0` along some `S_k → ∞`, then
`v'' = 0` on `(0, ∞)`. -/
theorem vpp_eq_zero_of_tendsto {v'' : ℝ → ℝ} (hc : ContinuousOn v'' (Ici 0))
    (hneg : ∀ t, 0 ≤ t → v'' t ≤ 0) {S : ℕ → ℝ} (hS : Tendsto S atTop atTop)
    (hlim : Tendsto (fun k => ∫ t in (0 : ℝ)..S k, t * (-v'' t)) atTop (𝓝 0)) :
    ∀ t, 0 < t → v'' t = 0 := by
  intro t ht
  set T := t + 1 with hT
  have hT0 : 0 < T := by linarith
  have hfc : ∀ b, 0 ≤ b → ContinuousOn (fun t => t * (-v'' t)) (Icc 0 b) := fun b _ =>
    continuousOn_id.mul (hc.mono Icc_subset_Ici_self).neg
  have hmono : ∀ᶠ k in atTop, ∫ s in (0 : ℝ)..T, s * (-v'' s) ≤
      ∫ s in (0 : ℝ)..S k, s * (-v'' s) := by
    filter_upwards [hS.eventually_ge_atTop T] with k hk
    refine intervalIntegral.integral_mono_interval le_rfl hT0.le hk ?_
      ((hfc (S k) (hT0.le.trans hk)).intervalIntegrable_of_Icc (hT0.le.trans hk))
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
    exact mul_nonneg hs.1.le (by linarith [hneg s hs.1.le])
  have hle : ∫ s in (0 : ℝ)..T, s * (-v'' s) ≤ 0 := ge_of_tendsto hlim hmono
  have hge : 0 ≤ ∫ s in (0 : ℝ)..T, s * (-v'' s) :=
    intervalIntegral.integral_nonneg hT0.le fun s hs => mul_nonneg hs.1 (by linarith [hneg s hs.1])
  have h0 : ∫ s in (0 : ℝ)..T, s * (-v'' s) = 0 := le_antisymm hle hge
  exact vpp_eq_zero_of_integral hT0 (hc.mono Icc_subset_Ici_self)
    (fun s hs => hneg s hs.1) h0 t ⟨ht, by linarith⟩

/-- **The affine profile.** If `v'' = 0` on `[0, S]` then `v(t) = v(0) + t v'(0)` there: the area
radius grows at unit rate in the normalized affine parameter, `r = s + a` (`eq:radial`). -/
theorem affine_of_vpp_zero {v v' : ℝ → ℝ} {S : ℝ}
    (hv : ∀ t ∈ Icc 0 S, HasDerivAt v (v' t) t) (hv' : ∀ t ∈ Icc 0 S, HasDerivAt v' 0 t) :
    ∀ t ∈ Icc 0 S, v t = v 0 + t * v' 0 := by
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc le_rfl ht.2
  have hconst : ∀ x ∈ Icc 0 t, v' x = v' 0 := by
    intro x hx
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := v') (f' := fun _ => (0 : ℝ))
      (a := 0) (b := x) (fun y hy => hv' y (hsub (by
        rw [uIcc_of_le hx.1] at hy; exact ⟨hy.1, le_trans hy.2 hx.2⟩)))
      intervalIntegrable_const
    simp at this
    linarith
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := v) (f' := v') (a := 0) (b := t)
    (fun y hy => hv y (hsub (by rwa [uIcc_of_le ht.1] at hy)))
    ((continuousOn_const (c := v' 0)).intervalIntegrable_of_Icc ht.1 |>.congr
      (fun y hy => (hconst y (Ioc_subset_Icc_self (by
        rw [uIoc_of_le ht.1] at hy; exact hy))).symm))
  rw [intervalIntegral.integral_congr (g := fun _ => v' 0) (fun y hy => hconst y (by
    rwa [uIcc_of_le ht.1] at hy))] at this
  simp at this
  linarith

end

end NullPenrose.Uniformization
