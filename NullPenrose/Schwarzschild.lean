module

public import Mathlib

/-!
# Layer 0: subcritical Schwarzschild ray calculus and photon-sphere delay

Comparison rays of the manuscript (`eq:ray`--`eq:delay`, `eq:crit`, `eq:crit3`).
For a horizon radius `a > 0` and an impact `0 ≤ d < d_c(a) = 3√3 a/2` the radial
speed is `D = √(1 - f d²/R²)` with `f = 1 - a/R`.  All functions of the comparison
are written as functions of the areal radius `R`; along a ray `R' = D(R)`.
-/

@[expose] public section

namespace NullPenrose.Schwarzschild

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral

/-- Dimensionless potential `f = 1 - a/R`. -/
def f (a R : ℝ) : ℝ := 1 - a / R

/-- Critical impact `d_c(a) = 3√3 a / 2`. -/
def dc (a : ℝ) : ℝ := 3 * Real.sqrt 3 / 2 * a

/-- Distance to criticality `Δ_c = 1 - d²/d_c²`. -/
def Δc (a d : ℝ) : ℝ := 1 - d ^ 2 / dc a ^ 2

/-- The square of the radial speed, `1 - f d²/R²`. -/
def Q (a d R : ℝ) : ℝ := 1 - f a R * d ^ 2 / R ^ 2

/-- Radial speed `D = √(1 - f d²/R²)`. -/
def D (a d R : ℝ) : ℝ := Real.sqrt (Q a d R)

/-- `g = R D`. -/
def g (a d R : ℝ) : ℝ := R * D a d R

/-- `k = a/R³`. -/
def k (a R : ℝ) : ℝ := a / R ^ 3

/-- `λ = 3 a d² / (2 R⁵)`. -/
def lam (a d R : ℝ) : ℝ := 3 * a * d ^ 2 / (2 * R ^ 5)

/-- `U = f λ - k (1 - k d²/2)` (`eq:id2`). -/
def U (a d R : ℝ) : ℝ := f a R * lam a d R - k a R * (1 - k a R * d ^ 2 / 2)

lemma dc_sq (a : ℝ) : dc a ^ 2 = 27 * a ^ 2 / 4 := by
  unfold dc
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h]

lemma Δc_eq (a d : ℝ) (ha : a ≠ 0) : Δc a d = 1 - 4 * d ^ 2 / (27 * a ^ 2) := by
  unfold Δc; rw [dc_sq]; field_simp

lemma dc_pos {a : ℝ} (ha : 0 < a) : 0 < dc a := by unfold dc; positivity

/-- Strict subcriticality is equivalent to `Δ_c > 0`. -/
lemma Δc_pos {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) : 0 < Δc a d := by
  unfold Δc
  have h1 : 0 < dc a := dc_pos ha
  have h2 : d ^ 2 < dc a ^ 2 := by nlinarith
  have : d ^ 2 / dc a ^ 2 < 1 := (div_lt_one (by positivity)).2 h2
  linarith

lemma Δc_le_one (a d : ℝ) : Δc a d ≤ 1 := by
  unfold Δc; have : 0 ≤ d ^ 2 / dc a ^ 2 := by positivity
  linarith

/-- `d² = (27/4) a² (1 - Δ_c)`. -/
lemma d_sq_eq (a d : ℝ) (ha : a ≠ 0) : d ^ 2 = 27 * a ^ 2 / 4 * (1 - Δc a d) := by
  rw [Δc_eq a d ha]; field_simp; ring

/-! ## The photon-sphere inequality -/

/-- `f(a,R)/R² ≤ 4/(27 a²)` for `R ≥ a`, with equality at `R = 3a/2`. -/
theorem photon_sphere {a R : ℝ} (ha : 0 < a) (hR : a ≤ R) :
    f a R / R ^ 2 ≤ 4 / (27 * a ^ 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  unfold f
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 - a / R) * R = R - a := by field_simp
  have e : (1 - a / R) * (27 * a ^ 2) = 27 * a ^ 2 * (R - a) / R := by
    field_simp
  rw [e, div_le_iff₀ hR0]
  nlinarith [sq_nonneg (2 * R - 3 * a), mul_pos ha hR0, sq_nonneg R, hR0.le,
    mul_nonneg (sq_nonneg (2 * R - 3 * a)) (by linarith : (0:ℝ) ≤ R + 3 * a)]

theorem photon_sphere_attained {a : ℝ} (ha : 0 < a) :
    f a (3 * a / 2) / (3 * a / 2) ^ 2 = 4 / (27 * a ^ 2) := by
  unfold f; field_simp; ring

lemma f_nonneg {a R : ℝ} (ha : 0 < a) (hR : a ≤ R) : 0 ≤ f a R := by
  unfold f
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have : a / R ≤ 1 := (div_le_one hR0).2 hR
  linarith

lemma f_lt_one {a R : ℝ} (ha : 0 < a) (hR : a ≤ R) : f a R < 1 := by
  unfold f; have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have : 0 < a / R := by positivity
  linarith

/-- Strict subcritical positivity: `1 - f d²/R² ≥ Δ_c > 0` along the whole ray. -/
theorem Q_ge_Δc {a d R : ℝ} (ha : 0 < a) (hR : a ≤ R) : Δc a d ≤ Q a d R := by
  have h := photon_sphere ha hR
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  rw [Δc_eq a d ha.ne']
  unfold Q
  have e1 : f a R * d ^ 2 / R ^ 2 = f a R / R ^ 2 * d ^ 2 := by ring
  have e2 : 4 * d ^ 2 / (27 * a ^ 2) = 4 / (27 * a ^ 2) * d ^ 2 := by ring
  rw [e1, e2]
  nlinarith [sq_nonneg d]

theorem subcritical_positivity {a d R : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a)
    (hR : a ≤ R) : 0 < Δc a d ∧ Δc a d ≤ 1 - f a R * d ^ 2 / R ^ 2 :=
  ⟨Δc_pos ha hd0 hd, Q_ge_Δc ha hR⟩

lemma Q_pos {a d R : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) (hR : a ≤ R) :
    0 < Q a d R := lt_of_lt_of_le (Δc_pos ha hd0 hd) (Q_ge_Δc ha hR)

lemma Q_le_one {a d R : ℝ} (ha : 0 < a) (hR : a ≤ R) : Q a d R ≤ 1 := by
  unfold Q
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have : 0 ≤ f a R * d ^ 2 / R ^ 2 := by
    have := f_nonneg ha hR; positivity
  linarith

lemma D_pos {a d R : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) (hR : a ≤ R) :
    0 < D a d R := Real.sqrt_pos.2 (Q_pos ha hd0 hd hR)

lemma D_le_one {a d R : ℝ} (ha : 0 < a) (hR : a ≤ R) : D a d R ≤ 1 := by
  unfold D; rw [Real.sqrt_le_one]; exact Q_le_one ha hR

lemma sqrt_Δc_le_D {a d R : ℝ} (ha : 0 < a) (hR : a ≤ R) :
    Real.sqrt (Δc a d) ≤ D a d R := Real.sqrt_le_sqrt (Q_ge_Δc ha hR)

lemma D_sq {a d R : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) (hR : a ≤ R) :
    D a d R ^ 2 = Q a d R := Real.sq_sqrt (Q_pos ha hd0 hd hR).le

/-- `Q = 1 - (1-Δ_c) p(R/a)` with `p(u) = 27(u-1)/(4u³)`. -/
lemma Q_eq_p {a d R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Q a d R = 1 - (1 - Δc a d) * (27 * a ^ 2 * (R - a) / (4 * R ^ 3)) := by
  unfold Q f
  rw [d_sq_eq a d ha.ne']
  field_simp

/-- Near the photon sphere `D² ≤ (2R/a - 3)² + Δ_c`. -/
lemma Q_le_quadratic {a d R : ℝ} (ha : 0 < a) (hR : a ≤ R) (hΔ : 0 ≤ Δc a d) :
    Q a d R ≤ (2 * R / a - 3) ^ 2 + Δc a d := by
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  rw [Q_eq_p ha hR0]
  set Δ := Δc a d
  set p := 27 * a ^ 2 * (R - a) / (4 * R ^ 3) with hp
  have hp0 : 0 ≤ p := by
    rw [hp]; apply div_nonneg
    · nlinarith
    · positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    nlinarith [sq_nonneg (2 * R - 3 * a), mul_nonneg (sq_nonneg (2 * R - 3 * a))
      (by linarith : (0:ℝ) ≤ R + 3 * a)]
  have key : 1 - p ≤ (2 * R / a - 3) ^ 2 := by
    have e : (2 * R / a - 3) = (2 * R - 3 * a) / a := by field_simp
    rw [e, div_pow, hp]
    rw [sub_le_iff_le_add, div_add_div _ _ (by positivity) (by positivity),
      le_div_iff₀ (by positivity)]
    have hRa : 0 ≤ R - a := by linarith
    nlinarith [sq_nonneg (2 * R - 3 * a), mul_nonneg (sq_nonneg (2 * R - 3 * a)) hRa,
      mul_nonneg (mul_nonneg (sq_nonneg (2 * R - 3 * a)) hRa) (sq_nonneg a),
      mul_nonneg (mul_nonneg (sq_nonneg (2 * R - 3 * a)) hRa) (mul_nonneg hR0.le ha.le),
      mul_nonneg (mul_nonneg (sq_nonneg (2 * R - 3 * a)) hRa) (sq_nonneg R),
      pow_pos ha 3, pow_pos hR0 3, mul_pos ha hR0]
  nlinarith [mul_le_mul_of_nonneg_left hp1 hΔ]

/-! ## Radial ODE identities along a comparison ray (`eq:id1`, `eq:id2`) -/

/-- A comparison ray on `[0, ∞)`: `R(s) ≥ a` and `R'(s) = D(R(s))` for `s ≥ 0`, with strictly
subcritical impact. -/
structure IsRay (a d : ℝ) (R : ℝ → ℝ) : Prop where
  ha : 0 < a
  hd0 : 0 ≤ d
  hd : d < dc a
  hge : ∀ s, 0 ≤ s → a ≤ R s
  hderiv : ∀ s, 0 ≤ s → HasDerivAt R (D a d (R s)) s

lemma hasDerivAt_Q (a d : ℝ) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (Q a d) (2 * d ^ 2 / R ^ 3 - 3 * a * d ^ 2 / R ^ 4) R := by
  have e : Q a d = fun R => 1 - d ^ 2 * R⁻¹ ^ 2 + a * d ^ 2 * R⁻¹ ^ 3 := by
    funext R; unfold Q f; by_cases h : R = 0
    · subst h; simp
    · field_simp; ring
  rw [e]
  have h1 := (hasDerivAt_inv hR)
  have h2 := ((h1.pow 2).const_mul (d ^ 2))
  have h3 := ((h1.pow 3).const_mul (a * d ^ 2))
  convert ((hasDerivAt_const R (1:ℝ)).sub h2).add h3 using 1
  simp only [inv_pow]; field_simp; ring

/-- Pointwise ray derivative of `D`. -/
lemma hasDerivAt_D_at {a d : ℝ} {R : ℝ → ℝ} {s : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a)
    (hge : a ≤ R s) (hderiv : HasDerivAt R (D a d (R s)) s) :
    HasDerivAt (fun t => D a d (R t))
      (d ^ 2 / R s ^ 3 - 3 * a * d ^ 2 / (2 * R s ^ 4)) s := by
  have hR : 0 < R s := lt_of_lt_of_le ha hge
  have hQ := Q_pos ha hd0 hd hge
  have hsq := Real.hasDerivAt_sqrt hQ.ne'
  have hc := hsq.comp s ((hasDerivAt_Q a d hR.ne').comp s hderiv)
  have hD := D_pos ha hd0 hd hge
  unfold D at hD ⊢
  convert hc using 1
  · funext t; rfl
  · have hne : Real.sqrt (Q a d (R s)) ≠ 0 := hD.ne'
    unfold D
    field_simp

/-- Pointwise `eq:id1`: `f' = k g`. -/
theorem hasDerivAt_f_at {a d : ℝ} {R : ℝ → ℝ} {s : ℝ} (ha : 0 < a) (hge : a ≤ R s)
    (hderiv : HasDerivAt R (D a d (R s)) s) :
    HasDerivAt (fun t => f a (R t)) (k a (R s) * g a d (R s)) s := by
  have hR : 0 < R s := lt_of_lt_of_le ha hge
  have h := (hderiv.inv hR.ne').const_mul a
  have e : (fun t => f a (R t)) = fun t => 1 - a * (R t)⁻¹ := by
    funext t; unfold f; ring
  rw [e]
  convert (hasDerivAt_const s (1:ℝ)).sub h using 1
  unfold k g; field_simp; ring

/-- Pointwise `eq:id1`: `g' = 1 - k d²/2`. -/
theorem hasDerivAt_g_at {a d : ℝ} {R : ℝ → ℝ} {s : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a)
    (hge : a ≤ R s) (hderiv : HasDerivAt R (D a d (R s)) s) :
    HasDerivAt (fun t => g a d (R t)) (1 - k a (R s) * d ^ 2 / 2) s := by
  have hR : 0 < R s := lt_of_lt_of_le ha hge
  have h := hderiv.mul (hasDerivAt_D_at ha hd0 hd hge hderiv)
  unfold g
  convert h using 1
  have : D a d (R s) * D a d (R s) = Q a d (R s) := by
    rw [← pow_two]; exact D_sq ha hd0 hd hge
  rw [this]; unfold Q f k; field_simp; ring

/-- Pointwise `eq:id1`: `(1 - k d²/2)' = λ g`. -/
theorem hasDerivAt_g'_at {a d : ℝ} {R : ℝ → ℝ} {s : ℝ} (ha : 0 < a) (hge : a ≤ R s)
    (hderiv : HasDerivAt R (D a d (R s)) s) :
    HasDerivAt (fun t => 1 - k a (R t) * d ^ 2 / 2) (lam a d (R s) * g a d (R s)) s := by
  have hR : 0 < R s := lt_of_lt_of_le ha hge
  have h := ((hderiv.pow 3).inv (pow_ne_zero 3 hR.ne')).const_mul (a * d ^ 2 / 2)
  have e : (fun t => 1 - k a (R t) * d ^ 2 / 2) =
      fun t => 1 - a * d ^ 2 / 2 * (R t ^ 3)⁻¹ := by
    funext t; unfold k; ring
  rw [e]
  convert (hasDerivAt_const s (1:ℝ)).sub h using 1
  unfold lam g; simp only [Pi.pow_apply]; field_simp; ring

/-- Pointwise `k' = -3 a D/R⁴`. -/
theorem hasDerivAt_k_at {a d : ℝ} {R : ℝ → ℝ} {s : ℝ} (ha : 0 < a) (hge : a ≤ R s)
    (hderiv : HasDerivAt R (D a d (R s)) s) :
    HasDerivAt (fun t => k a (R t)) (-3 * a * D a d (R s) / R s ^ 4) s := by
  have hR : 0 < R s := lt_of_lt_of_le ha hge
  have h := ((hderiv.pow 3).inv (pow_ne_zero 3 hR.ne')).const_mul a
  have e : (fun t => k a (R t)) = fun t => a * (R t ^ 3)⁻¹ := by
    funext t; unfold k; ring
  rw [e]
  convert h using 1
  simp only [Pi.pow_apply]; field_simp; ring

/-- Pointwise algebraic core of `eq:id2`: `(k' g + k g')/2 + (3/4) d² k² = U`. -/
theorem fpp_eq_at {a d : ℝ} {R : ℝ → ℝ} {s : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a)
    (hge : a ≤ R s) :
    (-3 * a * D a d (R s) / R s ^ 4 * g a d (R s) + k a (R s) * (1 - k a (R s) * d ^ 2 / 2)) / 2 +
      3 / 4 * d ^ 2 * k a (R s) ^ 2 = U a d (R s) := by
  have hR : 0 < R s := lt_of_lt_of_le ha hge
  have hD : D a d (R s) * D a d (R s) = Q a d (R s) := by
    rw [← pow_two]; exact D_sq ha hd0 hd hge
  unfold U g lam
  have e : -3 * a * D a d (R s) / R s ^ 4 * (R s * D a d (R s)) =
      -3 * a * (D a d (R s) * D a d (R s)) / R s ^ 3 := by
    field_simp
  rw [e, hD]
  unfold Q f k; field_simp; ring

/-- Pointwise `f'' = 2U - (3/2) d² k²`. -/
theorem hasDerivAt_f'_U_at {a d : ℝ} {R : ℝ → ℝ} {s : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d)
    (hd : d < dc a) (hge : a ≤ R s) (hderiv : HasDerivAt R (D a d (R s)) s) :
    HasDerivAt (fun t => k a (R t) * g a d (R t))
      (2 * U a d (R s) - 3 / 2 * d ^ 2 * k a (R s) ^ 2) s := by
  convert (hasDerivAt_k_at ha hge hderiv).mul (hasDerivAt_g_at ha hd0 hd hge hderiv) using 1
  linarith [fpp_eq_at ha hd0 hd hge]

namespace IsRay

variable {a d : ℝ} {R : ℝ → ℝ} (hr : IsRay a d R)
include hr

lemma R_pos {s : ℝ} (hs : 0 ≤ s) : 0 < R s := lt_of_lt_of_le hr.ha (hr.hge s hs)

lemma D_pos' {s : ℝ} (hs : 0 ≤ s) : 0 < D a d (R s) := D_pos hr.ha hr.hd0 hr.hd (hr.hge s hs)

/-- `D' = d²/R³ - 3 a d²/(2R⁴)` along the ray. -/
lemma hasDerivAt_D {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t => D a d (R t))
      (d ^ 2 / R s ^ 3 - 3 * a * d ^ 2 / (2 * R s ^ 4)) s :=
  hasDerivAt_D_at hr.ha hr.hd0 hr.hd (hr.hge s hs) (hr.hderiv s hs)

/-- `eq:id1`: `f' = k g`. -/
theorem hasDerivAt_f {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t => f a (R t)) (k a (R s) * g a d (R s)) s :=
  hasDerivAt_f_at hr.ha (hr.hge s hs) (hr.hderiv s hs)

/-- `eq:id1`: `g' = 1 - k d²/2`. -/
theorem hasDerivAt_g {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t => g a d (R t)) (1 - k a (R s) * d ^ 2 / 2) s :=
  hasDerivAt_g_at hr.ha hr.hd0 hr.hd (hr.hge s hs) (hr.hderiv s hs)

/-- `eq:id1`: `(1 - k d²/2)' = λ g`, i.e. `g'' = λ g`. -/
theorem hasDerivAt_g' {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t => 1 - k a (R t) * d ^ 2 / 2) (lam a d (R s) * g a d (R s)) s :=
  hasDerivAt_g'_at hr.ha (hr.hge s hs) (hr.hderiv s hs)

/-- `k' = -3 a D/R⁴` along the ray. -/
theorem hasDerivAt_k {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t => k a (R t)) (-3 * a * D a d (R s) / R s ^ 4) s :=
  hasDerivAt_k_at hr.ha (hr.hge s hs) (hr.hderiv s hs)

theorem deriv_g_eq {s : ℝ} (hs : 0 ≤ s) :
    _root_.deriv (fun t => g a d (R t)) s = 1 - k a (R s) * d ^ 2 / 2 :=
  (hr.hasDerivAt_g hs).deriv

theorem deriv_f_eq {s : ℝ} (hs : 0 ≤ s) :
    _root_.deriv (fun t => f a (R t)) s = k a (R s) * g a d (R s) :=
  (hr.hasDerivAt_f hs).deriv

/-- `eq:id1`: `g'' = λ g` on `(0, ∞)`. -/
theorem deriv2_g {s : ℝ} (hs : 0 < s) :
    _root_.deriv (_root_.deriv (fun t => g a d (R t))) s = lam a d (R s) * g a d (R s) := by
  have hev : _root_.deriv (fun t => g a d (R t)) =ᶠ[𝓝 s] fun t => 1 - k a (R t) * d ^ 2 / 2 := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact hr.deriv_g_eq ht.le
  exact ((hr.hasDerivAt_g' hs.le).congr_of_eventuallyEq hev).deriv

/-- `eq:id1`: `d² k' = -2 λ g`. -/
theorem d_sq_deriv_k {s : ℝ} (hs : 0 ≤ s) :
    d ^ 2 * _root_.deriv (fun t => k a (R t)) s = -2 * lam a d (R s) * g a d (R s) := by
  rw [(hr.hasDerivAt_k hs).deriv]
  have hR := hr.R_pos hs
  unfold lam g; field_simp

/-- `f'' = (k g)' = k' g + k g'`. -/
theorem hasDerivAt_f' {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t => k a (R t) * g a d (R t))
      (-3 * a * D a d (R s) / R s ^ 4 * g a d (R s) +
        k a (R s) * (1 - k a (R s) * d ^ 2 / 2)) s :=
  (hr.hasDerivAt_k hs).mul (hr.hasDerivAt_g hs)

/-- The algebraic core of `eq:id2`: `(k' g + k g')/2 + (3/4) d² k² = U`. -/
theorem fpp_eq {s : ℝ} (hs : 0 ≤ s) :
    (-3 * a * D a d (R s) / R s ^ 4 * g a d (R s) + k a (R s) * (1 - k a (R s) * d ^ 2 / 2)) / 2 +
      3 / 4 * d ^ 2 * k a (R s) ^ 2 = U a d (R s) :=
  fpp_eq_at hr.ha hr.hd0 hr.hd (hr.hge s hs)

/-- `f'' = 2U - (3/2) d² k²` along the ray. -/
theorem hasDerivAt_f'_U {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t => k a (R t) * g a d (R t))
      (2 * U a d (R s) - 3 / 2 * d ^ 2 * k a (R s) ^ 2) s :=
  hasDerivAt_f'_U_at hr.ha hr.hd0 hr.hd (hr.hge s hs) (hr.hderiv s hs)

/-- `eq:id2`: `f''/2 + (3/4) d² k² = U = f λ - k g'` on `(0, ∞)`. -/
theorem deriv2_f {s : ℝ} (hs : 0 < s) :
    _root_.deriv (_root_.deriv (fun t => f a (R t))) s / 2 + 3 / 4 * d ^ 2 * k a (R s) ^ 2 =
      U a d (R s) := by
  have hev : _root_.deriv (fun t => f a (R t)) =ᶠ[𝓝 s] fun t => k a (R t) * g a d (R t) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact hr.deriv_f_eq ht.le
  rw [((hr.hasDerivAt_f' hs.le).congr_of_eventuallyEq hev).deriv]
  exact hr.fpp_eq hs.le

/-- The ray is strictly increasing on `[0, ∞)`, hence `R(s) > a` for `s > 0` when `R 0 = a`. -/
theorem strictMono : StrictMonoOn R (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
  · exact fun s hs => (hr.hderiv s hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    rw [(hr.hderiv s hs.le).deriv]
    exact hr.D_pos' hs.le

end IsRay

/-! ## Improper integrals of inverse powers -/

lemma hasDerivAt_inv_pow_prim (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => -(1 / ((m:ℝ) + 1)) * (x ^ (m + 1))⁻¹) (1 / x ^ (m + 2)) x := by
  have h := ((hasDerivAt_pow (m + 1) x).inv (pow_ne_zero _ hx)).const_mul (-(1 / ((m:ℝ) + 1)))
  convert h using 1
  have hm : ((m:ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma tendsto_inv_pow_prim (m : ℕ) :
    Tendsto (fun x : ℝ => -(1 / ((m:ℝ) + 1)) * (x ^ (m + 1))⁻¹) atTop (𝓝 0) := by
  have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.succ_ne_zero m))).const_mul
    (-(1 / ((m:ℝ) + 1)))
  simpa using this

/-- `∫_a^∞ R^{-(m+2)} dR = 1/((m+1) a^{m+1})`, with integrability. -/
theorem integral_Ioi_inv_pow (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => 1 / x ^ (m + 2)) (Ioi a) ∧
      ∫ x in Ioi a, 1 / x ^ (m + 2) = 1 / (((m:ℝ) + 1) * a ^ (m + 1)) := by
  have hd : ∀ x ∈ Ici a, HasDerivAt (fun x : ℝ => -(1 / ((m:ℝ) + 1)) * (x ^ (m + 1))⁻¹)
      (1 / x ^ (m + 2)) x := fun x hx =>
    hasDerivAt_inv_pow_prim m (lt_of_lt_of_le ha hx).ne'
  have hpos : ∀ x ∈ Ioi a, (0:ℝ) ≤ 1 / x ^ (m + 2) := fun x hx => by
    have : 0 < x := lt_trans ha hx
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos (tendsto_inv_pow_prim m), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos (tendsto_inv_pow_prim m)]
  have : ((m:ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-! ## Subcritical parameters and the delay integrals (`eq:delay`) -/

/-- Strictly subcritical Schwarzschild comparison parameters. -/
structure Subcrit (a d : ℝ) : Prop where
  ha : 0 < a
  hd0 : 0 ≤ d
  hd : d < dc a

lemma IsRay.subcrit {a d : ℝ} {R : ℝ → ℝ} (hr : IsRay a d R) : Subcrit a d :=
  ⟨hr.ha, hr.hd0, hr.hd⟩

lemma continuousAt_Q' (a d : ℝ) {R : ℝ} (hR : R ≠ 0) : ContinuousAt (Q a d) R :=
  (hasDerivAt_Q a d hR).continuousAt

lemma continuousAt_D (a d : ℝ) {R : ℝ} (hR : R ≠ 0) : ContinuousAt (D a d) R :=
  Real.continuous_sqrt.continuousAt.comp (continuousAt_Q' a d hR)

lemma continuousAt_f (a : ℝ) {R : ℝ} (hR : R ≠ 0) : ContinuousAt (f a) R := by
  unfold f
  exact continuousAt_const.sub (continuousAt_const.div continuousAt_id hR)

/-- Travel time `s(R) = ∫_a^R dR/D` along the comparison ray. -/
def travel (a d R : ℝ) : ℝ := ∫ t in a..R, 1 / D a d t

/-- The intercept `c(a,d) = a - ∫_a^∞ (D⁻¹ - 1) dR` (`eq:delay`). -/
def intercept (a d : ℝ) : ℝ := a - ∫ R in Ioi a, (1 / D a d R - 1)

/-- The kernel density `f/(R² D³)` of `l`, in the areal variable. -/
def lDens (a d R : ℝ) : ℝ := f a R / (R ^ 2 * D a d R ^ 3)

/-- `l(R) = ∫_a^R f/(R²D³) dR = ∫_0^s f/g² dt`. -/
def lker (a d R : ℝ) : ℝ := ∫ t in a..R, lDens a d t

/-- `L(a,d) = ∫_a^∞ f/(R²D³) dR` (`eq:delay`). -/
def Lker (a d : ℝ) : ℝ := ∫ R in Ioi a, lDens a d R

/-- The trace kernel `K = k - d² k' l = k + 3 a d² D l / R⁴` in the areal variable. -/
def Kker (a d R : ℝ) : ℝ := k a R + 3 * a * d ^ 2 * D a d R * lker a d R / R ^ 4

/-- The normalized first moment `∫ K s ds/L = ∫_a^∞ K s dR/(D L)` of `eq:crit3`. -/
def momentK (a d : ℝ) : ℝ := ∫ R in Ioi a, Kker a d R * travel a d R / (D a d R * Lker a d)

/-- `K = k - d² k' l` with `k' = -3aD/R⁴` the `s`-derivative from `IsRay.hasDerivAt_k`. -/
lemma Kker_eq (a d R : ℝ) :
    Kker a d R = k a R - d ^ 2 * (-3 * a * D a d R / R ^ 4) * lker a d R := by
  unfold Kker; ring

namespace Subcrit

variable {a d : ℝ} (h : Subcrit a d)
include h

lemma Δpos : 0 < Δc a d := Δc_pos h.ha h.hd0 h.hd

lemma Dpos {R : ℝ} (hR : a ≤ R) : 0 < D a d R := D_pos h.ha h.hd0 h.hd hR

lemma continuousOn_invD : ContinuousOn (fun R => 1 / D a d R) (Ici a) := fun _R hR =>
  (continuousAt_const.div (continuousAt_D a d (lt_of_lt_of_le h.ha hR).ne')
    (h.Dpos hR).ne').continuousWithinAt

lemma continuousOn_lDens : ContinuousOn (lDens a d) (Ici a) := fun R hR => by
  have hR0 : R ≠ 0 := (lt_of_lt_of_le h.ha hR).ne'
  have hne : R ^ 2 * D a d R ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hR0) (pow_ne_zero _ (h.Dpos hR).ne')
  have hc : ContinuousAt (fun R => f a R / (R ^ 2 * D a d R ^ 3)) R :=
    (continuousAt_f a hR0).div ((continuousAt_id.pow 2).mul
      ((continuousAt_D a d hR0).pow 3)) hne
  exact hc.continuousWithinAt

lemma invD_ge_one {R : ℝ} (hR : a ≤ R) : 1 ≤ 1 / D a d R := by
  rw [le_div_iff₀ (h.Dpos hR), one_mul]; exact D_le_one h.ha hR

lemma invD_le {R : ℝ} (hR : a ≤ R) : 1 / D a d R ≤ 1 / Real.sqrt (Δc a d) :=
  one_div_le_one_div_of_le (Real.sqrt_pos.2 h.Δpos) (sqrt_Δc_le_D h.ha hR)

/-- `0 ≤ D⁻¹ - 1 ≤ d²/(√Δ_c R²)`. -/
lemma delay_bound {R : ℝ} (hR : a ≤ R) :
    0 ≤ 1 / D a d R - 1 ∧ 1 / D a d R - 1 ≤ d ^ 2 / Real.sqrt (Δc a d) * (1 / R ^ 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le h.ha hR
  have hD := h.Dpos hR
  have hD1 := D_le_one (d := d) h.ha hR
  have hsq := sqrt_Δc_le_D (d := d) h.ha hR
  have hsqp : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 h.Δpos
  refine ⟨by linarith [h.invD_ge_one hR], ?_⟩
  have hD2 := D_sq h.ha h.hd0 h.hd hR
  have hf0 := f_nonneg h.ha hR
  have hf1 := f_lt_one h.ha hR
  have h1 : 1 - D a d R ≤ d ^ 2 / R ^ 2 := by
    have : 1 - D a d R ≤ 1 - D a d R ^ 2 := by nlinarith
    have e : 1 - D a d R ^ 2 = f a R * d ^ 2 / R ^ 2 := by rw [hD2]; unfold Q; ring
    have : f a R * d ^ 2 / R ^ 2 ≤ d ^ 2 / R ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith [sq_nonneg d]
    linarith
  have e : 1 / D a d R - 1 = (1 - D a d R) / D a d R := by field_simp
  rw [e]
  calc (1 - D a d R) / D a d R ≤ (d ^ 2 / R ^ 2) / D a d R :=
        div_le_div_of_nonneg_right h1 hD.le
    _ ≤ (d ^ 2 / R ^ 2) / Real.sqrt (Δc a d) :=
        div_le_div_of_nonneg_left (by positivity) hsqp hsq
    _ = _ := by ring

lemma integrableOn_delay : IntegrableOn (fun R => 1 / D a d R - 1) (Ioi a) := by
  have hint := ((integral_Ioi_inv_pow 0 h.ha).1.const_mul (d ^ 2 / Real.sqrt (Δc a d)))
  refine hint.mono' ?_ ?_
  · exact ((h.continuousOn_invD.mono Ioi_subset_Ici_self).sub continuousOn_const)
      |>.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun R hR => ?_)
    have hb := h.delay_bound (le_of_lt hR)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    simpa using hb.2

/-- The intercept never exceeds the horizon radius: `c(a,d) ≤ a`. -/
theorem intercept_le : intercept a d ≤ a := by
  unfold intercept
  have : 0 ≤ ∫ R in Ioi a, (1 / D a d R - 1) :=
    setIntegral_nonneg measurableSet_Ioi (fun R hR => (h.delay_bound (le_of_lt hR)).1)
  linarith

/-- `a - c(a,d) ≤ d²/(√Δ_c a)`. -/
theorem delay_le : a - intercept a d ≤ d ^ 2 / (Real.sqrt (Δc a d) * a) := by
  unfold intercept
  have hint := (integral_Ioi_inv_pow 0 h.ha)
  have hle : ∫ R in Ioi a, (1 / D a d R - 1) ≤
      ∫ R in Ioi a, d ^ 2 / Real.sqrt (Δc a d) * (1 / R ^ (0 + 2)) :=
    setIntegral_mono_on h.integrableOn_delay (hint.1.const_mul _) measurableSet_Ioi
      (fun R hR => by simpa using (h.delay_bound (le_of_lt hR)).2)
  rw [MeasureTheory.integral_const_mul, hint.2] at hle
  have : d ^ 2 / Real.sqrt (Δc a d) * (1 / ((((0:ℕ):ℝ) + 1) * a ^ (0 + 1))) =
      d ^ 2 / (Real.sqrt (Δc a d) * a) := by
    push_cast; field_simp; ring
  linarith

/-- Quadratic control of the delay for small impact: `a - c ≤ 2 d²/a` when `d ≤ a`.
This rules out `a → ∞` in the a priori bounds. -/
theorem delay_quadratic (hda : d ≤ a) : a - intercept a d ≤ 2 * d ^ 2 / a := by
  have hΔ : 1 / 4 ≤ Δc a d := by
    rw [Δc_eq a d h.ha.ne']
    have : 4 * d ^ 2 / (27 * a ^ 2) ≤ 4 / 27 := by
      rw [div_le_iff₀ (by have := h.ha; positivity)]
      nlinarith [h.hd0, h.ha]
    linarith
  have hs : 1 / 2 ≤ Real.sqrt (Δc a d) := by
    rw [show (1:ℝ) / 2 = Real.sqrt (1 / 4) by
      rw [show (1:ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hΔ
  calc a - intercept a d ≤ d ^ 2 / (Real.sqrt (Δc a d) * a) := h.delay_le
    _ ≤ d ^ 2 / (1 / 2 * a) := by
        apply div_le_div_of_nonneg_left (sq_nonneg d) (by have := h.ha; positivity)
        exact mul_le_mul_of_nonneg_right hs h.ha.le
    _ = 2 * d ^ 2 / a := by field_simp

/-! ### Positivity and continuity on the whole half-line `R > 0` -/

lemma Q_pos_all {R : ℝ} (hR : 0 < R) : 0 < Q a d R := by
  rcases le_or_gt a R with hRa | hRa
  · exact Q_pos h.ha h.hd0 h.hd hRa
  · have hf : f a R < 0 := by
      unfold f; have : 1 < a / R := (one_lt_div hR).2 hRa
      linarith
    unfold Q
    have : f a R * d ^ 2 / R ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hf.le (sq_nonneg d))
        (sq_nonneg R)
    linarith

lemma D_pos_all {R : ℝ} (hR : 0 < R) : 0 < D a d R := Real.sqrt_pos.2 (h.Q_pos_all hR)

lemma continuousOn_invD' : ContinuousOn (fun R => 1 / D a d R) (Ioi 0) := fun _R hR =>
  (continuousAt_const.div (continuousAt_D a d (ne_of_gt hR))
    (h.D_pos_all hR).ne').continuousWithinAt

lemma continuousOn_lDens' : ContinuousOn (lDens a d) (Ioi 0) := fun R hR => by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hne : R ^ 2 * D a d R ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hR0) (pow_ne_zero _ (h.D_pos_all hR).ne')
  have hc : ContinuousAt (fun R => f a R / (R ^ 2 * D a d R ^ 3)) R :=
    (continuousAt_f a hR0).div ((continuousAt_id.pow 2).mul
      ((continuousAt_D a d hR0).pow 3)) hne
  exact hc.continuousWithinAt

lemma hasDerivAt_primitive_pos {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun R => ∫ t in a..R, φ t) (φ R) R := by
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    apply hφ.mono
    intro t ht
    exact lt_of_lt_of_le (lt_min h.ha hR) ht.1
  · exact hφ.stronglyMeasurableAtFilter isOpen_Ioi R hR
  · exact hφ.continuousAt (isOpen_Ioi.mem_nhds hR)

lemma hasDerivAt_primitive {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) {R : ℝ} (hR : a ≤ R) :
    HasDerivAt (fun R => ∫ t in a..R, φ t) (φ R) R :=
  h.hasDerivAt_primitive_pos hφ (lt_of_lt_of_le h.ha hR)

lemma continuousOn_primitive {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) :
    ContinuousOn (fun R => ∫ t in a..R, φ t) (Ici a) := fun _R hR =>
  (h.hasDerivAt_primitive hφ hR).continuousAt.continuousWithinAt

lemma intervalIntegrable_of {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) {R₁ R₂ : ℝ}
    (h₁ : a ≤ R₁) (h₂ : a ≤ R₂) : IntervalIntegrable φ volume R₁ R₂ := by
  apply ContinuousOn.intervalIntegrable
  apply hφ.mono
  intro t ht
  rcases le_total R₁ R₂ with h12 | h12
  · rw [uIcc_of_le h12] at ht; exact lt_of_lt_of_le h.ha (le_trans h₁ ht.1)
  · rw [uIcc_of_ge h12] at ht; exact lt_of_lt_of_le h.ha (le_trans h₂ ht.1)

/-- Primitives of densities nonnegative on `[a,∞)` are monotone. -/
lemma primitive_mono {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0))
    (hφ0 : ∀ t, a ≤ t → 0 ≤ φ t) {R₁ R₂ : ℝ} (h₁ : a ≤ R₁) (h12 : R₁ ≤ R₂) :
    ∫ t in a..R₁, φ t ≤ ∫ t in a..R₂, φ t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable_of hφ le_rfl h₁) (h.intervalIntegrable_of hφ h₁ (le_trans h₁ h12))]
  have : 0 ≤ ∫ t in R₁..R₂, φ t :=
    intervalIntegral.integral_nonneg h12 (fun t ht => hφ0 t (le_trans h₁ ht.1))
  linarith

/-! ### Travel time across the photon sphere (`eq:crit`) -/

lemma hasDerivAt_arsinh_prim {Δ : ℝ} (hΔ : 0 < Δ) (R : ℝ) :
    HasDerivAt (fun R => a / 2 * arsinh ((2 * R / a - 3) / Real.sqrt Δ))
      (1 / Real.sqrt ((2 * R / a - 3) ^ 2 + Δ)) R := by
  have ha := h.ha
  have hs : 0 < Real.sqrt Δ := Real.sqrt_pos.2 hΔ
  have hin : HasDerivAt (fun R => (2 * R / a - 3) / Real.sqrt Δ) (2 / a / Real.sqrt Δ) R := by
    have := ((((hasDerivAt_id R).const_mul 2).div_const a).sub_const 3).div_const (Real.sqrt Δ)
    convert this using 1 <;> simp
  have hc := ((Real.hasDerivAt_arsinh _).comp R hin).const_mul (a / 2)
  convert hc using 1
  · funext R; rfl
  set t := 2 * R / a - 3
  have key : Real.sqrt (t ^ 2 + Δ) = Real.sqrt Δ * Real.sqrt (1 + (t / Real.sqrt Δ) ^ 2) := by
    rw [← Real.sqrt_mul hΔ.le, div_pow, Real.sq_sqrt hΔ.le]
    congr 1; field_simp; ring
  have hp : 0 < Real.sqrt (1 + (t / Real.sqrt Δ) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [key]
  field_simp

omit h in
lemma arsinh_ge_log_two_mul {x : ℝ} (hx : 0 < x) : Real.log (2 * x) ≤ arsinh x := by
  unfold arsinh
  apply Real.log_le_log (by positivity)
  have : x ≤ Real.sqrt (1 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  linarith

/-- `s(2a) ≥ a · arsinh(1/√Δ_c)`: the travel time across the photon sphere. -/
theorem travel_two_ge : a * arsinh (1 / Real.sqrt (Δc a d)) ≤ travel a d (2 * a) := by
  have ha := h.ha
  have hΔ := h.Δpos
  have hs : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 hΔ
  have h2a : a ≤ 2 * a := by linarith
  have hG := fun R => h.hasDerivAt_arsinh_prim hΔ R
  have hcont : Continuous (fun R => 1 / Real.sqrt ((2 * R / a - 3) ^ 2 + Δc a d)) := by
    apply continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
    intro R; exact (Real.sqrt_pos.2 (by positivity)).ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun R _ => hG R)
    (hcont.intervalIntegrable a (2 * a))
  have hmono : ∫ R in a..(2 * a), 1 / Real.sqrt ((2 * R / a - 3) ^ 2 + Δc a d) ≤
      travel a d (2 * a) := by
    unfold travel
    apply intervalIntegral.integral_mono_on h2a (hcont.intervalIntegrable _ _)
      (h.intervalIntegrable_of h.continuousOn_invD' le_rfl h2a)
    intro R hR
    have hRa : a ≤ R := hR.1
    apply one_div_le_one_div_of_le (h.Dpos hRa)
    exact Real.sqrt_le_sqrt (Q_le_quadratic ha hRa hΔ.le)
  rw [hFTC] at hmono
  have e1 : (2 * (2 * a) / a - 3) = 1 := by field_simp; ring
  have e2 : (2 * a / a - 3) = -1 := by field_simp; ring
  simp only [e1, e2, neg_div, arsinh_neg] at hmono
  linarith

/-- `s(2a) ≥ (a/2) log(1/Δ_c)`: logarithmic divergence at the photon sphere. -/
theorem travel_two_log : a / 2 * Real.log (1 / Δc a d) ≤ travel a d (2 * a) := by
  have ha := h.ha
  have hΔ := h.Δpos
  have hs : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 hΔ
  have h1 := h.travel_two_ge
  have h2 := arsinh_ge_log_two_mul (one_div_pos.2 hs)
  have e : Real.log (2 * (1 / Real.sqrt (Δc a d))) = Real.log 2 + Real.log (1 / Δc a d) / 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), one_div, one_div, Real.log_inv,
      Real.log_inv, Real.log_sqrt hΔ.le]
    ring
  rw [e] at h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- The delay dominates the travel time across `[a,2a]`: `a - c ≥ s(2a) - a`. -/
theorem delay_ge_travel : travel a d (2 * a) - a ≤ a - intercept a d := by
  have ha := h.ha
  have h2a : a ≤ 2 * a := by linarith
  unfold intercept
  have hsplit := intervalIntegral.integral_interval_add_Ioi h.integrableOn_delay
    (h.integrableOn_delay.mono_set (Ioi_subset_Ioi h2a))
  have htail : 0 ≤ ∫ R in Ioi (2 * a), (1 / D a d R - 1) :=
    setIntegral_nonneg measurableSet_Ioi
      (fun R hR => (h.delay_bound (le_trans h2a (le_of_lt hR))).1)
  have hint : ∫ R in a..(2 * a), (1 / D a d R - 1) = travel a d (2 * a) - a := by
    unfold travel
    rw [intervalIntegral.integral_sub (h.intervalIntegrable_of h.continuousOn_invD' le_rfl h2a)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp; ring
  linarith

/-- `eq:crit` (lower half): `1 + (a-c)/a ≥ (1/2) log(1/Δ_c)`, so a bounded delay ratio keeps
the impact uniformly away from the photon sphere. -/
theorem delay_ratio_log : Real.log (1 / Δc a d) / 2 ≤ 1 + (a - intercept a d) / a := by
  have ha := h.ha
  have h1 := h.travel_two_log
  have h2 := h.delay_ge_travel
  have : (travel a d (2 * a) - a) / a ≤ (a - intercept a d) / a :=
    div_le_div_of_nonneg_right h2 ha.le
  have e : (travel a d (2 * a) - a) / a = travel a d (2 * a) / a - 1 := by field_simp
  have h3 : Real.log (1 / Δc a d) / 2 ≤ travel a d (2 * a) / a := by
    rw [le_div_iff₀ ha]; linarith
  linarith

/-! ### The kernel `L = ∫ f/(R²D³)` (`eq:crit`) -/

lemma lDens_nonneg {R : ℝ} (hR : a ≤ R) : 0 ≤ lDens a d R := by
  unfold lDens
  have := f_nonneg h.ha hR; have := h.Dpos hR; positivity

lemma lDens_le {R : ℝ} (hR : a ≤ R) :
    lDens a d R ≤ 1 / Real.sqrt (Δc a d) ^ 3 * (1 / R ^ 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le h.ha hR
  have hs : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 h.Δpos
  have hD := sqrt_Δc_le_D (d := d) h.ha hR
  have hf0 := f_nonneg h.ha hR
  have hf1 := (f_lt_one h.ha hR).le
  unfold lDens
  rw [div_le_iff₀ (by have := h.Dpos hR; positivity)]
  have h3 : Real.sqrt (Δc a d) ^ 3 ≤ D a d R ^ 3 := pow_le_pow_left₀ hs.le hD 3
  have e : 1 / Real.sqrt (Δc a d) ^ 3 * (1 / R ^ 2) * (R ^ 2 * D a d R ^ 3) =
      D a d R ^ 3 / Real.sqrt (Δc a d) ^ 3 := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [pow_pos hs 3]

lemma integrableOn_lDens : IntegrableOn (lDens a d) (Ioi a) := by
  have hint := ((integral_Ioi_inv_pow 0 h.ha).1.const_mul (1 / Real.sqrt (Δc a d) ^ 3))
  refine hint.mono' ?_ ?_
  · exact (h.continuousOn_lDens.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun R hR => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h.lDens_nonneg (le_of_lt hR))]
    simpa using h.lDens_le (le_of_lt hR)

/-- `L ≤ 1/(Δ_c^{3/2} a)`. -/
theorem Lker_le : Lker a d ≤ 1 / (Real.sqrt (Δc a d) ^ 3 * a) := by
  have hint := integral_Ioi_inv_pow 0 h.ha
  have hle : Lker a d ≤ ∫ R in Ioi a, 1 / Real.sqrt (Δc a d) ^ 3 * (1 / R ^ (0 + 2)) :=
    setIntegral_mono_on h.integrableOn_lDens (hint.1.const_mul _) measurableSet_Ioi
      (fun R hR => by simpa using h.lDens_le (le_of_lt hR))
  rw [MeasureTheory.integral_const_mul, hint.2] at hle
  have hs : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 h.Δpos
  calc Lker a d ≤ _ := hle
    _ = 1 / (Real.sqrt (Δc a d) ^ 3 * a) := by push_cast; field_simp; ring

/-- `L ≥ 1/(2a) > 0`. -/
theorem Lker_ge : 1 / (2 * a) ≤ Lker a d := by
  have ha := h.ha
  have h0 := integral_Ioi_inv_pow 0 ha
  have h1 := integral_Ioi_inv_pow 1 ha
  have hint : IntegrableOn (fun R : ℝ => 1 / R ^ (0 + 2) - a * (1 / R ^ (1 + 2))) (Ioi a) :=
    h0.1.sub (h1.1.const_mul a)
  have hle : ∫ R in Ioi a, (1 / R ^ (0 + 2) - a * (1 / R ^ (1 + 2))) ≤ Lker a d := by
    apply setIntegral_mono_on hint h.integrableOn_lDens measurableSet_Ioi
    intro R hR
    have hRa : a ≤ R := le_of_lt hR
    have hR0 : 0 < R := lt_trans ha hR
    have hD := h.Dpos hRa
    have hD1 := D_le_one (d := d) ha hRa
    have hf0 := f_nonneg ha hRa
    have e : 1 / R ^ (0 + 2) - a * (1 / R ^ (1 + 2)) = f a R / R ^ 2 := by
      unfold f; field_simp; ring
    rw [e]; unfold lDens
    apply div_le_div_of_nonneg_left hf0 (by positivity)
    have : D a d R ^ 3 ≤ 1 := pow_le_one₀ hD.le hD1
    nlinarith [sq_nonneg R, pow_pos hR0 2]
  rw [integral_sub h0.1 (h1.1.const_mul a), MeasureTheory.integral_const_mul, h0.2, h1.2]
    at hle
  have e : 1 / ((((0:ℕ):ℝ) + 1) * a ^ (0 + 1)) - a * (1 / ((((1:ℕ):ℝ) + 1) * a ^ (1 + 1))) =
      1 / (2 * a) := by push_cast; field_simp; ring
  linarith

lemma Lker_pos : 0 < Lker a d :=
  lt_of_lt_of_le (by have := h.ha; positivity) h.Lker_ge

lemma lker_nonneg {R : ℝ} (hR : a ≤ R) : 0 ≤ lker a d R :=
  intervalIntegral.integral_nonneg hR (fun _t ht => h.lDens_nonneg ht.1)

lemma lker_le_Lker {R : ℝ} (hR : a ≤ R) : lker a d R ≤ Lker a d := by
  have hsplit := intervalIntegral.integral_interval_add_Ioi h.integrableOn_lDens
    (h.integrableOn_lDens.mono_set (Ioi_subset_Ioi hR))
  have : 0 ≤ ∫ t in Ioi R, lDens a d t :=
    setIntegral_nonneg measurableSet_Ioi (fun t ht => h.lDens_nonneg (le_trans hR (le_of_lt ht)))
  unfold lker Lker; linarith

lemma lker_mono {R₁ R₂ : ℝ} (h₁ : a ≤ R₁) (h12 : R₁ ≤ R₂) : lker a d R₁ ≤ lker a d R₂ :=
  h.primitive_mono h.continuousOn_lDens' (fun _ ht => h.lDens_nonneg ht) h₁ h12

/-- Beyond `2a` the radial speed is bounded below: `D ≥ 1/3`. -/
lemma D_ge_third {R : ℝ} (hR : 2 * a ≤ R) : 1 / 3 ≤ D a d R := by
  have ha := h.ha
  have hR0 : 0 < R := by linarith
  have hQ : 1 / 9 ≤ Q a d R := by
    rw [Q_eq_p ha hR0]
    have hΔ0 := h.Δpos.le
    have hΔ1 := Δc_le_one a d
    have hp0 : 0 ≤ 27 * a ^ 2 * (R - a) / (4 * R ^ 3) := by
      apply div_nonneg _ (by positivity); nlinarith
    have hp : 27 * a ^ 2 * (R - a) / (4 * R ^ 3) ≤ 27 / 32 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ R - 2 * a)
        (by nlinarith : (0:ℝ) ≤ R ^ 2 + 2 * a * R - 4 * a ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : (0:ℝ) ≤ 1 - Δc a d)]
  unfold D
  rw [show (1:ℝ) / 3 = Real.sqrt (1 / 9) by
    rw [show (1:ℝ) / 9 = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt hQ

/-- The tail of `L` beyond `2a` is bounded in unit scale: `∫_{2a}^∞ f/(R²D³) ≤ 27/(2a)`. -/
lemma tail_le : ∫ R in Ioi (2 * a), lDens a d R ≤ 27 / (2 * a) := by
  have ha := h.ha
  have h2a : 0 < 2 * a := by linarith
  have hint := integral_Ioi_inv_pow 0 h2a
  have hle : ∫ R in Ioi (2 * a), lDens a d R ≤ ∫ R in Ioi (2 * a), 27 * (1 / R ^ (0 + 2)) := by
    apply setIntegral_mono_on (h.integrableOn_lDens.mono_set (Ioi_subset_Ioi (by linarith)))
      (hint.1.const_mul _) measurableSet_Ioi
    intro R hR
    have hR2 : 2 * a ≤ R := le_of_lt hR
    have hRa : a ≤ R := by linarith
    have hR0 : 0 < R := by linarith
    have hD := h.D_ge_third hR2
    have hf0 := f_nonneg ha hRa
    have hf1 := (f_lt_one ha hRa).le
    unfold lDens
    rw [div_le_iff₀ (by have := h.Dpos hRa; positivity)]
    have h3 : (1 / 3) ^ 3 ≤ D a d R ^ 3 := pow_le_pow_left₀ (by norm_num) hD 3
    have e : 27 * (1 / R ^ (0 + 2)) * (R ^ 2 * D a d R ^ 3) = 27 * D a d R ^ 3 := by
      field_simp
    rw [e]; nlinarith
  rw [MeasureTheory.integral_const_mul, hint.2] at hle
  calc _ ≤ _ := hle
    _ = 27 / (2 * a) := by push_cast; field_simp; ring

lemma hasDerivAt_cube_prim {Δ : ℝ} (hΔ : 0 < Δ) (R : ℝ) :
    HasDerivAt (fun R => a / (2 * Δ) * ((2 * R / a - 3) / Real.sqrt ((2 * R / a - 3) ^ 2 + Δ)))
      (1 / Real.sqrt ((2 * R / a - 3) ^ 2 + Δ) ^ 3) R := by
  have ha := h.ha
  have ht : HasDerivAt (fun R => 2 * R / a - 3) (2 / a) R := by
    have := (((hasDerivAt_id R).const_mul 2).div_const a).sub_const 3
    convert this using 1 <;> simp
  set t := 2 * R / a - 3 with htdef
  have hpos : 0 < t ^ 2 + Δ := by positivity
  have hS : HasDerivAt (fun R => Real.sqrt ((2 * R / a - 3) ^ 2 + Δ))
      (1 / (2 * Real.sqrt (t ^ 2 + Δ)) * (2 * t * (2 / a))) R := by
    have hin : HasDerivAt (fun R => (2 * R / a - 3) ^ 2 + Δ) (2 * t * (2 / a)) R := by
      have := (ht.pow 2).add_const Δ
      convert this using 1; simp [htdef]
    exact (Real.hasDerivAt_sqrt hpos.ne').comp R hin
  have hSne : Real.sqrt (t ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hc := (ht.div hS hSne).const_mul (a / (2 * Δ))
  convert hc using 1
  have hsq : Real.sqrt (t ^ 2 + Δ) ^ 2 = t ^ 2 + Δ := Real.sq_sqrt hpos.le
  simp only [← htdef]
  generalize Real.sqrt (t ^ 2 + Δ) = S at hsq hSne ⊢
  have hΔ' : Δ = S ^ 2 - t ^ 2 := by linarith
  have hne : S ^ 2 - t ^ 2 ≠ 0 := by rw [← hΔ']; exact hΔ.ne'
  rw [hΔ']
  field_simp

/-- `l(2a) ≥ 8/(343 a Δ_c)` near criticality: the photon-sphere divergence of `L`. -/
theorem lker_two_ge (hΔ : Δc a d ≤ 3 / 4) : 8 / (343 * a * Δc a d) ≤ lker a d (2 * a) := by
  have ha := h.ha
  have hΔp := h.Δpos
  set Δ := Δc a d with hΔdef
  have hcont : Continuous (fun R => 1 / Real.sqrt ((2 * R / a - 3) ^ 2 + Δ) ^ 3) := by
    apply continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
    intro R; exact (pow_pos (Real.sqrt_pos.2 (by positivity)) 3).ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun R _ => h.hasDerivAt_cube_prim hΔp R) (hcont.intervalIntegrable (5 * a / 4) (7 * a / 4))
  have hsub : ∫ R in (5 * a / 4)..(7 * a / 4), lDens a d R ≤ lker a d (2 * a) := by
    unfold lker
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => h.lDens_nonneg
        (le_of_lt ht.1))
    · exact h.intervalIntegrable_of h.continuousOn_lDens' le_rfl (by linarith)
  have hlow : ∫ R in (5 * a / 4)..(7 * a / 4),
      16 / (343 * a ^ 2) * (1 / Real.sqrt ((2 * R / a - 3) ^ 2 + Δ) ^ 3) ≤
      ∫ R in (5 * a / 4)..(7 * a / 4), lDens a d R := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((hcont.intervalIntegrable _ _).const_mul _)
      (h.intervalIntegrable_of h.continuousOn_lDens' (by linarith) (by linarith))
    intro R hR
    have hRa : a ≤ R := by linarith [hR.1]
    have hR0 : 0 < R := by linarith
    have hD := h.Dpos hRa
    have hS : D a d R ≤ Real.sqrt ((2 * R / a - 3) ^ 2 + Δ) :=
      Real.sqrt_le_sqrt (Q_le_quadratic ha hRa hΔp.le)
    have hS3 : D a d R ^ 3 ≤ Real.sqrt ((2 * R / a - 3) ^ 2 + Δ) ^ 3 :=
      pow_le_pow_left₀ hD.le hS 3
    have hfR : 16 / (343 * a ^ 2) ≤ f a R / R ^ 2 := by
      unfold f
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h7 : R ^ 3 ≤ (7 * a / 4) ^ 3 := pow_le_pow_left₀ hR0.le hR.2 3
      have e : (1 - a / R) * (343 * a ^ 2) = 343 * a ^ 2 * (R - a) / R := by field_simp
      rw [e, le_div_iff₀ hR0]
      nlinarith [hR.1, pow_pos ha 2, pow_pos ha 3]
    have hf0 := f_nonneg ha hRa
    unfold lDens
    rw [show f a R / (R ^ 2 * D a d R ^ 3) = f a R / R ^ 2 * (1 / D a d R ^ 3) by
      field_simp]
    apply mul_le_mul hfR (one_div_le_one_div_of_le (by positivity) hS3) (by positivity)
      (by positivity)
  rw [intervalIntegral.integral_const_mul, hFTC] at hlow
  have e1 : 2 * (7 * a / 4) / a - 3 = 1 / 2 := by field_simp; ring
  have e2 : 2 * (5 * a / 4) / a - 3 = -(1 / 2) := by field_simp; ring
  rw [e1, e2] at hlow
  have hS0 : Real.sqrt ((-(1 / 2:ℝ)) ^ 2 + Δ) = Real.sqrt ((1 / 2:ℝ) ^ 2 + Δ) := by
    congr 1; ring
  rw [hS0] at hlow
  set S := Real.sqrt ((1 / 2:ℝ) ^ 2 + Δ) with hSdef
  have hSp : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS1 : S ≤ 1 := by
    rw [hSdef, Real.sqrt_le_one]; nlinarith
  have hval : 16 / (343 * a ^ 2) * (a / (2 * Δ) * (1 / 2 / S) - a / (2 * Δ) * (-(1 / 2) / S)) =
      8 / (343 * a * Δ) / S := by field_simp; ring
  rw [hval] at hlow
  have : 8 / (343 * a * Δ) ≤ 8 / (343 * a * Δ) / S := by
    rw [le_div_iff₀ hSp]; nlinarith [show 0 < 8 / (343 * a * Δ) by positivity]
  linarith

/-- `eq:crit`: `L ≳ 1/(aΔ_c)` near the photon sphere. -/
theorem Lker_ge_crit (hΔ : Δc a d ≤ 3 / 4) : 8 / (343 * a * Δc a d) ≤ Lker a d :=
  le_trans (h.lker_two_ge hΔ) (h.lker_le_Lker (by linarith [h.ha]))

/-- Near criticality the mass of `L` sits below `2a`: `L ≤ 2 l(2a)`. -/
theorem Lker_le_two_lker (hΔ : Δc a d ≤ 1 / 1000) : Lker a d ≤ 2 * lker a d (2 * a) := by
  have ha := h.ha
  have hΔp := h.Δpos
  have hsplit := intervalIntegral.integral_interval_add_Ioi h.integrableOn_lDens
    (h.integrableOn_lDens.mono_set (Ioi_subset_Ioi (by linarith : a ≤ 2 * a)))
  have htail := h.tail_le
  have hl := h.lker_two_ge (by linarith)
  have : 27 / (2 * a) ≤ 8 / (343 * a * Δc a d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold Lker lker at *
  linarith

/-! ### The normalized trace-kernel moment (`eq:crit3`) -/

lemma travel_nonneg {R : ℝ} (hR : a ≤ R) : 0 ≤ travel a d R :=
  intervalIntegral.integral_nonneg hR (fun t ht => by
    have := h.Dpos ht.1; positivity)

lemma travel_mono {R₁ R₂ : ℝ} (h₁ : a ≤ R₁) (h12 : R₁ ≤ R₂) :
    travel a d R₁ ≤ travel a d R₂ :=
  h.primitive_mono h.continuousOn_invD' (fun _ ht => by have := h.Dpos ht; positivity) h₁ h12

lemma travel_le {R : ℝ} (hR : a ≤ R) : travel a d R ≤ R / Real.sqrt (Δc a d) := by
  have hs : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 h.Δpos
  have hle : travel a d R ≤ ∫ t in a..R, 1 / Real.sqrt (Δc a d) :=
    intervalIntegral.integral_mono_on hR (h.intervalIntegrable_of h.continuousOn_invD' le_rfl hR)
      intervalIntegrable_const (fun t ht => h.invD_le ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  calc travel a d R ≤ _ := hle
    _ ≤ R / Real.sqrt (Δc a d) := by
      rw [← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith [h.ha]) hs.le

lemma Kker_nonneg {R : ℝ} (hR : a ≤ R) : 0 ≤ Kker a d R := by
  unfold Kker k
  have hR0 : 0 < R := lt_of_lt_of_le h.ha hR
  have := h.Dpos hR; have := h.lker_nonneg hR; have := h.ha
  positivity

/-- The integrand of the normalized moment. -/
def momentDens (a d R : ℝ) : ℝ := Kker a d R * travel a d R / (D a d R * Lker a d)

lemma momentDens_nonneg {R : ℝ} (hR : a ≤ R) : 0 ≤ momentDens a d R := by
  unfold momentDens
  have := h.Kker_nonneg hR; have := h.travel_nonneg hR; have := h.Dpos hR
  have := h.Lker_pos
  positivity

lemma momentDens_le {R : ℝ} (hR : a ≤ R) :
    momentDens a d R ≤ (a + 3 * d ^ 2 * Lker a d) / (Δc a d * Lker a d) * (1 / R ^ 2) := by
  have ha := h.ha
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have hs : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 h.Δpos
  have hL := h.Lker_pos
  have hK : Kker a d R ≤ (a + 3 * d ^ 2 * Lker a d) / R ^ 3 := by
    unfold Kker k
    have hD1 := D_le_one (d := d) ha hR
    have hD0 := h.Dpos hR
    have hl0 := h.lker_nonneg hR
    have hlL := h.lker_le_Lker hR
    have h1 : 3 * a * d ^ 2 * D a d R * lker a d R / R ^ 4 ≤ 3 * d ^ 2 * Lker a d / R ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : D a d R * lker a d R ≤ Lker a d := by nlinarith
      have h4 : a * R ^ 3 ≤ R ^ 4 := by nlinarith [pow_pos hR0 3]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 3 * a * d ^ 2 * R ^ 3),
        mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 3 * d ^ 2 * Lker a d),
        sq_nonneg d]
    calc a / R ^ 3 + 3 * a * d ^ 2 * D a d R * lker a d R / R ^ 4
        ≤ a / R ^ 3 + 3 * d ^ 2 * Lker a d / R ^ 3 := by linarith
      _ = (a + 3 * d ^ 2 * Lker a d) / R ^ 3 := by ring
  have hT := h.travel_le hR
  have hD := h.invD_le hR
  have hK0 := h.Kker_nonneg hR
  have hT0 := h.travel_nonneg hR
  unfold momentDens
  calc Kker a d R * travel a d R / (D a d R * Lker a d)
      = Kker a d R * travel a d R * (1 / D a d R) * (1 / Lker a d) := by
        have := h.Dpos hR; field_simp
    _ ≤ (a + 3 * d ^ 2 * Lker a d) / R ^ 3 * (R / Real.sqrt (Δc a d)) *
          (1 / Real.sqrt (Δc a d)) * (1 / Lker a d) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul (mul_le_mul hK hT hT0 (by positivity)) hD (by
          have := h.Dpos hR; positivity) (by positivity)
    _ = (a + 3 * d ^ 2 * Lker a d) / (Real.sqrt (Δc a d) ^ 2 * Lker a d) * (1 / R ^ 2) := by
        field_simp
    _ = (a + 3 * d ^ 2 * Lker a d) / (Δc a d * Lker a d) * (1 / R ^ 2) := by
        rw [Real.sq_sqrt h.Δpos.le]

lemma continuousOn_momentDens : ContinuousOn (momentDens a d) (Ioi a) := by
  intro R hR
  have hRa : a ≤ R := le_of_lt hR
  have hR0 : 0 < R := lt_of_lt_of_le h.ha hRa
  have hl := (h.hasDerivAt_primitive h.continuousOn_lDens' hRa).continuousAt
  have ht := (h.hasDerivAt_primitive h.continuousOn_invD' hRa).continuousAt
  have hD := continuousAt_D a d hR0.ne'
  have hc : ContinuousAt (momentDens a d) R := by
    unfold momentDens Kker k
    apply ContinuousAt.div _ (hD.mul continuousAt_const)
      (mul_ne_zero (h.Dpos hRa).ne' h.Lker_pos.ne')
    apply ContinuousAt.mul _ ht
    apply (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero _ hR0.ne')).add
    exact (((continuousAt_const.mul hD).mul hl).div (continuousAt_id.pow 4)
      (pow_ne_zero _ hR0.ne'))
  exact hc.continuousWithinAt

lemma integrableOn_momentDens : IntegrableOn (momentDens a d) (Ioi a) := by
  have hint := ((integral_Ioi_inv_pow 0 h.ha).1.const_mul
    ((a + 3 * d ^ 2 * Lker a d) / (Δc a d * Lker a d)))
  refine hint.mono' ?_ ?_
  · exact h.continuousOn_momentDens.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun R hR => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h.momentDens_nonneg (le_of_lt hR))]
    simpa using h.momentDens_le (le_of_lt hR)

/-- `eq:crit3`: near the photon sphere the normalized trace-kernel first moment diverges
logarithmically, `∫_a^∞ K s dR/(D L) ≥ (a/32) log(1/Δ_c)` for `0 < Δ_c ≤ 1/1000`. -/
theorem momentK_ge (hΔ : Δc a d ≤ 1 / 1000) :
    a / 32 * Real.log (1 / Δc a d) ≤ momentK a d := by
  have ha := h.ha
  have hΔp := h.Δpos
  have hL := h.Lker_pos
  have h2a : a ≤ 2 * a := by linarith
  set l2 := lker a d (2 * a)
  set s2 := travel a d (2 * a)
  set L := Lker a d
  have hl2 : 0 < l2 := lt_of_lt_of_le (by positivity) (h.lker_two_ge (by linarith))
  have hs2 := h.travel_two_log
  set c0 := 3 * a * d ^ 2 * l2 * s2 / ((3 * a) ^ 4 * L) with hc0
  have hsub : ∫ R in (2 * a)..(3 * a), momentDens a d R ≤ momentK a d := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    unfold momentK
    exact setIntegral_mono_set h.integrableOn_momentDens
      (ae_restrict_of_forall_mem measurableSet_Ioi
        (fun R hR => h.momentDens_nonneg (le_of_lt hR)))
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h2a)).eventuallySubset
  have hlow : ∫ R in (2 * a)..(3 * a), c0 ≤ ∫ R in (2 * a)..(3 * a), momentDens a d R := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact h.integrableOn_momentDens.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h2a))
    intro R hR
    have hR2 : 2 * a ≤ R := hR.1
    have hRa : a ≤ R := by linarith
    have hR0 : 0 < R := by linarith
    have hD := h.Dpos hRa
    have hlR := h.lker_mono h2a hR2
    have hsR := h.travel_mono h2a hR2
    have hs20 := h.travel_nonneg h2a
    have hR4 : R ^ 4 ≤ (3 * a) ^ 4 := pow_le_pow_left₀ hR0.le hR.2 4
    have hK : 3 * a * d ^ 2 * D a d R * lker a d R / R ^ 4 ≤ Kker a d R := by
      unfold Kker k; have : 0 ≤ a / R ^ 3 := by positivity
      linarith
    unfold momentDens
    calc c0 = 3 * a * d ^ 2 * l2 * s2 / ((3 * a) ^ 4 * L) := rfl
      _ ≤ 3 * a * d ^ 2 * lker a d R * travel a d R / (R ^ 4 * L) := by
          have hlR0 := h.lker_nonneg hRa
          have hsR0 := h.travel_nonneg hRa
          apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
          have : 0 ≤ 3 * a * d ^ 2 := by positivity
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlR this) hsR hs20 (by
            have := h.lker_nonneg hRa; positivity)
      _ = (3 * a * d ^ 2 * D a d R * lker a d R / R ^ 4) * travel a d R / (D a d R * L) := by
          field_simp
      _ ≤ Kker a d R * travel a d R / (D a d R * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hK (h.travel_nonneg hRa)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have hLl : L ≤ 2 * l2 := h.Lker_le_two_lker hΔ
  have hd2 : d ^ 2 = 27 * a ^ 2 / 4 * (1 - Δc a d) := d_sq_eq a d ha.ne'
  have hval : (3 * a - 2 * a) * c0 = d ^ 2 * l2 * s2 / (27 * a ^ 2 * L) := by
    rw [hc0]; field_simp; ring
  have hc0' : s2 / 16 ≤ (3 * a - 2 * a) * c0 := by
    rw [hval, hd2, le_div_iff₀ (by positivity)]
    have hs0 : 0 ≤ s2 := h.travel_nonneg h2a
    nlinarith [mul_le_mul_of_nonneg_left hLl (by positivity : (0:ℝ) ≤ s2 * a ^ 2),
      mul_nonneg (mul_nonneg hs0 hl2.le) (sq_nonneg a)]
  have : a / 32 * Real.log (1 / Δc a d) ≤ s2 / 16 := by linarith
  linarith

/-- The moment diverges above any bound as `Δ_c ↓ 0`. -/
theorem momentK_unbounded (B : ℝ) (hΔ : Δc a d ≤ min (1 / 1000) (Real.exp (-(32 * B / a)))) :
    B ≤ momentK a d := by
  have ha := h.ha
  have hΔp := h.Δpos
  have h1 := h.momentK_ge (le_trans hΔ (min_le_left _ _))
  have h2 : Δc a d ≤ Real.exp (-(32 * B / a)) := le_trans hΔ (min_le_right _ _)
  have hlog : 32 * B / a ≤ Real.log (1 / Δc a d) := by
    rw [one_div, Real.log_inv, le_neg]
    have := Real.log_le_log hΔp h2
    rwa [Real.log_exp] at this
  have : B ≤ a / 32 * Real.log (1 / Δc a d) := by
    rw [div_le_iff₀ ha] at hlog
    nlinarith
  linarith

end Subcrit

/-- **Existence of strictly subcritical comparison rays (`eq:ray`).** For every `a > 0` and
`0 ≤ d < d_c(a)`, inverting the strictly increasing travel-time integral
`s(R) = ∫_a^R dR/D(R)` on `(a/2, ∞)` produces a global ray `R : ℝ → ℝ` with `R 0 = a`,
`R s ≥ a` on `[0, ∞)`, `R s > a` on `(0, ∞)`, `R' = D(R)` (two-sided) on `[0, ∞)`, and
`R(s) → ∞` as `s → ∞`. -/
theorem comparison_ray_exists {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) :
    ∃ R : ℝ → ℝ, R 0 = a ∧ (∀ s, 0 ≤ s → a ≤ R s) ∧ (∀ s, 0 < s → a < R s) ∧
      (∀ s, 0 ≤ s → HasDerivAt R (D a d (R s)) s) ∧ Tendsto R atTop atTop := by
  have h : Subcrit a d := ⟨ha, hd0, hd⟩
  have ha2 : 0 < a / 2 := half_pos ha
  have hlt_a : a / 2 < a := half_lt_self ha
  have hφ_deriv : ∀ R, 0 < R → HasDerivAt (travel a d) (1 / D a d R) R :=
    fun _ hR => h.hasDerivAt_primitive_pos h.continuousOn_invD' hR
  have hφ_cont : ContinuousOn (travel a d) (Ici (a / 2)) :=
    fun _ hR => (hφ_deriv _ (lt_of_lt_of_le ha2 hR)).continuousAt.continuousWithinAt
  have hφ_mono : StrictMonoOn (travel a d) (Ici (a / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (a / 2)) hφ_cont
    intro R hR
    rw [interior_Ici] at hR
    have hR0 : 0 < R := lt_trans ha2 hR
    rw [(hφ_deriv R hR0).deriv]
    exact one_div_pos.2 (h.D_pos_all hR0)
  have hφ_top : Tendsto (travel a d) atTop atTop := by
    have hlin : Tendsto (fun R : ℝ => R - a) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop a] with R hR
    have hle : ∫ _t in a..R, (1 : ℝ) ≤ travel a d R :=
      intervalIntegral.integral_mono_on hR intervalIntegrable_const
        (h.intervalIntegrable_of h.continuousOn_invD' le_rfl hR)
        (fun _ ht => h.invD_ge_one ht.1)
    simpa using hle
  have himg : travel a d '' Ioi (a / 2) = Ioi (travel a d (a / 2)) :=
    ContinuousOn.image_Ioi_of_strictMonoOn hφ_cont hφ_mono hφ_top
  set s₀ := travel a d (a / 2)
  have hφa : travel a d a = 0 := by unfold travel; simp
  have hs₀ : s₀ < 0 := by
    have := hφ_mono (le_refl (a / 2)) hlt_a.le hlt_a
    rwa [hφa] at this
  set R : ℝ → ℝ := Function.invFunOn (travel a d) (Ioi (a / 2))
  have hφ_mono_Ioi : StrictMonoOn (travel a d) (Ioi (a / 2)) := hφ_mono.mono Ioi_subset_Ici_self
  have hleft : LeftInvOn R (travel a d) (Ioi (a / 2)) := hφ_mono_Ioi.injOn.leftInvOn_invFunOn
  have hRs : ∀ s ∈ Ioi s₀, R s ∈ Ioi (a / 2) ∧ travel a d (R s) = s := by
    intro s hs
    rw [← himg] at hs
    rcases hs with ⟨x, hx, rfl⟩
    exact Function.invFunOn_pos ⟨x, hx, rfl⟩
  have hR0 : R 0 = a := by
    have ha_mem : a ∈ Ioi (a / 2) := hlt_a
    simpa [hφa] using hleft ha_mem
  have hR_mono : StrictMonoOn R (Ioi s₀) := by
    intro s₁ hs₁ s₂ hs₂ h12
    by_contra hnot
    have hge' : R s₂ ≤ R s₁ := le_of_not_gt hnot
    have hle' := hφ_mono_Ioi.monotoneOn (hRs s₂ hs₂).1 (hRs s₁ hs₁).1 hge'
    rw [(hRs s₂ hs₂).2, (hRs s₁ hs₁).2] at hle'
    exact not_lt_of_ge hle' h12
  refine ⟨R, hR0, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have h0mem : (0 : ℝ) ∈ Ioi s₀ := hs₀
    have hsmem : s ∈ Ioi s₀ := lt_of_lt_of_le hs₀ hs
    rw [← hR0]
    exact hR_mono.monotoneOn h0mem hsmem hs
  · intro s hs
    have h0mem : (0 : ℝ) ∈ Ioi s₀ := hs₀
    have hsmem : s ∈ Ioi s₀ := lt_trans hs₀ hs
    rw [← hR0]
    exact hR_mono h0mem hsmem hs
  · intro s hs
    have hsmem : s ∈ Ioi s₀ := lt_of_lt_of_le hs₀ hs
    have hRs_mem : R s ∈ Ioi (a / 2) := (hRs s hsmem).1
    have hRs_pos : 0 < R s := lt_trans ha2 hRs_mem
    have hR_cont : ContinuousAt R s := by
      apply hR_mono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hsmem)
      refine mem_of_superset (Ioi_mem_nhds hRs_mem) ?_
      intro x hx
      refine ⟨travel a d x, ?_, hleft hx⟩
      rw [← himg]
      exact mem_image_of_mem (travel a d) hx
    have hD_pos : 0 < D a d (R s) := h.D_pos_all hRs_pos
    have hinv_ne : (1 / D a d (R s)) ≠ 0 := one_div_ne_zero hD_pos.ne'
    have hev : ∀ᶠ y in 𝓝 s, travel a d (R y) = y := by
      filter_upwards [Ioi_mem_nhds hsmem] with y hy
      exact (hRs y hy).2
    have hd_inv := HasDerivAt.of_local_left_inverse hR_cont (hφ_deriv (R s) hRs_pos) hinv_ne hev
    simpa using hd_inv
  · rw [tendsto_atTop_atTop]
    intro b
    set M := max a b
    have hM : M ∈ Ioi (a / 2) := lt_of_lt_of_le hlt_a (le_max_left a b)
    refine ⟨max 0 (travel a d M), fun s hs => ?_⟩
    have hs0_ge : 0 ≤ s := le_trans (le_max_left 0 _) hs
    have hsmem : s ∈ Ioi s₀ := lt_of_lt_of_le hs₀ hs0_ge
    have hφM : travel a d M ≤ travel a d (R s) := by
      rw [(hRs s hsmem).2]
      exact le_trans (le_max_right 0 _) hs
    have hMR : M ≤ R s := (hφ_mono_Ioi.le_iff_le hM (hRs s hsmem).1).1 hφM
    exact le_trans (le_max_right a b) hMR

/-- Zero impact gives zero delay: `c(a,0) = a`. -/
theorem intercept_zero (a : ℝ) : intercept a 0 = a := by
  unfold intercept
  have : ∀ R, 1 / D a 0 R - 1 = 0 := fun R => by unfold D Q; simp
  simp_rw [this]; simp

end

end NullPenrose.Schwarzschild
