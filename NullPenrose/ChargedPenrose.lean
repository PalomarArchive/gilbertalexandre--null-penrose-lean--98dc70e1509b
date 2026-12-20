module

public import NullPenrose.FiniteInequality
public import NullPenrose.DelayAndDegree

/-!
# Section 9: electric and magnetic charge (`thm:charge`, `prop:chresolution`)

* **Maxwell stress (`eq:chsquare`).** For `t_⊥ = J t`, `j_M = |t|²`, `e_M = P² + B²` and
  `J_M = 2(P t - B t_⊥)`: the dominant-energy cone is saturated, `|J_M|² = 4 j_M e_M`, and
  `e_M - J_M(V) + j_M|V|² = (P - t(V))² + (B + t_⊥(V))²` (`maxwell_square`).
* **Reissner–Nordström comparison rays (`eq:chrays`).** `a_Q = a + q²/a`,
  `f = 1 - a_Q/R + q²/R²` with `f(a) = 0` and `f > 0` beyond `a`; the photon sphere
  `R_ph = (3a_Q + √(9a_Q² - 32q²))/4 ∈ [3a/2, 2a]` is the unique exterior critical point and the
  maximum of `f/R²` on `[a, ∞)`; the charged ray potential `eq:chU`; the charged Picone potential
  `Θ ≥ 0` (strictly positive off the two degenerate ends); charge-transport cancellation
  (`eq:chwork`, `eq:chfocus`) and the complex matter-current square; the flat price
  `eq:flatprice`.
* **Extremal radius and charged mass.** `a_e² + 3νa_e⁴ = Q²` has the unique root `ae ν Q ≥ 0`;
  `b ↦ b + νb³ + Q²/b` has its unique minimum on `[a∘, ∞)` at `b_* = max(a∘, a_e)`;
  `2 m_{ν,Q}(a∘)` is that minimum.
* **`thm:charge`.** Under `ChargedData` (the identities `eq:balance`, `eq:flat`, the flat price
  for every `ϑ_* ∈ [0, 1]`, the restarted comparison `eq:restart` and conservation of the
  electric flux) the restarted comparison yields `eq:chargedsharp`, hence `𝓔_ch ≥ m_{ν,Q}(a∘)`
  in every frame and `𝓔_ch ≥ √(|𝐃_ch|² + m_{ν,Q}(a∘)²)`; for `ν > 0` equality forces
  `a∘ ≥ a_e`; the radial Reissner–Nordström data inhabit `ChargedData` both below
  (`Q ≤ a∘`) and above (`Q > a_e > a∘`) the extremal radius; the convex-layer family
  `r_δ = s + b_* - (b_* - a∘)χ(s/δ)` shows sharpness below the extremal radius.
* **`prop:chresolution`.** Existence and uniqueness of `a₊ ∈ (a₀, R₀)` in `eq:chres`, the strict
  bound `a∘ < a₊` for nonzero flux, the concentrated-cap scaling `a∘(δ) → a₊`, and the two
  scale computations behind it (the inner-cap cancellation `O(δ⁴)` and the logarithmic cutoff
  energy `‖χ'‖²/|log δ|`).
-/

@[expose] public section

namespace NullPenrose.ChargedPenrose

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.FiniteInequality

/-! ## The intrinsic Maxwell stress (`eq:chsquare`) -/

/-- The oriented screen plane in an orthonormal frame. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The rotation `J` by a right angle: `t_⊥ = J t`. -/
def Jrot (v : E2) : E2 := !₂[-(v 1), v 0]

@[simp] lemma Jrot_apply_zero (v : E2) : Jrot v 0 = -(v 1) := by simp [Jrot]

@[simp] lemma Jrot_apply_one (v : E2) : Jrot v 1 = v 0 := by simp [Jrot]

lemma inner_E2 (v w : E2) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

/-- `t ⟂ t_⊥`. -/
theorem inner_Jrot_self (t : E2) : inner ℝ t (Jrot t) = 0 := by
  rw [inner_E2]; simp; ring

/-- `|t_⊥| = |t|`. -/
theorem norm_Jrot (t : E2) : ‖Jrot t‖ = ‖t‖ := by
  have h : ‖Jrot t‖ ^ 2 = ‖t‖ ^ 2 := by rw [norm_sq_E2, norm_sq_E2]; simp; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The Maxwell focusing density `j_M = |ε|² = |t|²`. -/
def jM (t : E2) : ℝ := ‖t‖ ^ 2

/-- The Maxwell energy density `e_M = P² + B_M²`. -/
def eM (P B : ℝ) : ℝ := P ^ 2 + B ^ 2

/-- The Maxwell current `J_M = 2(P t - B_M t_⊥)`. -/
def JM (P B : ℝ) (t : E2) : E2 := (2 : ℝ) • (P • t - B • Jrot t)

/-- **Maxwell saturates the dominant-energy cone**: `|J_M|² = 4 j_M e_M`. -/
theorem maxwell_cone_saturated (P B : ℝ) (t : E2) : ‖JM P B t‖ ^ 2 = 4 * jM t * eM P B := by
  unfold JM jM eM
  rw [norm_sq_E2, norm_sq_E2]; simp; ring

/-- The cone bound `|J_M|² ≤ 4 j_M e_M` of `eq:cone` for the Maxwell part. -/
theorem maxwell_cone (P B : ℝ) (t : E2) : ‖JM P B t‖ ^ 2 ≤ 4 * jM t * eM P B :=
  (maxwell_cone_saturated P B t).le

/-- **`eq:chsquare`**: `e_M - J_M(V) + j_M|V|² = (P - t(V))² + (B_M + t_⊥(V))²`; the components
`𝔽(n, ·)|_{TS}` do not enter. -/
theorem maxwell_square (P B : ℝ) (t V : E2) :
    eM P B - inner ℝ (JM P B t) V + jM t * ‖V‖ ^ 2 =
      (P - inner ℝ t V) ^ 2 + (B + inner ℝ (Jrot t) V) ^ 2 := by
  unfold eM JM jM
  rw [inner_E2, inner_E2, inner_E2, norm_sq_E2, norm_sq_E2]; simp; ring

/-! ## Reissner–Nordström comparison rays (`eq:chrays`)

The comparison charge is `q = ϑ_* a` with `0 ≤ ϑ_* ≤ 1`, i.e. `0 ≤ q ≤ a`. -/

/-- `a_Q = a + q²/a`. -/
def aQ (a q : ℝ) : ℝ := a + q ^ 2 / a

/-- `f(R) = 1 - a_Q/R + q²/R²`. -/
def fQ (a q R : ℝ) : ℝ := 1 - aQ a q / R + q ^ 2 / R ^ 2

/-- `f_R = a_Q/R² - 2q²/R³`. -/
def fQR (a q R : ℝ) : ℝ := aQ a q / R ^ 2 - 2 * q ^ 2 / R ^ 3

/-- `f_RR = -2a_Q/R³ + 6q²/R⁴`. -/
def fQRR (a q R : ℝ) : ℝ := -2 * aQ a q / R ^ 3 + 6 * q ^ 2 / R ^ 4

/-- `k_a = f_R/R`. -/
def kQ (a q R : ℝ) : ℝ := fQR a q R / R

/-- `q₀ = q/R²`. -/
def q0 (q R : ℝ) : ℝ := q / R ^ 2

/-- `C₀ = q d/R³`. -/
def C0 (q d R : ℝ) : ℝ := q * d / R ^ 3

/-- `λ = -d² k_a'/(2g) = 3a_Q d²/(2R⁵) - 4q²d²/R⁶`. -/
def lamQ (a q d R : ℝ) : ℝ := 3 * aQ a q * d ^ 2 / (2 * R ^ 5) - 4 * q ^ 2 * d ^ 2 / R ^ 6

/-- The photon-sphere polynomial `-2R² + 3a_Q R - 4q²`, with `(f/R²)' = p/R⁵`. -/
def pph (a q R : ℝ) : ℝ := -2 * R ^ 2 + 3 * aQ a q * R - 4 * q ^ 2

/-- The exterior photon-sphere radius `R_ph = (3a_Q + √(9a_Q² - 32q²))/4`. -/
def Rph (a q : ℝ) : ℝ := (3 * aQ a q + Real.sqrt (9 * aQ a q ^ 2 - 32 * q ^ 2)) / 4

/-- The interior root `R₂ = (3a_Q - √(9a_Q² - 32q²))/4` of the photon-sphere polynomial. -/
def Rin (a q : ℝ) : ℝ := (3 * aQ a q - Real.sqrt (9 * aQ a q ^ 2 - 32 * q ^ 2)) / 4

/-- The charged Picone potential `Θ = 3(a - q²/a)²/(4R⁴f³) + 2q₀²/f²`. -/
def Theta (a q R : ℝ) : ℝ :=
  3 * (a - q ^ 2 / a) ^ 2 / (4 * R ^ 4 * fQ a q R ^ 3) + 2 * q0 q R ^ 2 / fQ a q R ^ 2

section RN

variable {a q : ℝ}

/-- The horizon: `f(a) = 0`. -/
theorem fQ_horizon (ha : a ≠ 0) : fQ a q a = 0 := by
  unfold fQ aQ; field_simp; ring

/-- `R² f = (R - a)(R - q²/a)`. -/
theorem fQ_factor (ha : a ≠ 0) {R : ℝ} (hR : R ≠ 0) :
    fQ a q R = (R - a) * (R - q ^ 2 / a) / R ^ 2 := by
  unfold fQ aQ; field_simp; ring

/-- `f > 0` strictly outside the horizon, for `0 ≤ q ≤ a`. -/
theorem fQ_pos (ha : 0 < a) (hq0 : 0 ≤ q) (hqa : q ≤ a) {R : ℝ} (hR : a < R) :
    0 < fQ a q R := by
  have hR0 : 0 < R := lt_trans ha hR
  rw [fQ_factor ha.ne' hR0.ne']
  have : q ^ 2 / a ≤ a := by rw [div_le_iff₀ ha]; nlinarith
  have h1 : 0 < R - a := by linarith
  have h2 : 0 < R - q ^ 2 / a := by linarith
  positivity

lemma fQ_eq (a q : ℝ) : fQ a q = fun R => 1 - aQ a q * R⁻¹ + q ^ 2 * (R ^ 2)⁻¹ := by
  funext R; unfold fQ; ring

/-- `∂_R f = f_R`. -/
theorem hasDerivAt_fQ {R : ℝ} (hR : R ≠ 0) : HasDerivAt (fQ a q) (fQR a q R) R := by
  rw [fQ_eq]
  have h1 := (hasDerivAt_inv hR).const_mul (aQ a q)
  have h2 := ((hasDerivAt_pow 2 R).inv (pow_ne_zero 2 hR)).const_mul (q ^ 2)
  have := ((hasDerivAt_const R (1 : ℝ)).sub h1).add h2
  convert this using 1
  unfold fQR; field_simp; ring

/-- `(f/R²)' = p_ph/R⁵`. -/
theorem hasDerivAt_fQ_div {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fun R => fQ a q R / R ^ 2) (pph a q R / R ^ 5) R := by
  have := (hasDerivAt_fQ (q := q) (a := a) hR).div (hasDerivAt_pow 2 R) (pow_ne_zero 2 hR)
  convert this using 1
  unfold pph fQR fQ; field_simp; ring

/-- The discriminant `9a_Q² - 32q² = (9a⁴ - 14a²q² + 9q⁴)/a² > 0`. -/
theorem disc_pos (ha : 0 < a) : 0 < 9 * aQ a q ^ 2 - 32 * q ^ 2 := by
  have e : 9 * aQ a q ^ 2 - 32 * q ^ 2 = ((3 * a ^ 2 - 3 * q ^ 2) ^ 2 + 4 * a ^ 2 * q ^ 2) / a ^ 2 := by
    unfold aQ; field_simp; ring
  rw [e]
  have : 0 < (3 * a ^ 2 - 3 * q ^ 2) ^ 2 + 4 * a ^ 2 * q ^ 2 := by
    rcases eq_or_ne q 0 with h | h
    · subst h; have : 0 < a ^ 2 := by positivity
      nlinarith
    · have : 0 < a ^ 2 * q ^ 2 := by positivity
      nlinarith [sq_nonneg (3 * a ^ 2 - 3 * q ^ 2)]
  positivity

lemma sqrt_disc_sq (ha : 0 < a) :
    Real.sqrt (9 * aQ a q ^ 2 - 32 * q ^ 2) ^ 2 = 9 * aQ a q ^ 2 - 32 * q ^ 2 :=
  Real.sq_sqrt (disc_pos ha).le

/-- `p_ph = -2(R - R_ph)(R - R₂)`. -/
theorem pph_factor (ha : 0 < a) (R : ℝ) : pph a q R = -2 * (R - Rph a q) * (R - Rin a q) := by
  have hs := sqrt_disc_sq (q := q) ha
  unfold pph Rph Rin
  linear_combination (-1 / 8 : ℝ) * hs

/-- `R_ph` is a root of the photon-sphere polynomial. -/
theorem pph_Rph (ha : 0 < a) : pph a q (Rph a q) = 0 := by rw [pph_factor ha]; ring

/-- The interior root lies inside the horizon: `R₂ ≤ a`. -/
theorem Rin_le (ha : 0 < a) (hq0 : 0 ≤ q) (hqa : q ≤ a) : Rin a q ≤ a := by
  unfold Rin
  have hs := Real.sqrt_nonneg (9 * aQ a q ^ 2 - 32 * q ^ 2)
  have key : 3 * q ^ 2 / a - a ≤ Real.sqrt (9 * aQ a q ^ 2 - 32 * q ^ 2) := by
    rcases le_or_gt (3 * q ^ 2 / a - a) 0 with h | h
    · linarith
    · rw [Real.le_sqrt h.le (disc_pos ha).le]
      have e : 9 * aQ a q ^ 2 - 32 * q ^ 2 - (3 * q ^ 2 / a - a) ^ 2 = 8 * (a ^ 2 - q ^ 2) := by
        unfold aQ; field_simp; ring
      nlinarith
  have : 3 * aQ a q - 4 * a = 3 * q ^ 2 / a - a := by unfold aQ; ring
  linarith

/-- `R_ph ≥ 3a/2`. -/
theorem Rph_ge (ha : 0 < a) (hq0 : 0 ≤ q) (hqa : q ≤ a) : 3 * a / 2 ≤ Rph a q := by
  unfold Rph
  have h0 : 0 ≤ 3 * (a ^ 2 - q ^ 2) / a := by
    apply div_nonneg _ ha.le; nlinarith
  have key : 3 * (a ^ 2 - q ^ 2) / a ≤ Real.sqrt (9 * aQ a q ^ 2 - 32 * q ^ 2) := by
    rw [Real.le_sqrt h0 (disc_pos ha).le]
    have e : 9 * aQ a q ^ 2 - 32 * q ^ 2 - (3 * (a ^ 2 - q ^ 2) / a) ^ 2 = 4 * q ^ 2 := by
      unfold aQ; field_simp; ring
    nlinarith [sq_nonneg q]
  have : 6 * a - 3 * aQ a q = 3 * (a ^ 2 - q ^ 2) / a := by unfold aQ; field_simp; ring
  linarith

/-- `R_ph ≤ 2a`. -/
theorem Rph_le (ha : 0 < a) (hq0 : 0 ≤ q) (hqa : q ≤ a) : Rph a q ≤ 2 * a := by
  unfold Rph
  have key : Real.sqrt (9 * aQ a q ^ 2 - 32 * q ^ 2) ≤ (5 * a ^ 2 - 3 * q ^ 2) / a := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg (by nlinarith) ha.le, ?_⟩
    have e : ((5 * a ^ 2 - 3 * q ^ 2) / a) ^ 2 - (9 * aQ a q ^ 2 - 32 * q ^ 2) =
        16 * (a ^ 2 - q ^ 2) := by
      unfold aQ; field_simp; ring
    nlinarith
  have : 8 * a - 3 * aQ a q = (5 * a ^ 2 - 3 * q ^ 2) / a := by unfold aQ; field_simp; ring
  linarith

/-- At zero charge the photon sphere is the Schwarzschild one: `R_ph = 3a/2`. -/
theorem Rph_uncharged (ha : 0 < a) : Rph a 0 = 3 * a / 2 := by
  unfold Rph aQ
  have : (9 * (a + 0 ^ 2 / a) ^ 2 - 32 * 0 ^ 2) = (3 * a) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by linarith)]; ring

/-- At the extremal comparison charge `q = a` the photon sphere is at `R_ph = 2a`. -/
theorem Rph_extremal (ha : 0 < a) : Rph a a = 2 * a := by
  unfold Rph aQ
  have : 9 * (a + a ^ 2 / a) ^ 2 - 32 * a ^ 2 = (2 * a) ^ 2 := by field_simp; ring
  rw [this, Real.sqrt_sq (by linarith)]; field_simp; ring

/-- **Uniqueness of the exterior photon sphere**: beyond the horizon, `R_ph` is the only critical
point of `f/R²`. -/
theorem pph_eq_zero_iff (ha : 0 < a) (hq0 : 0 ≤ q) (hqa : q ≤ a) {R : ℝ} (hR : a < R) :
    pph a q R = 0 ↔ R = Rph a q := by
  rw [pph_factor ha]
  have h2 : 0 < R - Rin a q := by linarith [Rin_le ha hq0 hqa]
  constructor
  · intro h
    have : (R - Rph a q) * (R - Rin a q) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  · intro h; rw [h]; ring

/-- **The photon sphere maximizes `f/R²` on `[a, ∞)`**: `f/R²` increases on `[a, R_ph]` and
decreases on `[R_ph, ∞)`. Hence `d_c⁻² = max_{R ≥ a} f/R² = f(R_ph)/R_ph²`. -/
theorem photon_max (ha : 0 < a) (hq0 : 0 ≤ q) (hqa : q ≤ a) {R : ℝ} (hR : a ≤ R) :
    fQ a q R / R ^ 2 ≤ fQ a q (Rph a q) / Rph a q ^ 2 := by
  have hph := Rph_ge ha hq0 hqa
  have hin := Rin_le ha hq0 hqa
  set g := fun R => fQ a q R / R ^ 2
  have hd : ∀ x, 0 < x → HasDerivAt g (pph a q x / x ^ 5) x := fun x hx =>
    hasDerivAt_fQ_div hx.ne'
  have hcont : ∀ D : Set ℝ, D ⊆ Ioi 0 → ContinuousOn g D := fun D hD x hx =>
    (hd x (hD hx)).continuousAt.continuousWithinAt
  have hdiff : ∀ D : Set ℝ, D ⊆ Ioi 0 → DifferentiableOn ℝ g D := fun D hD x hx =>
    (hd x (hD hx)).differentiableAt.differentiableWithinAt
  rcases le_total R (Rph a q) with h | h
  · have hmono : MonotoneOn g (Icc a (Rph a q)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont _ fun x hx => lt_of_lt_of_le ha hx.1)
        (hdiff _ fun x hx => lt_of_lt_of_le ha (interior_subset hx).1) ?_
      intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_trans ha hx.1
      rw [(hd x hx0).deriv, pph_factor ha]
      have : 0 ≤ -2 * (x - Rph a q) * (x - Rin a q) := by
        have h1 : x - Rph a q ≤ 0 := by linarith [hx.2]
        have h2 : 0 ≤ x - Rin a q := by linarith [hx.1]
        nlinarith
      positivity
    exact hmono ⟨hR, h⟩ ⟨by linarith, le_rfl⟩ h
  · have hanti : AntitoneOn g (Ici (Rph a q)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (hcont _ fun x hx => by have : Rph a q ≤ x := hx; show 0 < x; linarith)
        (hdiff _ fun x hx => by
          have : Rph a q ≤ x := interior_subset hx; show 0 < x; linarith) ?_
      intro x hx
      rw [interior_Ici] at hx
      have hx' : Rph a q < x := hx
      have hx0 : 0 < x := by linarith
      rw [(hd x hx0).deriv, pph_factor ha]
      have : -2 * (x - Rph a q) * (x - Rin a q) ≤ 0 := by
        have h1 : 0 ≤ x - Rph a q := by linarith
        have h2 : 0 ≤ x - Rin a q := by linarith
        nlinarith [mul_nonneg h1 h2]
      exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
    exact hanti (le_refl (Rph a q) |> fun h' => show Rph a q ∈ Ici (Rph a q) from h')
      (show R ∈ Ici (Rph a q) from h) h

/-- `f_RR/2 + f_R/R = q₀²`, the step from `eq:id2` to `eq:chU`. -/
theorem fQRR_identity {R : ℝ} (hR : R ≠ 0) : fQRR a q R / 2 + fQR a q R / R = q0 q R ^ 2 := by
  unfold fQRR fQR q0; field_simp; ring

/-- **The charged ray potential `eq:chU`.** Along a comparison ray (`R' = D`,
`D² = 1 - f d²/R²`, `D' = -(d²/2)(k/R - 2f/R³)`), with `f'' = f_RR D² + f_R D'` and
`g' = D² + R D'`: `U = f''/2 + 3d²k²/4 = fλ - kg' + q₀²`. -/
theorem chU {d R D2 Dp : ℝ} (hR : R ≠ 0) (hD2 : D2 = 1 - fQ a q R * d ^ 2 / R ^ 2)
    (hDp : Dp = -(d ^ 2 / 2) * (kQ a q R / R - 2 * fQ a q R / R ^ 3)) :
    (fQRR a q R * D2 + fQR a q R * Dp) / 2 + 3 * d ^ 2 * kQ a q R ^ 2 / 4 =
      fQ a q R * lamQ a q d R - kQ a q R * (D2 + R * Dp) + q0 q R ^ 2 := by
  subst hD2 hDp
  unfold kQ fQRR fQR fQ lamQ q0; field_simp; ring

/-- `R⁴ f_R² = (a - q²/a)² + 4q² f`. -/
theorem R4_fQR_sq (ha : a ≠ 0) {R : ℝ} (hR : R ≠ 0) :
    R ^ 4 * fQR a q R ^ 2 = (a - q ^ 2 / a) ^ 2 + 4 * q ^ 2 * fQ a q R := by
  unfold fQR fQ aQ; field_simp; ring

/-- The coefficient of `|Y₀|²`: `3f_R²/(4f³) - q₀²/f² = Θ`. -/
theorem Theta_eq (ha : a ≠ 0) {R : ℝ} (hR : R ≠ 0) (hf : fQ a q R ≠ 0) :
    3 * fQR a q R ^ 2 / (4 * fQ a q R ^ 3) - q0 q R ^ 2 / fQ a q R ^ 2 = Theta a q R := by
  have h := R4_fQR_sq (q := q) ha hR
  have e : fQR a q R ^ 2 = ((a - q ^ 2 / a) ^ 2 + 4 * q ^ 2 * fQ a q R) / R ^ 4 := by
    rw [← h]; field_simp
  rw [e]; unfold Theta q0; field_simp; ring

/-- `Θ ≥ 0` wherever `f > 0`. -/
theorem Theta_nonneg {R : ℝ} (hf : 0 < fQ a q R) : 0 ≤ Theta a q R := by
  unfold Theta; positivity

/-- `Θ > 0` beyond the horizon unless both terms degenerate, i.e. whenever `0 < ϑ_*` (`q > 0`) or
`ϑ_* < 1` (`q < a`). -/
theorem Theta_pos (ha : 0 < a) (hq0 : 0 ≤ q) (hqa : q ≤ a) {R : ℝ} (hR : a < R)
    (h : 0 < q ∨ q < a) : 0 < Theta a q R := by
  have hf := fQ_pos ha hq0 hqa hR
  have hR0 : 0 < R := lt_trans ha hR
  unfold Theta
  rcases h with h | h
  · have : 0 < 2 * q0 q R ^ 2 / fQ a q R ^ 2 := by unfold q0; positivity
    have : 0 ≤ 3 * (a - q ^ 2 / a) ^ 2 / (4 * R ^ 4 * fQ a q R ^ 3) := by positivity
    linarith
  · have hne : a - q ^ 2 / a ≠ 0 := by
      have : q ^ 2 / a < a := by rw [div_lt_iff₀ ha]; nlinarith
      linarith
    have : 0 < 3 * (a - q ^ 2 / a) ^ 2 / (4 * R ^ 4 * fQ a q R ^ 3) := by
      have : 0 < (a - q ^ 2 / a) ^ 2 := by positivity
      positivity
    have : 0 ≤ 2 * q0 q R ^ 2 / fQ a q R ^ 2 := by positivity
    linarith

/-- Charge transport along the ray: `q₀²(1 - D²) = f C₀²`. -/
theorem q0_transport {d R D2 : ℝ} (hR : R ≠ 0) (hD2 : D2 = 1 - fQ a q R * d ^ 2 / R ^ 2) :
    q0 q R ^ 2 * (1 - D2) = fQ a q R * C0 q d R ^ 2 := by
  subst hD2; unfold q0 C0; field_simp; ring

end RN

/-- **Charge-transport cancellation (`eq:chwork`, ll. 1160–1169), first identity.** With
`φ = -q/R`, `R_d = -dDl`, `Y = d I_x`, `g = RD` and `𝓡₁ = -f x + g(I_x + l H₁)`:
`d_xφ - φ'Y = -C₀ g(I_x + l H₁) = -C₀(f x + 𝓡₁)`, where `d_xφ = (q/R²) R_d H₁` and
`φ' = q₀ D`. -/
theorem chwork_identity {V : Type*} [AddCommGroup V] [Module ℝ V] (q d R D l f : ℝ)
    (x Ix H₁ : V) (hR : R ≠ 0) :
    (q / R ^ 2) • ((-d * D * l) • H₁) - (q0 q R * D) • (d • Ix) =
      -(C0 q d R) • (f • x + (-f • x + (R * D) • (Ix + l • H₁))) := by
  unfold q0 C0
  have e1 : q / R ^ 2 * (-d * D * l) = -(q * d / R ^ 3 * (R * D) * l) := by field_simp
  have e2 : q / R ^ 2 * D * d = q * d / R ^ 3 * (R * D) := by field_simp
  rw [smul_smul, smul_smul, e1, e2]
  module

/-- **`eq:chfocus`**: with `j = j_N + |ε|²` and `C₀` real, the focusing, transport and cross terms
combine to `f r²(j_N + |ε - C₀|²)`. -/
theorem chfocus (f r2 jN C₀ : ℝ) (ε : ℂ) :
    f * r2 * (jN + Complex.normSq ε) + r2 * (f * C₀ ^ 2) - 2 * C₀ * f * r2 * ε.re =
      f * r2 * (jN + Complex.normSq (ε - C₀)) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]
  ring

/-- **The complex charged matter-current square (ll. 1186–1191).** For `f ≠ 0`, `j = j_N + |ε|²`
and real `C₀`:
`(j/f)|π₀|² + 2 Re(π̄₀(j - C₀ε̄)) + f(j_N + |ε - C₀|²)
  = (1/f)(j_N|f + π₀|² + |π₀ε + f(ε - C₀)|²)`. -/
theorem complex_square {f jN C₀ : ℝ} (hf : f ≠ 0) (π₀ ε : ℂ) :
    (jN + Complex.normSq ε) / f * Complex.normSq π₀ +
        2 * ((starRingEnd ℂ π₀) * (((jN + Complex.normSq ε : ℝ) : ℂ) -
          (C₀ : ℂ) * (starRingEnd ℂ ε))).re +
        f * (jN + Complex.normSq (ε - C₀)) =
      1 / f * (jN * Complex.normSq ((f : ℂ) + π₀) +
        Complex.normSq (π₀ * ε + (f : ℂ) * (ε - C₀))) := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- The complex square is nonnegative for `f > 0`, `j_N ≥ 0`. -/
theorem complex_square_nonneg {f jN C₀ : ℝ} (hf : 0 < f) (hjN : 0 ≤ jN) (π₀ ε : ℂ) :
    0 ≤ (jN + Complex.normSq ε) / f * Complex.normSq π₀ +
        2 * ((starRingEnd ℂ π₀) * (((jN + Complex.normSq ε : ℝ) : ℂ) -
          (C₀ : ℂ) * (starRingEnd ℂ ε))).re +
        f * (jN + Complex.normSq (ε - C₀)) := by
  rw [complex_square hf.ne']
  have := Complex.normSq_nonneg ((f : ℂ) + π₀)
  have := Complex.normSq_nonneg (π₀ * ε + (f : ℂ) * (ε - C₀))
  positivity

/-- **The flat charged price `eq:flatprice`** from `eq:chidentity`: if
`2𝓔_* - (1 - ϑ²)(a² + a∘²)/(2a) - 2ϑQ = (a_Q/2)|ζ|² + ⟨r_i²p₀⟩ + (nonnegative squares)`, then
`2𝓔_* - ⟨r_i²p₀⟩ ≥ (1 - ϑ²)a∘ + 2ϑQ` for `0 ≤ ϑ ≤ 1`. -/
theorem flatprice_of_chidentity {a aC ϑ Q Estar2 ri2p0 aQv ζn rest : ℝ} (ha : 0 < a)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (haQ : 0 ≤ aQv) (hrest : 0 ≤ rest)
    (hid : Estar2 - (1 - ϑ ^ 2) * (a ^ 2 + aC ^ 2) / (2 * a) - 2 * ϑ * Q =
      aQv / 2 * ζn ^ 2 + ri2p0 + rest) :
    (1 - ϑ ^ 2) * aC + 2 * ϑ * Q ≤ Estar2 - ri2p0 := by
  have hamgm : aC ≤ (a ^ 2 + aC ^ 2) / (2 * a) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (a - aC)]
  have h1 : 0 ≤ 1 - ϑ ^ 2 := by nlinarith
  have h2 : (1 - ϑ ^ 2) * aC ≤ (1 - ϑ ^ 2) * ((a ^ 2 + aC ^ 2) / (2 * a)) :=
    mul_le_mul_of_nonneg_left hamgm h1
  have h3 : 0 ≤ aQv / 2 * ζn ^ 2 := by positivity
  have e : (1 - ϑ ^ 2) * (a ^ 2 + aC ^ 2) / (2 * a) =
      (1 - ϑ ^ 2) * ((a ^ 2 + aC ^ 2) / (2 * a)) := by ring
  linarith

/-! ## The extremal radius and the charged mass -/

/-- The extremal horizon radius: the unique `a_e ≥ 0` with `a_e² + 3νa_e⁴ = Q²`, in the
rationalized form `a_e² = 2Q²/(1 + √(1 + 12νQ²))` that is valid also at `ν = 0`. -/
def ae (ν Q : ℝ) : ℝ := Real.sqrt (2 * Q ^ 2 / (1 + Real.sqrt (1 + 12 * ν * Q ^ 2)))

/-- `b ↦ b + νb³ + Q²/b`, twice the charged mass of a radial Reissner–Nordström sheet. -/
def phiQ (ν Q b : ℝ) : ℝ := b + ν * b ^ 3 + Q ^ 2 / b

/-- `b_* = max(a∘, a_e)`. -/
def bStar (ν Q aC : ℝ) : ℝ := max aC (ae ν Q)

/-- `m_{ν,Q}(a∘) = (b_* + νb_*³ + Q²/b_*)/2`. -/
def mCharged (ν Q aC : ℝ) : ℝ := phiQ ν Q (bStar ν Q aC) / 2

section Extremal

variable {ν Q aC : ℝ}

lemma ae_sq (hν : 0 ≤ ν) :
    ae ν Q ^ 2 = 2 * Q ^ 2 / (1 + Real.sqrt (1 + 12 * ν * Q ^ 2)) :=
  Real.sq_sqrt (by positivity)

/-- **`a_e` solves `a_e² + 3νa_e⁴ = Q²`.** -/
theorem ae_spec (hν : 0 ≤ ν) : 0 ≤ ae ν Q ∧ ae ν Q ^ 2 + 3 * ν * ae ν Q ^ 4 = Q ^ 2 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1 + 12 * ν * Q ^ 2 by positivity)
  have hs0 := Real.sqrt_nonneg (1 + 12 * ν * Q ^ 2)
  set s := Real.sqrt (1 + 12 * ν * Q ^ 2)
  set x := ae ν Q ^ 2 with hxdef
  have hx : x = 2 * Q ^ 2 / (1 + s) := ae_sq hν
  have hx' : x * (1 + s) = 2 * Q ^ 2 := by rw [hx]; field_simp
  have h4 : ae ν Q ^ 4 = x ^ 2 := by rw [hxdef]; ring
  rw [h4]
  have key : (x + 3 * ν * x ^ 2 - Q ^ 2) * (1 + s) ^ 2 = 0 := by
    linear_combination (1 + s + 3 * ν * (x * (1 + s) + 2 * Q ^ 2)) * hx' - Q ^ 2 * hs
  have hne : (1 + s) ^ 2 ≠ 0 := by positivity
  have := (mul_eq_zero.1 key).resolve_right hne
  linarith

/-- **Uniqueness of the extremal radius**: `x ↦ x² + 3νx⁴` is strictly increasing on `[0, ∞)`. -/
theorem ae_unique (hν : 0 ≤ ν) {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 + 3 * ν * x ^ 4 = Q ^ 2) :
    x = ae ν Q := by
  obtain ⟨h0, h1⟩ := ae_spec (Q := Q) hν
  set y := ae ν Q
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h2 : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hlt hx two_ne_zero
    have h4 : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hx hlt.le 4
    nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 3 * ν)]
  · have h2 : y ^ 2 < x ^ 2 := pow_lt_pow_left₀ hlt h0 two_ne_zero
    have h4 : y ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ h0 hlt.le 4
    nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 3 * ν)]

/-- At `ν = 0` the extremal radius is the charge: `a_e = Q`. -/
theorem ae_nu_zero (hQ : 0 ≤ Q) : ae 0 Q = Q :=
  (ae_unique le_rfl hQ (by ring)).symm

/-- For `ν > 0`, the explicit biquadratic root `a_e = √((-1 + √(1 + 12νQ²))/(6ν))`. -/
theorem ae_formula (hν : 0 < ν) :
    ae ν Q = Real.sqrt ((-1 + Real.sqrt (1 + 12 * ν * Q ^ 2)) / (6 * ν)) := by
  unfold ae
  congr 1
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1 + 12 * ν * Q ^ 2 by positivity)
  have hs0 := Real.sqrt_nonneg (1 + 12 * ν * Q ^ 2)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-1 : ℝ) * hs

/-- `a_e ≤ Q`. -/
theorem ae_le (hν : 0 ≤ ν) (hQ : 0 ≤ Q) : ae ν Q ≤ Q := by
  obtain ⟨h0, h1⟩ := ae_spec (Q := Q) hν
  by_contra h
  push Not at h
  have : Q ^ 2 < ae ν Q ^ 2 := pow_lt_pow_left₀ h hQ two_ne_zero
  have : 0 ≤ 3 * ν * ae ν Q ^ 4 := by positivity
  linarith

/-- `a_e > 0` for nonzero charge. -/
theorem ae_pos (hν : 0 ≤ ν) (hQ : Q ≠ 0) : 0 < ae ν Q := by
  obtain ⟨h0, h1⟩ := ae_spec (Q := Q) hν
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h] at h1; have : Q ^ 2 = 0 := by linarith
    exact absurd (pow_eq_zero_iff two_ne_zero |>.1 this) hQ

/-- `a_e ≤ c ⟺ Q² ≤ c² + 3νc⁴` for `c ≥ 0`. -/
lemma sq_le_of_ae_le (hν : 0 ≤ ν) {c : ℝ} (hc : ae ν Q ≤ c) : Q ^ 2 ≤ c ^ 2 + 3 * ν * c ^ 4 := by
  obtain ⟨h0, h1⟩ := ae_spec (Q := Q) hν
  have h2 : ae ν Q ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ h0 hc 2
  have h4 : ae ν Q ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ h0 hc 4
  nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 3 * ν)]

lemma phiQ_sub {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    phiQ ν Q b - phiQ ν Q c = (b - c) * (1 + ν * (b ^ 2 + b * c + c ^ 2) - Q ^ 2 / (b * c)) := by
  unfold phiQ; field_simp; ring

/-- `φ` increases strictly beyond a point `c > 0` with `Q² ≤ c² + 3νc⁴`. -/
lemma phiQ_lt_of_gt (hν : 0 ≤ ν) {b c : ℝ} (hc : 0 < c) (hcb : c < b)
    (hψ : Q ^ 2 ≤ c ^ 2 + 3 * ν * c ^ 4) : phiQ ν Q c < phiQ ν Q b := by
  have hb : 0 < b := lt_trans hc hcb
  rw [← sub_pos, phiQ_sub hb.ne' hc.ne']
  apply mul_pos (by linarith)
  have h1 : ν * (3 * c ^ 2) ≤ ν * (b ^ 2 + b * c + c ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hν
  have h3 : Q ^ 2 / c ^ 2 ≤ 1 + 3 * ν * c ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rcases eq_or_ne Q 0 with hQ | hQ
  · subst hQ; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero]; nlinarith [mul_nonneg hν (by positivity : (0:ℝ) ≤ b ^ 2 + b * c + c ^ 2)]
  · have h2 : Q ^ 2 / (b * c) < Q ^ 2 / c ^ 2 :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
    linarith

/-- `φ` decreases strictly below a point `c` with `c² + 3νc⁴ ≤ Q²`. -/
lemma phiQ_lt_of_lt (hν : 0 ≤ ν) {b c : ℝ} (hb : 0 < b) (hbc : b < c)
    (hψ : c ^ 2 + 3 * ν * c ^ 4 ≤ Q ^ 2) : phiQ ν Q c < phiQ ν Q b := by
  have hc : 0 < c := lt_trans hb hbc
  rw [← sub_pos, phiQ_sub hb.ne' hc.ne']
  apply mul_pos_of_neg_of_neg (by linarith)
  have h1 : ν * (b ^ 2 + b * c + c ^ 2) ≤ ν * (3 * c ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hν
  have h3 : 1 + 3 * ν * c ^ 2 ≤ Q ^ 2 / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hc2 : 0 < c ^ 2 := by positivity
  have hc4 : 0 ≤ 3 * ν * c ^ 4 := by positivity
  have hQ2 : 0 < Q ^ 2 := by linarith
  have h2 : Q ^ 2 / c ^ 2 < Q ^ 2 / (b * c) :=
    div_lt_div_of_pos_left hQ2 (by positivity) (by nlinarith)
  linarith

/-- **`b_*` is the unique global minimizer of `φ` on `[a∘, ∞)`.** -/
theorem phiQ_bStar_lt (haC : 0 < aC) (hν : 0 ≤ ν) {b : ℝ} (hb : aC ≤ b)
    (hne : b ≠ bStar ν Q aC) : phiQ ν Q (bStar ν Q aC) < phiQ ν Q b := by
  have hspec := ae_spec (Q := Q) hν
  unfold bStar at hne ⊢
  rcases le_total (ae ν Q) aC with h | h
  · rw [max_eq_left h] at hne ⊢
    exact phiQ_lt_of_gt hν haC (lt_of_le_of_ne hb (Ne.symm hne)) (sq_le_of_ae_le hν h)
  · rw [max_eq_right h] at hne ⊢
    have hae : 0 < ae ν Q := lt_of_lt_of_le haC h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact phiQ_lt_of_lt hν (lt_of_lt_of_le haC hb) hlt hspec.2.le
    · exact phiQ_lt_of_gt hν hae hlt hspec.2.ge

theorem phiQ_bStar_le (haC : 0 < aC) (hν : 0 ≤ ν) {b : ℝ} (hb : aC ≤ b) :
    phiQ ν Q (bStar ν Q aC) ≤ phiQ ν Q b := by
  rcases eq_or_ne b (bStar ν Q aC) with h | h
  · rw [h]
  · exact (phiQ_bStar_lt haC hν hb h).le

/-- **`eq:chineq`, second line**: `2 m_{ν,Q}(a∘) = min_{b ≥ a∘} (b + νb³ + Q²/b)`, attained only
at `b_* = max(a∘, a_e)`. -/
theorem mCharged_isLeast (haC : 0 < aC) (hν : 0 ≤ ν) :
    IsLeast (phiQ ν Q '' Ici aC) (2 * mCharged ν Q aC) ∧
      ∀ b, aC ≤ b → phiQ ν Q b = 2 * mCharged ν Q aC → b = bStar ν Q aC := by
  have h2 : 2 * mCharged ν Q aC = phiQ ν Q (bStar ν Q aC) := by unfold mCharged; ring
  refine ⟨⟨⟨bStar ν Q aC, le_max_left _ _, h2.symm⟩, ?_⟩, fun b hb heq => ?_⟩
  · rintro y ⟨b, hb, rfl⟩
    rw [h2]; exact phiQ_bStar_le haC hν hb
  · by_contra hne
    have := phiQ_bStar_lt haC hν hb hne
    rw [h2] at heq; linarith

theorem bStar_pos (haC : 0 < aC) : 0 < bStar ν Q aC := lt_of_lt_of_le haC (le_max_left _ _)

theorem mCharged_pos (haC : 0 < aC) (hν : 0 ≤ ν) : 0 < mCharged ν Q aC := by
  have := bStar_pos (ν := ν) (Q := Q) haC
  unfold mCharged phiQ; positivity

/-- `m_{ν,Q}(a∘) ≥ m_ν(a∘)`: charge only raises the threshold. -/
theorem mν_le_mCharged (haC : 0 < aC) (hν : 0 ≤ ν) : mν ν aC ≤ mCharged ν Q aC := by
  have hb := bStar_pos (ν := ν) (Q := Q) haC
  have hle : aC ≤ bStar ν Q aC := le_max_left _ _
  have h3 : ν * aC ^ 3 ≤ ν * bStar ν Q aC ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ haC.le hle 3) hν
  have : 0 ≤ Q ^ 2 / bStar ν Q aC := by positivity
  unfold mCharged phiQ mν; linarith

/-- Below the extremal radius `b_* = a∘`. -/
theorem bStar_of_le (hν : 0 ≤ ν) (hQ : 0 ≤ Q) (hQa : Q ≤ aC) : bStar ν Q aC = aC :=
  max_eq_left (le_trans (ae_le hν hQ) hQa)

/-- **Sub-extremal mass**: for `Q ≤ a∘`, `2 m_{ν,Q}(a∘) = a∘ + νa∘³ + Q²/a∘`. -/
theorem mCharged_subextremal (hν : 0 ≤ ν) (hQ : 0 ≤ Q) (hQa : Q ≤ aC) :
    2 * mCharged ν Q aC = aC + ν * aC ^ 3 + Q ^ 2 / aC := by
  unfold mCharged; rw [bStar_of_le hν hQ hQa]; unfold phiQ; ring

/-- Without charge, `m_{ν,0} = m_ν`. -/
theorem mCharged_uncharged (haC : 0 < aC) (hν : 0 ≤ ν) : mCharged ν 0 aC = mν ν aC := by
  have := mCharged_subextremal (Q := 0) (aC := aC) hν le_rfl haC.le
  rw [show (0:ℝ) ^ 2 / aC = 0 by simp] at this
  unfold mν; linarith

/-- `m_{ν,Q}` is continuous in `a∘ > 0` (used for the limit passages of `BondiAdS`). -/
theorem continuousAt_mCharged (haC : 0 < aC) : ContinuousAt (mCharged ν Q) aC := by
  have hc : ContinuousAt (fun x => max x (ae ν Q)) aC :=
    (continuous_id.max continuous_const).continuousAt
  have hne : max aC (ae ν Q) ≠ 0 := (lt_of_lt_of_le haC (le_max_left _ _)).ne'
  have : mCharged ν Q = fun x =>
      (max x (ae ν Q) + ν * max x (ae ν Q) ^ 3 + Q ^ 2 / max x (ae ν Q)) / 2 := by
    funext x; rfl
  rw [this]
  exact ((hc.add ((hc.pow 3).const_mul ν)).add (continuousAt_const.div hc hne)).div_const 2

end Extremal

/-! ## The restarted comparison and `thm:charge` -/

/-- **Flux conservation and Cauchy–Schwarz on an affine level** (ll. 1278–1281): if
`⟨r²P⟩ = Q`, `0 ≤ r ≤ s + u` and `⟨u²⟩ = U₂²`, then `⟨r²P²⟩ ≥ Q²/⟨r²⟩ ≥ Q²/(s + U₂)²`. -/
theorem level_flux_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r u Pm : Ω → ℝ} {Q s U₂ : ℝ} (hs : 0 ≤ s) (hU : 0 < U₂) (hr0 : ∀ ω, 0 ≤ r ω)
    (hru : ∀ ω, r ω ≤ s + u ω)
    (i_r2 : Integrable (fun ω => r ω ^ 2) P) (i_r2P : Integrable (fun ω => r ω ^ 2 * Pm ω) P)
    (i_r2P2 : Integrable (fun ω => r ω ^ 2 * Pm ω ^ 2) P) (i_u : Integrable u P)
    (i_u2 : Integrable (fun ω => u ω ^ 2) P) (hU2 : ∫ ω, u ω ^ 2 ∂P = U₂ ^ 2)
    (hflux : ∫ ω, r ω ^ 2 * Pm ω ∂P = Q) :
    Q ^ 2 / (s + U₂) ^ 2 ≤ ∫ ω, r ω ^ 2 * Pm ω ^ 2 ∂P := by
  set M := ∫ ω, r ω ^ 2 ∂P
  set N := (s + U₂) ^ 2
  set X := ∫ ω, r ω ^ 2 * Pm ω ^ 2 ∂P
  have hN : 0 < N := by positivity
  -- `⟨u⟩ ≤ U₂`
  have hu1 : ∫ ω, u ω ∂P ≤ U₂ := by
    have h0 : 0 ≤ ∫ ω, (u ω - U₂) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have hA : Integrable (fun ω => u ω ^ 2 - 2 * U₂ * u ω) P := i_u2.sub (i_u.const_mul _)
    have e : ∫ ω, (u ω - U₂) ^ 2 ∂P = ∫ ω, u ω ^ 2 ∂P - 2 * U₂ * ∫ ω, u ω ∂P + U₂ ^ 2 := by
      have : (fun ω => (u ω - U₂) ^ 2) = fun ω => (u ω ^ 2 - 2 * U₂ * u ω) + U₂ ^ 2 := by
        funext ω; ring
      rw [this, integral_add hA (integrable_const _), integral_sub i_u2 (i_u.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [e, hU2] at h0
    nlinarith
  -- `⟨r²⟩ ≤ (s + U₂)²`
  have hM : M ≤ N := by
    have hB : Integrable (fun ω => s ^ 2 + 2 * s * u ω) P :=
      (integrable_const _).add (i_u.const_mul _)
    have hsq : Integrable (fun ω => (s ^ 2 + 2 * s * u ω) + u ω ^ 2) P := hB.add i_u2
    have hle : M ≤ ∫ ω, ((s ^ 2 + 2 * s * u ω) + u ω ^ 2) ∂P :=
      integral_mono i_r2 hsq (fun ω => by
        have := pow_le_pow_left₀ (hr0 ω) (hru ω) 2
        show r ω ^ 2 ≤ s ^ 2 + 2 * s * u ω + u ω ^ 2
        nlinarith)
    rw [integral_add hB i_u2, integral_add (integrable_const _) (i_u.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hU2] at hle
    have := mul_le_mul_of_nonneg_left hu1 (by positivity : (0:ℝ) ≤ 2 * s)
    show M ≤ (s + U₂) ^ 2
    nlinarith
  -- `0 ≤ ⟨r²(P - λ)²⟩ = X - 2λQ + λ²M`
  have key : ∀ l : ℝ, 0 ≤ X - 2 * l * Q + l ^ 2 * M := fun l => by
    have h0 : 0 ≤ ∫ ω, r ω ^ 2 * (Pm ω - l) ^ 2 ∂P := integral_nonneg fun ω => by positivity
    have hA : Integrable (fun ω => r ω ^ 2 * Pm ω ^ 2 - 2 * l * (r ω ^ 2 * Pm ω)) P :=
      i_r2P2.sub (i_r2P.const_mul _)
    have : (fun ω => r ω ^ 2 * (Pm ω - l) ^ 2) =
        fun ω => (r ω ^ 2 * Pm ω ^ 2 - 2 * l * (r ω ^ 2 * Pm ω)) + l ^ 2 * r ω ^ 2 := by
      funext ω; ring
    rw [this, integral_add hA (i_r2.const_mul _), integral_sub i_r2P2 (i_r2P.const_mul _),
      integral_const_mul, integral_const_mul, hflux] at h0
    exact h0
  have h1 := key (Q / N)
  have h2 : (Q / N) ^ 2 * M ≤ (Q / N) ^ 2 * N := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
  have e1 : 2 * (Q / N) * Q = 2 * (Q ^ 2 / N) := by ring
  have e2 : (Q / N) ^ 2 * N = Q ^ 2 / N := by field_simp
  linarith

/-- `∫_0^{s_*} Q²/(s + U₂)² ds = Q²(1/U₂ - 1/(U₂ + s_*))`. -/
theorem restart_integral {Q U₂ sst : ℝ} (hU : 0 < U₂) (hs : 0 ≤ sst) :
    ∫ s in (0:ℝ)..sst, Q ^ 2 / (s + U₂) ^ 2 = Q ^ 2 * (1 / U₂ - 1 / (U₂ + sst)) := by
  have hd : ∀ s ∈ uIcc (0:ℝ) sst, HasDerivAt (fun s => -(Q ^ 2) * (s + U₂)⁻¹)
      (Q ^ 2 / (s + U₂) ^ 2) s := by
    intro s hs'
    rw [uIcc_of_le hs] at hs'
    have hne : s + U₂ ≠ 0 := by linarith [hs'.1]
    have := (((hasDerivAt_id' s).add_const U₂).inv hne).const_mul (-(Q ^ 2))
    convert this using 1; field_simp
  have hc : ContinuousOn (fun s => Q ^ 2 / (s + U₂) ^ 2) (uIcc 0 sst) := fun s hs' => by
    rw [uIcc_of_le hs] at hs'
    have hne : (s + U₂) ^ 2 ≠ 0 := by have : 0 < s + U₂ := by linarith [hs'.1]
                                      positivity
    exact (continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
      hne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
  field_simp; ring

/-- **The restarted comparison (`eq:restart` ⟹ `eq:chargedsharp`, ll. 1256–1273).** From
`2𝓔_* - ⟨r_i²p₀⟩ = ⟨u⟩ + ∫_0^∞ ⟨𝒲⟩` (`eq:flat`), the restarted bound
`⟨u⟩ + s_* + ∫_{s_*}^∞ ⟨𝒲⟩ ≥ 2Q` for every `s_* ≥ 0`, and `⟨𝒲⟩ ≥ Q²/(s + U₂)²` on the
discarded levels, the choice `s_* = (Q - U₂)₊` gives `2𝓔_* - ⟨r_i²p₀⟩ ≥ 2Q + (Q - U₂)₊²/U₂`. -/
theorem restart_bound {Wbar : ℝ → ℝ} {Q U₂ uavg Ep : ℝ} (hU : 0 < U₂)
    (hW : IntegrableOn Wbar (Ioi 0)) (hflat : Ep = uavg + ∫ s in Ioi 0, Wbar s)
    (hrestart : ∀ sst, 0 ≤ sst → 2 * Q ≤ uavg + sst + ∫ s in Ioi sst, Wbar s)
    (hflux : ∀ s, 0 ≤ s → Q ^ 2 / (s + U₂) ^ 2 ≤ Wbar s) :
    2 * Q + (max 0 (Q - U₂)) ^ 2 / U₂ ≤ Ep := by
  set sst := max 0 (Q - U₂) with hsst
  have hs0 : 0 ≤ sst := le_max_left _ _
  have hsplit := intervalIntegral.integral_interval_add_Ioi hW (hW.mono_set (Ioi_subset_Ioi hs0))
  have hWi : IntervalIntegrable Wbar volume 0 sst :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).2 (hW.mono_set Ioc_subset_Ioi_self)
  have hcont : ContinuousOn (fun s => Q ^ 2 / (s + U₂) ^ 2) (Icc 0 sst) := fun s hs' => by
    have hne : (s + U₂) ^ 2 ≠ 0 := by have : 0 < s + U₂ := by linarith [hs'.1]
                                      positivity
    exact (continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
      hne).continuousWithinAt
  have hint : Q ^ 2 * (1 / U₂ - 1 / (U₂ + sst)) ≤ ∫ s in (0:ℝ)..sst, Wbar s := by
    rw [← restart_integral hU hs0]
    exact intervalIntegral.integral_mono_on hs0 (hcont.intervalIntegrable_of_Icc hs0) hWi
      (fun s hs' => hflux s hs'.1)
  have hrs := hrestart sst hs0
  have hE : Ep ≥ 2 * Q - sst + Q ^ 2 * (1 / U₂ - 1 / (U₂ + sst)) := by
    rw [hflat, ← hsplit]; linarith
  rcases le_or_gt Q U₂ with h | h
  · have : sst = 0 := max_eq_left (by linarith)
    rw [this] at hE ⊢
    have : (0:ℝ) ^ 2 / U₂ = 0 := by simp
    rw [this]; simp at hE; linarith
  · have hsv : sst = Q - U₂ := max_eq_right (by linarith)
    rw [hsv] at hE ⊢
    have hQ : 0 < Q := lt_trans hU h
    have e1 : 2 * Q - (Q - U₂) + Q ^ 2 * (1 / U₂ - 1 / (U₂ + (Q - U₂))) =
        2 * Q + (Q - U₂) ^ 2 / U₂ := by field_simp; ring
    linarith

/-- **The three leading terms of `eq:chargedsharp` dominate `2m_{ν,Q}(a∘)`** when `a∘ ≤ Q`, for
every `U₂ ≥ a∘` (both `U₂ ≤ Q` and `U₂ ≥ Q`). -/
theorem three_terms_ge {ν Q aC U₂ : ℝ} (haC : 0 < aC) (hν : 0 ≤ ν) (haQ : aC ≤ Q)
    (hU : aC ≤ U₂) : 2 * mCharged ν Q aC ≤ 2 * Q + (max 0 (Q - U₂)) ^ 2 / U₂ + ν * U₂ ^ 3 := by
  have hU0 : 0 < U₂ := lt_of_lt_of_le haC hU
  have hQ0 : 0 < Q := lt_of_lt_of_le haC haQ
  rw [show 2 * mCharged ν Q aC = phiQ ν Q (bStar ν Q aC) by unfold mCharged; ring]
  rcases le_total U₂ Q with h | h
  · rw [max_eq_right (by linarith)]
    have : 2 * Q + (Q - U₂) ^ 2 / U₂ + ν * U₂ ^ 3 = phiQ ν Q U₂ := by
      unfold phiQ; field_simp; ring
    rw [this]; exact phiQ_bStar_le haC hν hU
  · rw [max_eq_left (by linarith)]
    have e : phiQ ν Q Q = 2 * Q + ν * Q ^ 3 := by unfold phiQ; field_simp; ring
    have h3 : ν * Q ^ 3 ≤ ν * U₂ ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ0.le h 3) hν
    have := phiQ_bStar_le (Q := Q) haC hν haQ
    rw [e] at this
    have : (0:ℝ) ^ 2 / U₂ = 0 := by simp
    linarith

/-- For `ν > 0`, equality in `three_terms_ge` forces `U₂ = b_*`. -/
theorem three_terms_eq {ν Q aC U₂ : ℝ} (haC : 0 < aC) (hν : 0 < ν) (haQ : aC ≤ Q)
    (hU : aC ≤ U₂) (heq : 2 * Q + (max 0 (Q - U₂)) ^ 2 / U₂ + ν * U₂ ^ 3 = 2 * mCharged ν Q aC) :
    U₂ = bStar ν Q aC := by
  have hU0 : 0 < U₂ := lt_of_lt_of_le haC hU
  have hQ0 : 0 < Q := lt_of_lt_of_le haC haQ
  have hmin := (mCharged_isLeast (Q := Q) haC hν.le).2
  rcases le_or_gt U₂ Q with h | h
  · rw [max_eq_right (by linarith)] at heq
    have : 2 * Q + (Q - U₂) ^ 2 / U₂ + ν * U₂ ^ 3 = phiQ ν Q U₂ := by
      unfold phiQ; field_simp; ring
    exact hmin U₂ hU (by rw [← this, heq])
  · exfalso
    rw [max_eq_left (by linarith)] at heq
    have e : phiQ ν Q Q = 2 * Q + ν * Q ^ 3 := by unfold phiQ; field_simp; ring
    have h3 : ν * Q ^ 3 < ν * U₂ ^ 3 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hQ0.le (by norm_num)) hν
    have := (mCharged_isLeast (Q := Q) haC hν.le).1.2 ⟨Q, haQ, rfl⟩
    rw [e] at this
    have : (0:ℝ) ^ 2 / U₂ = 0 := by simp
    linarith

/-- The data of `thm:charge` in one uniformization: `eq:balance` (with the volume term `𝓑 ≥ 0`),
`eq:flat` (with the appended Maxwell integral), the flat price `eq:flatprice` for every
`ϑ_* ∈ [0, 1]` (from `eq:chidentity`, see `flatprice_of_chidentity`), the restarted comparison
`eq:restart` and the flux bound on the discarded levels (see `level_flux_bound`). The average
`⟨𝒲⟩` of `𝒲 = |w|_h² + r²e` over the affine level `s` is `Wbar s`. -/
structure ChargedData where
  aC : ℝ
  Q : ℝ
  ν : ℝ
  /-- the charged observed energy `𝓔_ch` of `eq:chobs` -/
  En : ℝ
  /-- `2𝓔_*` of `eq:flat`, including the appended Maxwell integral -/
  Estar2 : ℝ
  /-- `⟨r_i² p₀⟩` -/
  ri2p0 : ℝ
  /-- `⟨u⟩` -/
  uavg : ℝ
  /-- `U₂ = ⟨u²⟩^{1/2}` -/
  U₂ : ℝ
  /-- the volume term `𝓑 = ⟨u³⟩ - U₂³ + 3⟨∫((s+u)² - r²)⟩` -/
  Bvol : ℝ
  Wbar : ℝ → ℝ
  haC : 0 < aC
  hQ : 0 ≤ Q
  hν : 0 ≤ ν
  /-- `⟨u²⟩ ≥ a∘²` (from `u ≥ r_i`) -/
  hU₂ : aC ≤ U₂
  hp0 : 0 ≤ ri2p0
  hB : 0 ≤ Bvol
  /-- `eq:balance` -/
  balance : 2 * En = Estar2 + ν * (U₂ ^ 3 + Bvol)
  /-- `eq:flat` -/
  flat : Estar2 - ri2p0 = uavg + ∫ s in Ioi 0, Wbar s
  int_W : IntegrableOn Wbar (Ioi 0)
  /-- `eq:flatprice` -/
  flatprice : ∀ ϑ, 0 ≤ ϑ → ϑ ≤ 1 → (1 - ϑ ^ 2) * aC + 2 * ϑ * Q ≤ Estar2 - ri2p0
  /-- `eq:restart` -/
  restart : ∀ sst, 0 ≤ sst → 2 * Q ≤ uavg + sst + ∫ s in Ioi sst, Wbar s
  /-- conservation of the electric flux and Cauchy–Schwarz on each level -/
  flux : ∀ s, 0 ≤ s → Q ^ 2 / (s + U₂) ^ 2 ≤ Wbar s

namespace ChargedData

variable (X : ChargedData)

/-- **`eq:chargedsharp`**:
`2𝓔_ch ≥ 2Q + (Q - U₂)₊²/U₂ + νU₂³ + ⟨r_i²p₀⟩ + ν𝓑`. -/
theorem chargedsharp :
    2 * X.Q + (max 0 (X.Q - X.U₂)) ^ 2 / X.U₂ + X.ν * X.U₂ ^ 3 + X.ri2p0 + X.ν * X.Bvol ≤
      2 * X.En := by
  have hU := lt_of_lt_of_le X.haC X.hU₂
  have h := restart_bound hU X.int_W X.flat X.restart X.flux
  have := X.balance
  nlinarith

/-- **`thm:charge`, energy bound in one frame**: `𝓔_ch ≥ m_{ν,Q}(a∘)`. For `Q ≤ a∘` the flat
price at `ϑ_* = Q/a∘` and the volume term suffice; for `Q ≥ a∘` the restarted comparison. -/
theorem energy_ge : mCharged X.ν X.Q X.aC ≤ X.En := by
  have haC := X.haC
  have hν := X.hν
  have hQ := X.hQ
  have hU0 : 0 < X.U₂ := lt_of_lt_of_le haC X.hU₂
  have h3 : X.ν * X.aC ^ 3 ≤ X.ν * X.U₂ ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ haC.le X.hU₂ 3) hν
  have hνB : 0 ≤ X.ν * X.Bvol := mul_nonneg hν X.hB
  rcases le_total X.Q X.aC with h | h
  · have hfp := X.flatprice (X.Q / X.aC) (by positivity) (by rw [div_le_one haC]; exact h)
    have e : (1 - (X.Q / X.aC) ^ 2) * X.aC + 2 * (X.Q / X.aC) * X.Q = X.aC + X.Q ^ 2 / X.aC := by
      field_simp; ring
    rw [e] at hfp
    have hm := mCharged_subextremal hν hQ h
    have := X.balance
    have := X.hp0
    nlinarith
  · have h1 := X.chargedsharp
    have h2 := three_terms_ge haC hν h X.hU₂
    have := X.hp0
    linarith

/-- **Finite equality forces `a∘ ≥ a_e` (`ν > 0`).** If `𝓔_ch = m_{ν,Q}(a∘)` then the chain in
`eq:chargedsharp` is tight, so `𝓑 = 0` and `U₂ = b_*`; the power-mean equality behind `𝓑 = 0`
(`u` constant and `r = s + u`, hence `U₂ = a∘`, the hypothesis `rigid`) gives `b_* = a∘`. -/
theorem extremal_of_equality (hν : 0 < X.ν) (heq : X.En = mCharged X.ν X.Q X.aC)
    (rigid : X.Bvol = 0 → X.U₂ = X.aC) : ae X.ν X.Q ≤ X.aC := by
  rcases le_total X.Q X.aC with h | h
  · exact le_trans (ae_le hν.le X.hQ) h
  · have h1 := X.chargedsharp
    have h2 := three_terms_ge X.haC hν.le h X.hU₂
    have hp := X.hp0
    have hνB : 0 ≤ X.ν * X.Bvol := mul_nonneg hν.le X.hB
    have hB0 : X.ν * X.Bvol = 0 := by linarith
    have hB : X.Bvol = 0 := (mul_eq_zero.1 hB0).resolve_left hν.ne'
    have hval : 2 * X.Q + (max 0 (X.Q - X.U₂)) ^ 2 / X.U₂ + X.ν * X.U₂ ^ 3 =
        2 * mCharged X.ν X.Q X.aC := by linarith
    have hU := three_terms_eq X.haC hν h X.hU₂ hval
    rw [rigid hB] at hU
    have : X.aC = max X.aC (ae X.ν X.Q) := hU
    rw [this]; exact le_max_right _ _

end ChargedData

/-- **`thm:charge`, `eq:chineq`**: if in every boosted frame `v` the charged observation is
described by a `ChargedData` record with the same `a∘, Q, ν`, then
`𝓔_ch ≥ √(|𝐃_ch|² + m_{ν,Q}(a∘)²)`. -/
theorem charged_penrose {En aC Q ν : ℝ} {Dv : E3} (haC : 0 < aC) (hν : 0 ≤ ν)
    (X : E3 → ChargedData)
    (hX : ∀ v, ‖v‖ < 1 → (X v).aC = aC ∧ (X v).Q = Q ∧ (X v).ν = ν ∧
      (X v).En = boostedEnergy En Dv v) :
    Real.sqrt (‖Dv‖ ^ 2 + mCharged ν Q aC ^ 2) ≤ En := by
  apply lorentz_invariant_mass_bound (mCharged_pos haC hν)
  intro v hv
  obtain ⟨h1, h2, h3, h4⟩ := hX v hv
  have hb := (X v).energy_ge
  rw [h1, h2, h3, h4] at hb
  have hs : 0 < Real.sqrt (1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
  unfold boostedEnergy at hb
  rw [le_div_iff₀ hs] at hb
  linarith

/-! ### Radial Reissner–Nordström data inhabit `ChargedData` -/

/-- `∫_T^∞ Q²/(s + a∘)² ds = Q²/(T + a∘)`. -/
lemma integral_Ioi_coulomb {Q aC T : ℝ} (h : 0 < T + aC) :
    IntegrableOn (fun s => Q ^ 2 / (s + aC) ^ 2) (Ioi T) ∧
      ∫ s in Ioi T, Q ^ 2 / (s + aC) ^ 2 = Q ^ 2 / (T + aC) := by
  have h0 := integral_Ioi_shift_inv_pow 0 h
  have e : (fun s => Q ^ 2 / (s + aC) ^ 2) = fun s => Q ^ 2 * (1 / (s + aC) ^ (0 + 2)) := by
    funext s; ring
  rw [e]
  refine ⟨h0.1.const_mul _, ?_⟩
  rw [integral_const_mul, h0.2]; push_cast; ring

/-- **Radial Reissner–Nordström data**: `u ≡ r_i ≡ a∘`, `r = s + a∘`, `P = Q/r²`, `⟨𝒲⟩ = Q²/r²`,
`p₀ = 0`, `𝓑 = 0`; then `2𝓔_ch = a∘ + Q²/a∘ + νa∘³`, for every `a∘ > 0`, `Q ≥ 0`, `ν ≥ 0`. -/
theorem exists_chargedData_radial {aC Q ν : ℝ} (haC : 0 < aC) (hQ : 0 ≤ Q) (hν : 0 ≤ ν) :
    ∃ X : ChargedData, X.aC = aC ∧ X.Q = Q ∧ X.ν = ν ∧ X.U₂ = aC ∧
      2 * X.En = aC + Q ^ 2 / aC + ν * aC ^ 3 := by
  have hI := fun T (hT : 0 ≤ T) => integral_Ioi_coulomb (Q := Q) (aC := aC) (T := T)
    (by linarith)
  refine ⟨{
      aC := aC, Q := Q, ν := ν, En := (aC + Q ^ 2 / aC + ν * aC ^ 3) / 2,
      Estar2 := aC + Q ^ 2 / aC, ri2p0 := 0, uavg := aC, U₂ := aC, Bvol := 0,
      Wbar := fun s => Q ^ 2 / (s + aC) ^ 2, haC := haC, hQ := hQ, hν := hν, hU₂ := le_rfl,
      hp0 := le_rfl, hB := le_rfl,
      balance := by ring,
      flat := by rw [(hI 0 le_rfl).2]; ring,
      int_W := (hI 0 le_rfl).1,
      flatprice := fun ϑ _ _ => by
        rw [sub_zero, ← sub_nonneg]
        have : aC + Q ^ 2 / aC - ((1 - ϑ ^ 2) * aC + 2 * ϑ * Q) = (ϑ * aC - Q) ^ 2 / aC := by
          field_simp; ring
        rw [this]; positivity,
      restart := fun sst hs => by
        rw [(hI sst hs).2, ← sub_nonneg]
        have hx : 0 < sst + aC := by linarith
        have : aC + sst + Q ^ 2 / (sst + aC) - 2 * Q = (sst + aC - Q) ^ 2 / (sst + aC) := by
          field_simp; ring
        rw [this]; positivity,
      flux := fun s _ => le_rfl }, rfl, rfl, rfl, rfl, by ring⟩

/-- **Sub-extremal witness with saturation**: for `0 < Q ≤ a∘` the radial data attain
`𝓔_ch = m_{ν,Q}(a∘)`, so the bound of `ChargedData.energy_ge` is sharp there. -/
theorem exists_chargedData_subextremal :
    ∃ X : ChargedData, 0 < X.Q ∧ X.Q < X.aC ∧ 0 < X.ν ∧ X.En = mCharged X.ν X.Q X.aC := by
  obtain ⟨X, h1, h2, h3, -, h5⟩ := exists_chargedData_radial (aC := 1) (Q := 1 / 2) (ν := 1)
    one_pos (by norm_num) zero_le_one
  refine ⟨X, by rw [h2]; norm_num, by rw [h1, h2]; norm_num, by rw [h3]; norm_num, ?_⟩
  have hm := mCharged_subextremal (ν := 1) (Q := 1 / 2) (aC := 1) zero_le_one (by norm_num)
    (by norm_num)
  rw [h1, h2, h3]; linarith

/-- **Overcharged witness**: `a∘ = 1/2 < a_e = 1 < Q = 2` at `ν = 1` (`1 + 3 = 2²`). -/
theorem exists_chargedData_overcharged :
    ∃ X : ChargedData, X.aC < ae X.ν X.Q ∧ ae X.ν X.Q < X.Q ∧ ae X.ν X.Q = 1 := by
  obtain ⟨X, h1, h2, h3, -, -⟩ := exists_chargedData_radial (aC := 1 / 2) (Q := 2) (ν := 1)
    (by norm_num) (by norm_num) zero_le_one
  have hae : ae 1 2 = 1 := (ae_unique zero_le_one zero_le_one (by norm_num)).symm
  refine ⟨X, ?_, ?_, ?_⟩
  · rw [h1, h2, h3, hae]; norm_num
  · rw [h2, h3, hae]; norm_num
  · rw [h2, h3, hae]

/-! ### Sharpness below the extremal radius (ll. 1284–1296) -/

/-- A convex cutoff: `χ(0) = 1`, `0 ≤ χ ≤ 1` on `[0, ∞)`, `χ = 0` on `[1, ∞)`, `χ' ≤ 0`,
`χ'' ≥ 0`, with `χ'` and `χ''` its first two derivatives. -/
structure ConvexCutoff where
  χ : ℝ → ℝ
  χ' : ℝ → ℝ
  χ'' : ℝ → ℝ
  hχ : ∀ x, HasDerivAt χ (χ' x) x
  hχ' : ∀ x, HasDerivAt χ' (χ'' x) x
  zero : χ 0 = 1
  nonneg : ∀ x, 0 ≤ x → 0 ≤ χ x
  le_one : ∀ x, 0 ≤ x → χ x ≤ 1
  vanish : ∀ x, 1 ≤ x → χ x = 0
  anti : ∀ x, χ' x ≤ 0
  convex : ∀ x, 0 ≤ χ'' x

namespace ConvexCutoff

variable (C : ConvexCutoff) {aC bS δ : ℝ}

/-- The layer radius `r_δ(s) = s + b_* - (b_* - a∘)χ(s/δ)`. -/
def rδ (aC bS δ s : ℝ) : ℝ := s + bS - (bS - aC) * C.χ (s / δ)

/-- `r_δ' = 1 - (b_* - a∘)χ'(s/δ)/δ`. -/
def rδ' (aC bS δ s : ℝ) : ℝ := 1 - (bS - aC) * C.χ' (s / δ) / δ

/-- `r_δ'' = -(b_* - a∘)χ''(s/δ)/δ²`. -/
def rδ'' (aC bS δ s : ℝ) : ℝ := -((bS - aC) * C.χ'' (s / δ) / δ ^ 2)

theorem hasDerivAt_rδ (s : ℝ) : HasDerivAt (C.rδ aC bS δ) (C.rδ' aC bS δ s) s := by
  have h := ((C.hχ (s / δ)).comp s ((hasDerivAt_id s).div_const δ)).const_mul (bS - aC)
  have := ((hasDerivAt_id s).add_const bS).sub h
  convert this using 1
  · funext y; simp [rδ]
  · unfold rδ'; simp; ring

theorem hasDerivAt_rδ' (s : ℝ) : HasDerivAt (C.rδ' aC bS δ) (C.rδ'' aC bS δ s) s := by
  have h := (((C.hχ' (s / δ)).comp s ((hasDerivAt_id s).div_const δ)).const_mul
    (bS - aC)).div_const δ
  have := (hasDerivAt_const s (1 : ℝ)).sub h
  convert this using 1
  · funext y; simp [rδ']
  · unfold rδ''; simp; ring

/-- The layer starts on the actual initial sphere: `r_δ(0) = a∘`. -/
theorem rδ_zero : C.rδ aC bS δ 0 = aC := by unfold rδ; rw [zero_div, C.zero]; ring

/-- `r_δ' ≥ 1`. -/
theorem one_le_rδ' (hδ : 0 < δ) (hab : aC ≤ bS) (s : ℝ) : 1 ≤ C.rδ' aC bS δ s := by
  unfold rδ'
  have : (bS - aC) * C.χ' (s / δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (C.anti _)
  have : (bS - aC) * C.χ' (s / δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hδ.le
  linarith

/-- `s + a∘ ≤ r_δ(s) ≤ s + b_*` for `s ≥ 0`. -/
theorem rδ_bounds (hδ : 0 < δ) (hab : aC ≤ bS) {s : ℝ} (hs : 0 ≤ s) :
    s + aC ≤ C.rδ aC bS δ s ∧ C.rδ aC bS δ s ≤ s + bS := by
  have h0 := C.nonneg (s / δ) (by positivity)
  have h1 := C.le_one (s / δ) (by positivity)
  unfold rδ
  constructor <;> nlinarith

/-- Beyond the layer `r_δ = s + b_*`. -/
theorem rδ_outer (hδ : 0 < δ) {s : ℝ} (hs : δ ≤ s) : C.rδ aC bS δ s = s + bS := by
  unfold rδ; rw [C.vanish _ (by rw [le_div_iff₀ hδ]; linarith)]; ring

/-- The remaining focusing density `j_N = -r_δ''/r_δ ≥ 0`. -/
theorem jN_nonneg (hδ : 0 < δ) (hab : aC ≤ bS) (haC : 0 < aC) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ -C.rδ'' aC bS δ s / C.rδ aC bS δ s := by
  have hr := (C.rδ_bounds hδ hab hs).1
  unfold rδ''
  have : 0 ≤ (bS - aC) * C.χ'' (s / δ) / δ ^ 2 :=
    div_nonneg (mul_nonneg (by linarith) (C.convex _)) (by positivity)
  rw [neg_neg]
  exact div_nonneg this (by linarith)

/-- The doubled observation on a round cut beyond the layer:
`b_* + Q²∫_0^∞ r_δ⁻² + νb_*³ + 3ν∫_0^δ((s + b_*)² - r_δ²)`. -/
def obs (aC bS Q ν δ : ℝ) : ℝ :=
  bS + Q ^ 2 * (∫ s in Ioi 0, 1 / C.rδ aC bS δ s ^ 2) + ν * bS ^ 3 +
    3 * ν * ∫ s in (0:ℝ)..δ, ((s + bS) ^ 2 - C.rδ aC bS δ s ^ 2)

theorem continuous_rδ : Continuous (C.rδ aC bS δ) :=
  continuous_iff_continuousAt.2 fun s => (C.hasDerivAt_rδ s).continuousAt

/-- Two-sided bounds on the doubled observation of the layer family. -/
theorem obs_bounds {Q ν δ : ℝ} (haC : 0 < aC) (hab : aC ≤ bS) (hν : 0 ≤ ν) (hδ : 0 < δ) :
    bS + Q ^ 2 / (δ + bS) + ν * bS ^ 3 ≤ C.obs aC bS Q ν δ ∧
      C.obs aC bS Q ν δ ≤ bS + Q ^ 2 * (δ / aC ^ 2 + 1 / (δ + bS)) + ν * bS ^ 3 +
        3 * ν * (δ * (δ + bS) ^ 2) := by
  have hb : 0 < bS := lt_of_lt_of_le haC hab
  have hrpos : ∀ s, 0 ≤ s → 0 < C.rδ aC bS δ s := fun s hs => by
    linarith [(C.rδ_bounds hδ hab hs).1]
  have hcont : ContinuousOn (fun s => 1 / C.rδ aC bS δ s ^ 2) (Ici 0) := fun s hs =>
    (continuousAt_const.div ((C.continuous_rδ.continuousAt).pow 2)
      (pow_ne_zero 2 (hrpos s hs).ne')).continuousWithinAt
  have hmaj := (integral_Ioi_shift_inv_pow 0 (T := 0) (u := aC) (by linarith)).1
  have hint : IntegrableOn (fun s => 1 / C.rδ aC bS δ s ^ 2) (Ioi 0) := by
    refine hmaj.mono' ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) => ?_)
    have hr := (C.rδ_bounds hδ hab hs.le).1
    have hr0 := hrpos s hs.le
    rw [Real.norm_of_nonneg (by positivity), zero_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hr 2)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hint
    (hint.mono_set (Ioi_subset_Ioi hδ.le))
  have hout : ∫ s in Ioi δ, 1 / C.rδ aC bS δ s ^ 2 = 1 / (δ + bS) := by
    have h0 := integral_Ioi_shift_inv_pow 0 (T := δ) (u := bS) (by linarith)
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s => 1 / (s + bS) ^ (0 + 2))
      (fun s (hs : δ < s) => by simp only [C.rδ_outer hδ hs.le])]
    rw [h0.2]; push_cast; ring
  have hii : IntervalIntegrable (fun s => 1 / C.rδ aC bS δ s ^ 2) volume 0 δ :=
    (hcont.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc hδ.le
  have hin0 : 0 ≤ ∫ s in (0:ℝ)..δ, 1 / C.rδ aC bS δ s ^ 2 :=
    intervalIntegral.integral_nonneg hδ.le fun s hs => by
      have := hrpos s hs.1; positivity
  have hin1 : ∫ s in (0:ℝ)..δ, 1 / C.rδ aC bS δ s ^ 2 ≤ δ / aC ^ 2 := by
    have := intervalIntegral.integral_mono_on hδ.le hii intervalIntegrable_const
      (fun s (hs : s ∈ Icc 0 δ) => show 1 / C.rδ aC bS δ s ^ 2 ≤ 1 / aC ^ 2 from
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ haC.le (by linarith [(C.rδ_bounds hδ hab hs.1).1, hs.1]) 2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have e : (δ - 0) * (1 / aC ^ 2) = δ / aC ^ 2 := by ring
    linarith
  have hvc : ContinuousOn (fun s => (s + bS) ^ 2 - C.rδ aC bS δ s ^ 2) (Icc 0 δ) :=
    (((continuous_id.add continuous_const).pow 2).sub (C.continuous_rδ.pow 2)).continuousOn
  have hv0 : 0 ≤ ∫ s in (0:ℝ)..δ, ((s + bS) ^ 2 - C.rδ aC bS δ s ^ 2) :=
    intervalIntegral.integral_nonneg hδ.le fun s hs => by
      obtain ⟨h1, h2⟩ := C.rδ_bounds hδ hab hs.1
      have : C.rδ aC bS δ s ^ 2 ≤ (s + bS) ^ 2 := pow_le_pow_left₀ (by linarith [hs.1]) h2 2
      linarith
  have hv1 : ∫ s in (0:ℝ)..δ, ((s + bS) ^ 2 - C.rδ aC bS δ s ^ 2) ≤ δ * (δ + bS) ^ 2 := by
    have := intervalIntegral.integral_mono_on hδ.le
      (hvc.intervalIntegrable_of_Icc (μ := volume) hδ.le)
      intervalIntegrable_const (fun s (hs : s ∈ Icc 0 δ) => show
        (s + bS) ^ 2 - C.rδ aC bS δ s ^ 2 ≤ (δ + bS) ^ 2 by
        have := sq_nonneg (C.rδ aC bS δ s)
        have : (s + bS) ^ 2 ≤ (δ + bS) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) 2
        linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have e : (δ - 0) * (δ + bS) ^ 2 = δ * (δ + bS) ^ 2 := by ring
    linarith
  have hQ2 := sq_nonneg Q
  unfold obs
  rw [← hsplit, hout]
  constructor
  · have : Q ^ 2 / (δ + bS) ≤ Q ^ 2 * ((∫ s in (0:ℝ)..δ, 1 / C.rδ aC bS δ s ^ 2) + 1 / (δ + bS)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by linarith) hQ2
    have : 0 ≤ 3 * ν * ∫ s in (0:ℝ)..δ, ((s + bS) ^ 2 - C.rδ aC bS δ s ^ 2) := by positivity
    linarith
  · have : Q ^ 2 * ((∫ s in (0:ℝ)..δ, 1 / C.rδ aC bS δ s ^ 2) + 1 / (δ + bS)) ≤
        Q ^ 2 * (δ / aC ^ 2 + 1 / (δ + bS)) :=
      mul_le_mul_of_nonneg_left (by linarith) hQ2
    have : 3 * ν * ∫ s in (0:ℝ)..δ, ((s + bS) ^ 2 - C.rδ aC bS δ s ^ 2) ≤
        3 * ν * (δ * (δ + bS) ^ 2) := mul_le_mul_of_nonneg_left hv1 (by positivity)
    linarith

/-- **Sharpness below the extremal radius**: the doubled observation of the convex-layer family
tends to `b_* + Q²/b_* + νb_*³` as `δ ↓ 0`. -/
theorem tendsto_obs {Q ν : ℝ} (haC : 0 < aC) (hab : aC ≤ bS) (hν : 0 ≤ ν) :
    Tendsto (fun δ => C.obs aC bS Q ν δ) (𝓝[>] 0) (𝓝 (bS + Q ^ 2 / bS + ν * bS ^ 3)) := by
  have hb : 0 < bS := lt_of_lt_of_le haC hab
  set L := fun δ : ℝ => bS + Q ^ 2 / (δ + bS) + ν * bS ^ 3
  set U := fun δ : ℝ => bS + Q ^ 2 * (δ / aC ^ 2 + 1 / (δ + bS)) + ν * bS ^ 3 +
    3 * ν * (δ * (δ + bS) ^ 2)
  have hL : Tendsto L (𝓝[>] 0) (𝓝 (bS + Q ^ 2 / bS + ν * bS ^ 3)) := by
    have hc : ContinuousAt L 0 := by
      apply ContinuousAt.add _ continuousAt_const
      exact continuousAt_const.add (continuousAt_const.div (continuousAt_id.add continuousAt_const)
        (by simp; exact hb.ne'))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    simp only [L]; ring
  have hU : Tendsto U (𝓝[>] 0) (𝓝 (bS + Q ^ 2 / bS + ν * bS ^ 3)) := by
    have hc : ContinuousAt U 0 := by
      have h1 : ContinuousAt (fun δ : ℝ => 1 / (δ + bS)) 0 :=
        continuousAt_const.div (continuousAt_id.add continuousAt_const) (by simp; exact hb.ne')
      exact (((continuousAt_const.add (continuousAt_const.mul
        ((continuousAt_id.div_const _).add h1))).add continuousAt_const).add
        (continuousAt_const.mul (continuousAt_id.mul
          ((continuousAt_id.add continuousAt_const).pow 2))))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    simp only [U]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (C.obs_bounds haC hab hν hδ).1
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (C.obs_bounds haC hab hν hδ).2

end ConvexCutoff

/-- **Overcharged sharpness (`a_e > a∘`)**: with `b_* = max(a∘, a_e)` the convex-layer family has
`r_δ(0) = a∘`, `r_δ' ≥ 1`, `j_N ≥ 0`, and its doubled observation tends to `2m_{ν,Q}(a∘)`. -/
theorem overcharged_sharpness (C : ConvexCutoff) {ν Q aC : ℝ} (haC : 0 < aC) (hν : 0 ≤ ν) :
    Tendsto (fun δ => C.obs aC (bStar ν Q aC) Q ν δ) (𝓝[>] 0) (𝓝 (2 * mCharged ν Q aC)) := by
  have h := C.tendsto_obs (bS := bStar ν Q aC) (Q := Q) haC (le_max_left aC (ae ν Q)) hν
  have e : bStar ν Q aC + Q ^ 2 / bStar ν Q aC + ν * bStar ν Q aC ^ 3 = 2 * mCharged ν Q aC := by
    unfold mCharged phiQ; ring
  rwa [e] at h

/-- The hinge powers `y ↦ max(1 - y, 0)^{n+2}` are differentiable with derivative
`-(n+2) max(1 - y, 0)^{n+1}`, including at the hinge `y = 1`. -/
lemma hasDerivAt_hinge_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max (1 - y) 0) ^ (n + 2))
      (-((n : ℝ) + 2) * (max (1 - x) 0) ^ (n + 1)) x := by
  rcases lt_trichotomy x 1 with h | h | h
  · have hev : (fun y : ℝ => (max (1 - y) 0) ^ (n + 2)) =ᶠ[𝓝 x] fun y => (1 - y) ^ (n + 2) := by
      filter_upwards [Iio_mem_nhds h] with y (hy : y < 1)
      rw [max_eq_left (by linarith)]
    have hd := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow (n + 2)
    rw [max_eq_left (by linarith)]
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp; ring
  · subst h
    have hg : HasDerivAt (fun ε : ℝ => (max (1 - (ε + 1)) 0) ^ (n + 2)) 0 0 := by
      refine NullPenrose.DelayAndDegree.hasDerivAt_zero_of_sq_bound (C := 1) (by simp) ?_
      filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)]
        with ε hε
      have hm0 : 0 ≤ max (1 - (ε + 1)) 0 := le_max_right _ _
      have hm1 : max (1 - (ε + 1)) 0 ≤ |ε| := max_le (by linarith [neg_abs_le ε]) (abs_nonneg _)
      have hε1 : |ε| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hε.1, hε.2]
      rw [abs_of_nonneg (pow_nonneg hm0 _)]
      calc (max (1 - (ε + 1)) 0) ^ (n + 2) ≤ |ε| ^ (n + 2) := pow_le_pow_left₀ hm0 hm1 _
        _ = |ε| ^ n * |ε| ^ 2 := by ring
        _ ≤ 1 * |ε| ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hε1)
            (by positivity)
        _ = 1 * ε ^ 2 := by rw [sq_abs]
    have hg' : HasDerivAt (fun ε : ℝ => (max (1 - (ε + 1)) 0) ^ (n + 2)) 0 ((1:ℝ) - 1) := by
      rw [sub_self]; exact hg
    have := HasDerivAt.comp_sub_const (1:ℝ) (1:ℝ) hg'
    convert this using 1
    · funext y; simp
    · simp
  · have hev : (fun y : ℝ => (max (1 - y) 0) ^ (n + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with y (hy : 1 < y)
      rw [max_eq_right (by linarith)]; simp
    rw [max_eq_right (by linarith)]
    refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
    simp

/-- **A concrete convex cutoff**: `χ(x) = max(1 - x, 0)³` (of class `C²`). -/
def cubicCutoff : ConvexCutoff where
  χ := fun x => (max (1 - x) 0) ^ 3
  χ' := fun x => -3 * (max (1 - x) 0) ^ 2
  χ'' := fun x => 6 * max (1 - x) 0
  hχ := fun x => by
    have := hasDerivAt_hinge_pow 1 x
    norm_num at this ⊢; exact this
  hχ' := fun x => by
    have := (hasDerivAt_hinge_pow 0 x).const_mul (-3)
    convert this using 1
    norm_num; ring
  zero := by norm_num
  nonneg := fun x _ => pow_nonneg (le_max_right _ _) 3
  le_one := fun x hx => pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
  vanish := fun x hx => by simp [max_eq_right (show 1 - x ≤ 0 by linarith)]
  anti := fun x => by have := sq_nonneg (max (1 - x) 0); linarith
  convex := fun x => by have := le_max_right (1 - x) 0; linarith

/-! ## `prop:chresolution`: a measurement with finitely many angular moments -/

/-- `x ↦ x + νx³` is strictly increasing on `[0, ∞)`, with increments at least those of `x`. -/
lemma cubic_increment {ν x y : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| ≤ |(x + ν * x ^ 3) - (y + ν * y ^ 3)| := by
  have e : (x + ν * x ^ 3) - (y + ν * y ^ 3) = (x - y) * (1 + ν * (x ^ 2 + x * y + y ^ 2)) := by
    ring
  rw [e, abs_mul]
  have h1 : 1 ≤ 1 + ν * (x ^ 2 + x * y + y ^ 2) := by
    have : 0 ≤ ν * (x ^ 2 + x * y + y ^ 2) := by positivity
    linarith
  rw [abs_of_pos (show (0:ℝ) < 1 + ν * (x ^ 2 + x * y + y ^ 2) by linarith)]
  exact le_mul_of_one_le_right (abs_nonneg _) h1

/-- **`eq:chres`**: for `0 < Q < a₀ < R₀`, there is a unique `a₊ ∈ (a₀, R₀)` with
`a₊ + νa₊³ = a₀ + νa₀³ + Q²(1/a₀ - 1/R₀)`; the right side, twice the uncorrected energy
`eq:mass` of the readings, lies strictly between `a₀ + νa₀³` and `R₀ + νR₀³` since
`Q² < a₀R₀`. -/
theorem exists_unique_aplus {ν Q a₀ R₀ : ℝ} (hν : 0 ≤ ν) (hQ : 0 < Q) (hQa : Q < a₀)
    (haR : a₀ < R₀) :
    ∃! x, x ∈ Ioo a₀ R₀ ∧ x + ν * x ^ 3 = a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R₀) := by
  have ha : 0 < a₀ := lt_trans hQ hQa
  have hR : 0 < R₀ := lt_trans ha haR
  set T := a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R₀)
  have hgap : 0 < 1 / a₀ - 1 / R₀ := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt ha haR
  have hlo : a₀ + ν * a₀ ^ 3 < T := by
    have : 0 < Q ^ 2 * (1 / a₀ - 1 / R₀) := by positivity
    linarith
  have hhi : T < R₀ + ν * R₀ ^ 3 := by
    have hQ2 : Q ^ 2 < a₀ * R₀ := by nlinarith
    have e : Q ^ 2 * (1 / a₀ - 1 / R₀) = Q ^ 2 * (R₀ - a₀) / (a₀ * R₀) := by field_simp
    have h1 : Q ^ 2 * (R₀ - a₀) / (a₀ * R₀) < R₀ - a₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have := mul_lt_mul_of_pos_right hQ2 (show (0:ℝ) < R₀ - a₀ by linarith)
      linarith
    have h3 : ν * a₀ ^ 3 ≤ ν * R₀ ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haR.le 3) hν
    linarith
  have hcont : ContinuousOn (fun x : ℝ => x + ν * x ^ 3) (Icc a₀ R₀) := by fun_prop
  obtain ⟨x, hx, hxT⟩ := intermediate_value_Ioo haR.le hcont ⟨hlo, hhi⟩
  refine ⟨x, ⟨hx, hxT⟩, fun y ⟨hy, hyT⟩ => ?_⟩
  have := cubic_increment hν (le_trans ha.le hy.1.le) (le_trans ha.le hx.1.le)
  rw [hyT, ← hxT, sub_self, abs_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- **The strict upper bound `a∘ < a₊`**: if the finite inequality is strict for the readings
(nonzero Maxwell flux), `a∘ + νa∘³ < 2𝓔 = a₊ + νa₊³`, then `a∘ < a₊`. -/
theorem aC_lt_aplus {ν aC x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (hstrict : aC + ν * aC ^ 3 < x + ν * x ^ 3) : aC < x := by
  by_contra h
  push Not at h
  have : ν * x ^ 3 ≤ ν * aC ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 3) hν
  linarith

/-- **Concentrated caps approach `a₊`.** If the cap constant `v` matches the prescribed mean,
`v + νv³ + err = a₊ + νa₊³` with the cap corrections `err → 0`, and the area radius satisfies
`a∘² - v² → 0`, then `a∘ → a₊`. -/
theorem tendsto_aC_of_caps {ι : Type*} {l : Filter ι} {v err aCδ : ι → ℝ} {x ν : ℝ}
    (hν : 0 ≤ ν) (hx : 0 ≤ x) (hv0 : ∀ i, 0 ≤ v i)
    (hmean : ∀ i, v i + ν * v i ^ 3 + err i = x + ν * x ^ 3) (herr : Tendsto err l (𝓝 0))
    (haC0 : ∀ i, 0 ≤ aCδ i) (harea : Tendsto (fun i => aCδ i ^ 2 - v i ^ 2) l (𝓝 0)) :
    Tendsto aCδ l (𝓝 x) := by
  have hv : Tendsto v l (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) (by simpa using herr.norm)
    have := cubic_increment hν (hv0 i) hx
    calc |v i - x| ≤ |(v i + ν * v i ^ 3) - (x + ν * x ^ 3)| := this
      _ = |err i| := by rw [← hmean i]; ring_nf; rw [abs_neg]
  have h2 : Tendsto (fun i => aCδ i ^ 2) l (𝓝 (x ^ 2)) := by
    have := harea.add (hv.pow 2)
    simpa using this
  have h3 := (Real.continuous_sqrt.tendsto _).comp h2
  rw [Real.sqrt_sq hx] at h3
  refine h3.congr fun i => ?_
  simp [Real.sqrt_sq (haC0 i)]

/-- **Inner-cap cancellation**: where `u = R₀(1 - δ⁸)`,
`1/u - 1/R₀ = δ⁸/(R₀(1 - δ⁸))`, so with `⟨G²⟩ ≤ C δ⁻⁴` the term `⟨G²(1/u - 1/R₀)⟩` is at most
`2Cδ⁴/R₀` once `δ⁸ ≤ 1/2`. -/
theorem inner_cap_bound {R₀ δ G2 C : ℝ} (hR : 0 < R₀) (hδ : 0 < δ) (hδ8 : δ ^ 8 ≤ 1 / 2)
    (hG : 0 ≤ G2) (hGC : G2 ≤ C / δ ^ 4) :
    1 / (R₀ * (1 - δ ^ 8)) - 1 / R₀ = δ ^ 8 / (R₀ * (1 - δ ^ 8)) ∧
      G2 * (1 / (R₀ * (1 - δ ^ 8)) - 1 / R₀) ≤ 2 * C * δ ^ 4 / R₀ := by
  have h1 : 1 / 2 ≤ 1 - δ ^ 8 := by linarith
  have h1' : 0 < 1 - δ ^ 8 := by linarith
  have e : 1 / (R₀ * (1 - δ ^ 8)) - 1 / R₀ = δ ^ 8 / (R₀ * (1 - δ ^ 8)) := by
    field_simp; ring
  refine ⟨e, ?_⟩
  rw [e]
  have hC : 0 ≤ C := by
    have := le_trans hG hGC
    rwa [le_div_iff₀ (by positivity), zero_mul] at this
  have hb : δ ^ 8 / (R₀ * (1 - δ ^ 8)) ≤ 2 * δ ^ 8 / R₀ := by
    rw [div_le_div_iff₀ (by positivity) hR]
    nlinarith [mul_nonneg (mul_nonneg (pow_pos hδ 8).le hR.le)
      (show (0:ℝ) ≤ 1 - 2 * δ ^ 8 by linarith)]
  calc G2 * (δ ^ 8 / (R₀ * (1 - δ ^ 8))) ≤ C / δ ^ 4 * (2 * δ ^ 8 / R₀) :=
        mul_le_mul hGC hb (by positivity) (by positivity)
    _ = 2 * C * δ ^ 4 / R₀ := by field_simp

/-- **The logarithmic cutoff energy**: for `0 < δ < 1`, `L = |log δ|` and the radial cutoff
`χ(log(ρ/δ²)/L)` on the annulus `δ² ≤ ρ ≤ δ`,
`∫_{δ²}^{δ} |∂_ρ χ|² ρ dρ = ‖χ'‖²_{L²(0,1)}/L`. -/
theorem log_cutoff_energy {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {χ' : ℝ → ℝ}
    (hc : Continuous χ') :
    ∫ ρ in δ ^ 2..δ, (χ' (Real.log (ρ / δ ^ 2) / (-Real.log δ)) / (ρ * (-Real.log δ))) ^ 2 * ρ =
      1 / (-Real.log δ) * ∫ t in (0:ℝ)..1, χ' t ^ 2 := by
  have hL : 0 < -Real.log δ := by have := Real.log_neg hδ0 hδ1; linarith
  set L := -Real.log δ
  have hpos : ∀ ρ ∈ uIcc (δ ^ 2) δ, 0 < ρ := fun ρ hρ => by
    have : δ ^ 2 ≤ δ := by nlinarith
    rw [uIcc_of_le this] at hρ
    exact lt_of_lt_of_le (by positivity) hρ.1
  set f := fun ρ : ℝ => Real.log (ρ / δ ^ 2) / L
  set f' := fun ρ : ℝ => 1 / (ρ * L)
  have hf : ∀ ρ ∈ uIcc (δ ^ 2) δ, HasDerivAt f (f' ρ) ρ := fun ρ hρ => by
    have hρ := hpos ρ hρ
    have h1 := ((hasDerivAt_id' ρ).div_const (δ ^ 2)).log (by positivity)
    have := h1.div_const L
    convert this using 1
    simp only [f']; field_simp
  have hf' : ContinuousOn f' (uIcc (δ ^ 2) δ) := fun ρ hρ =>
    (continuousAt_const.div (continuousAt_id.mul continuousAt_const)
      (mul_ne_zero (hpos ρ hρ).ne' hL.ne')).continuousWithinAt
  have hg : Continuous fun t => χ' t ^ 2 / L := (hc.pow 2).div_const L
  have hsub := intervalIntegral.integral_comp_mul_deriv hf hf' hg
  have hfa : f (δ ^ 2) = 0 := by simp [f, div_self (pow_ne_zero 2 hδ0.ne')]
  have hfb : f δ = 1 := by
    simp only [f]
    rw [show δ / δ ^ 2 = δ⁻¹ by field_simp, Real.log_inv, div_self hL.ne']
  rw [hfa, hfb, intervalIntegral.integral_div] at hsub
  rw [show (1 / L * ∫ t in (0:ℝ)..1, χ' t ^ 2) = (∫ t in (0:ℝ)..1, χ' t ^ 2) / L by ring,
    ← hsub]
  refine intervalIntegral.integral_congr fun ρ hρ => ?_
  have hρ0 := hpos ρ hρ
  simp only [Function.comp, f, f']
  field_simp

/-- The logarithmic cutoff energy tends to zero: `1/|log δ| → 0` as `δ ↓ 0`. -/
theorem tendsto_log_cutoff_energy :
    Tendsto (fun δ : ℝ => 1 / (-Real.log δ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).inv_tendsto_atTop
  refine h.congr fun δ => ?_
  simp only [Pi.inv_apply, Function.comp_apply, one_div]

end

end NullPenrose.ChargedPenrose
