module

public import NullPenrose.SphericalHodge
public import NullPenrose.SphereCalculus

/-!
# Concrete spherical harmonics on `𝕊²`

`SphericalHodge` realizes `H^s(𝕊²)` spectrally, as `ℓ²` over the harmonic indices
`Idx = Σ ℓ, Fin (2ℓ+1)`. Here the index set is populated by explicit real spherical harmonics
`Y_ℓj` in the coordinates `(θ, φ)` of `SphereCalculus` (`nVec θ φ`, sky measure `skyProb`).

* **Rodrigues polynomials.** `gP ℓ k = (d/dz)^k (z² - 1)^ℓ` satisfy the differentiated Legendre
  equation `(z² - 1) g_{k+2} + 2(k + 1 - ℓ) z g_{k+1} + (k + 1)(k - 2ℓ) g_k = 0` (`rod_ode`),
  obtained by differentiating `(z² - 1) u' = 2ℓ z u` `k + 1` times. With `k = ℓ + m` it is the
  associated Legendre equation `(1 - z²) g'' - 2(m + 1) z g' + (ℓ - m)(ℓ + m + 1) g = 0`
  (`legendre_ode`), and `gP ℓ (ℓ + m) ≠ 0` for `m ≤ ℓ` (`gP_ne_zero`).
* **The polar factor** `Θ_ℓm(θ) = sin^m θ · gP ℓ (ℓ+m) (cos θ)` (`Th`) solves the polar equation
  in Sturm–Liouville form: with `F = sin θ · Θ'` (`Fl`), `F' = P` and
  `sin θ · P = (m² - ℓ(ℓ+1) sin² θ) Θ` (`sin_mul_P`). For `ℓ ≠ ℓ'` the Wronskian-type flux
  `W = F_ℓ Θ_ℓ' - F_ℓ' Θ_ℓ` vanishes at the poles and has `W' = (λ_ℓ' - λ_ℓ) sin θ Θ_ℓ Θ_ℓ'`,
  so `∫_0^π sin θ Θ_ℓm Θ_ℓ'm dθ = 0` (`integral_Th_orth`).
* **The eigen-equation on the sky.** `Y = c Θ_ℓm(θ) az_m(φ)` with `az_m = cos(mφ)` or `sin(mφ)`
  satisfies `sin θ ∂_θ(sin θ ∂_θ Y) + ∂_φ² Y = -ℓ(ℓ+1) sin² θ · Y` (`eigen`, `eigen_Yh`): this is
  `sin² θ · div_S ∇_S Y = -λ_ℓ sin² θ · Y` in the flux form of
  `SphereCalculus.divergence_formula` (`sin θ div_S X = ∂_θ(sin θ X_θ) + ∂_φ X_φ` with
  `X_θ = ∂_θ Y`, `X_φ = ∂_φ Y / sin θ`), i.e. `-Δ_S Y = ℓ(ℓ+1) Y`.
* **Orthonormality.** For `j : Fin (2ℓ+1)` the harmonic `Y_ℓj` (`Yh`) is `Θ_ℓj(θ) cos(jφ)` for
  `j ≤ ℓ` and `Θ_ℓ(j-ℓ)(θ) sin((j-ℓ)φ)` for `j > ℓ`, normalized in `L²(skyProb)`; then
  `∫ Y_i Y_i' ∂skyProb = δ_ii'` for all `i, i' : Idx` (`orthonormal_Yh`): different azimuthal
  data are orthogonal by the `φ`-integrals (`integral_az_mul_of_ne`), equal azimuthal data at
  different degrees by `integral_Th_orth`, and the norms are positive since `gP ℓ (ℓ+m)` has
  finitely many roots (`nrm_pos`). The eigenvalue is `SphericalHodge.lam` (`lam_eq`, `lam0_eq`).
* **The div–curl correspondence of `SphericalHodge`.** The mode field
  `X = (a ∇Y + b ⋆∇Y)/√λ_ℓ`, with frame components `∇Y = (∂_θY, ∂_φY/sin θ)` and
  `⋆∇Y = (-∂_φY/sin θ, ∂_θY)` (`Xθ`, `Xφ`), has, in flux form, `div X = -√λ_ℓ a Y`
  (`div_mode`) and `curl X = -√λ_ℓ b Y` (`curl_mode`): the coefficient maps
  `SphericalHodge.divC`, `curlC`. For any ambient `C¹` field `B` tangent to `𝕊²` with these frame
  components, `SphereCalculus.divS B = -√λ a Y` and `curlS B = -√λ b Y` off the poles
  (`divS_curlS_mode`); `gradZ` (`B(x) = 2(e₃ - x₃ x)`, the gradient of `Y = 2x₃ = Θ_10`) is a
  concrete instance with `div_S B = -4 cos θ`, `curl_S B = 0` (`divS_gradZ`).

Not formalized: the addition theorem `∑_j Y_ℓj² = 2ℓ + 1` and hence the pointwise bound
`|Y_ℓj| ≤ (1 + λ_ℓ)^{1/2}` needed to feed `SphericalHodge.sobolev_eval`, completeness of the
family in `L²(skyProb)`, and the ambient extension of general modes to `C¹` tangent fields.
-/

@[expose] public section

namespace NullPenrose.SphericalHarmonics

noncomputable section

open Polynomial Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.SphereCalculus

/-! ## 1. Rodrigues polynomials and the Legendre equation -/

/-- `(z² - 1)^ℓ`. -/
def rod (ℓ : ℕ) : ℝ[X] := (X ^ 2 - 1) ^ ℓ

/-- `gP ℓ k = (d/dz)^k (z² - 1)^ℓ`. -/
def gP (ℓ k : ℕ) : ℝ[X] := derivative^[k] (rod ℓ)

lemma derivative_gP (ℓ k : ℕ) : derivative (gP ℓ k) = gP ℓ (k + 1) := by
  unfold gP; rw [Function.iterate_succ_apply']

/-- The evaluated Rodrigues polynomials. -/
def gE (ℓ k : ℕ) (z : ℝ) : ℝ := (gP ℓ k).eval z

lemma hasDerivAt_gE (ℓ k : ℕ) (z : ℝ) : HasDerivAt (gE ℓ k) (gE ℓ (k + 1) z) z := by
  unfold gE; rw [← derivative_gP]; exact Polynomial.hasDerivAt _ z

lemma continuous_gE (ℓ k : ℕ) : Continuous (gE ℓ k) := (gP ℓ k).continuous

lemma gE_zero (ℓ : ℕ) : gE ℓ 0 = fun z => (z * z - 1) ^ ℓ := by
  funext z; simp [gE, gP, rod, sq]

/-- A function vanishing identically has vanishing derivative. -/
lemma eq_zero_of_hasDerivAt {F : ℝ → ℝ} {F' z : ℝ} (h : HasDerivAt F F' z)
    (hF : ∀ x, F x = 0) : F' = 0 := by
  have e : F = fun _ => 0 := funext hF
  subst e
  exact h.unique (hasDerivAt_const z 0)

/-- `(z² - 1) u' = 2ℓ z u` for `u = (z² - 1)^ℓ`. -/
lemma gE_one_mul (ℓ : ℕ) (z : ℝ) :
    (z * z - 1) * gE ℓ (0 + 1) z = 2 * (ℓ : ℝ) * z * gE ℓ 0 z := by
  have h1 := hasDerivAt_gE ℓ 0 z
  rw [gE_zero] at h1
  have h2 := (((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).sub_const 1).fun_pow ℓ
  rw [h1.unique h2, gE_zero]
  rcases ℓ with _ | ℓ
  · simp
  · simp only [Nat.add_one_sub_one]; push_cast; ring

/-- **The differentiated Legendre equation**
`(z² - 1) g_{k+2} + 2(k + 1 - ℓ) z g_{k+1} + (k + 1)(k - 2ℓ) g_k = 0` for `g_k = gE ℓ k`, obtained
by differentiating `(z² - 1) u' = 2ℓ z u` `k + 1` times. -/
theorem rod_ode (ℓ k : ℕ) (z : ℝ) :
    (z * z - 1) * gE ℓ (k + 1 + 1) z + 2 * ((k : ℝ) + 1 - ℓ) * z * gE ℓ (k + 1) z +
      ((k : ℝ) + 1) * ((k : ℝ) - 2 * ℓ) * gE ℓ k z = 0 := by
  induction k generalizing z with
  | zero =>
    have hF := (((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).sub_const 1).fun_mul
      (hasDerivAt_gE ℓ (0 + 1) z) |>.fun_sub
      (((hasDerivAt_id' z).const_mul (2 * (ℓ : ℝ))).fun_mul (hasDerivAt_gE ℓ 0 z))
    have h0 := eq_zero_of_hasDerivAt hF fun x => by
      linear_combination gE_one_mul ℓ x
    simp only [Nat.cast_zero]
    linear_combination h0
  | succ k ih =>
    have hF := ((((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).sub_const 1).fun_mul
      (hasDerivAt_gE ℓ (k + 1 + 1) z)).fun_add
      (((hasDerivAt_id' z).const_mul (2 * ((k : ℝ) + 1 - ℓ))).fun_mul (hasDerivAt_gE ℓ (k + 1) z))
      |>.fun_add ((hasDerivAt_gE ℓ k z).const_mul (((k : ℝ) + 1) * ((k : ℝ) - 2 * ℓ)))
    have h0 := eq_zero_of_hasDerivAt hF fun x => by
      linear_combination ih x
    push_cast
    linear_combination h0

/-- **The associated Legendre equation** for `g = gP ℓ (ℓ + m)`:
`(1 - z²) g'' - 2(m + 1) z g' + (ℓ - m)(ℓ + m + 1) g = 0`. -/
theorem legendre_ode (ℓ m : ℕ) (z : ℝ) :
    (1 - z ^ 2) * gE ℓ (ℓ + m + 1 + 1) z - 2 * ((m : ℝ) + 1) * z * gE ℓ (ℓ + m + 1) z +
      ((ℓ : ℝ) - m) * ((ℓ : ℝ) + m + 1) * gE ℓ (ℓ + m) z = 0 := by
  have h := rod_ode ℓ (ℓ + m) z
  simp only [Nat.cast_add] at h
  linear_combination -h

lemma rod_monic (ℓ : ℕ) : (rod ℓ).Monic := by
  unfold rod
  exact (monic_X_pow_sub_C (1 : ℝ) two_ne_zero |>.pow ℓ |> fun h => by simpa using h)

lemma rod_natDegree (ℓ : ℕ) : (rod ℓ).natDegree = 2 * ℓ := by
  unfold rod
  rw [natDegree_pow, show (X ^ 2 - 1 : ℝ[X]) = X ^ 2 - C 1 by simp,
    natDegree_X_pow_sub_C]
  ring

/-- `gP ℓ (ℓ + m) ≠ 0` for `m ≤ ℓ`: its coefficient of `z^{ℓ-m}` is `(2ℓ)!/(ℓ-m)!`. -/
theorem gP_ne_zero {ℓ m : ℕ} (hm : m ≤ ℓ) : gP ℓ (ℓ + m) ≠ 0 := by
  intro h
  have hc := coeff_iterate_derivative (k := ℓ + m) (rod ℓ) (ℓ - m)
  have hlead : (rod ℓ).coeff (2 * ℓ) = 1 := by
    have := (rod_monic ℓ).coeff_natDegree
    rwa [rod_natDegree] at this
  have e : ℓ - m + (ℓ + m) = 2 * ℓ := by omega
  rw [e, hlead] at hc
  have h0 : (derivative^[ℓ + m] (rod ℓ)).coeff (ℓ - m) = 0 := by
    show (gP ℓ (ℓ + m)).coeff (ℓ - m) = 0
    rw [h, coeff_zero]
  rw [h0, nsmul_eq_mul, mul_one, eq_comm, Nat.cast_eq_zero] at hc
  exact absurd hc (Nat.descFactorial_pos.2 (by omega)).ne'

/-! ## 2. The polar factor and its Sturm–Liouville equation -/

/-- `λ_ℓ = ℓ(ℓ+1)`. -/
def lamℓ (ℓ : ℕ) : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1)

/-- **The polar factor** `Θ_ℓm(θ) = sin^m θ · gP ℓ (ℓ+m)(cos θ)`. -/
def Th (ℓ m : ℕ) (θ : ℝ) : ℝ := sin θ ^ m * gE ℓ (ℓ + m) (cos θ)

/-- `Θ_ℓm'`. -/
def Th' (ℓ m : ℕ) (θ : ℝ) : ℝ :=
  (m : ℝ) * sin θ ^ (m - 1) * cos θ * gE ℓ (ℓ + m) (cos θ) -
    sin θ ^ (m + 1) * gE ℓ (ℓ + m + 1) (cos θ)

/-- The flux `F = sin θ · Θ'`. -/
def Fl (ℓ m : ℕ) (θ : ℝ) : ℝ :=
  (m : ℝ) * sin θ ^ m * cos θ * gE ℓ (ℓ + m) (cos θ) - sin θ ^ (m + 2) * gE ℓ (ℓ + m + 1) (cos θ)

/-- `F'`. -/
def Pd (ℓ m : ℕ) (θ : ℝ) : ℝ :=
  (m : ℝ) ^ 2 * sin θ ^ (m - 1) * cos θ ^ 2 * gE ℓ (ℓ + m) (cos θ) -
    (m : ℝ) * sin θ ^ (m + 1) * gE ℓ (ℓ + m) (cos θ) -
    (2 * (m : ℝ) + 2) * sin θ ^ (m + 1) * cos θ * gE ℓ (ℓ + m + 1) (cos θ) +
    sin θ ^ (m + 3) * gE ℓ (ℓ + m + 1 + 1) (cos θ)

lemma pow_pred_mul (m : ℕ) (s : ℝ) : (m : ℝ) * s ^ (m - 1) * s = (m : ℝ) * s ^ m := by
  rcases m with _ | m
  · simp
  · rw [Nat.add_one_sub_one, mul_assoc, ← pow_succ]

lemma hasDerivAt_sin_pow (m : ℕ) (θ : ℝ) :
    HasDerivAt (fun θ => sin θ ^ m) ((m : ℝ) * sin θ ^ (m - 1) * cos θ) θ :=
  (hasDerivAt_sin θ).pow m

lemma hasDerivAt_gE_cos (ℓ k : ℕ) (θ : ℝ) :
    HasDerivAt (fun θ => gE ℓ k (cos θ)) (gE ℓ (k + 1) (cos θ) * -sin θ) θ :=
  (hasDerivAt_gE ℓ k (cos θ)).comp θ (hasDerivAt_cos θ)

theorem hasDerivAt_Th (ℓ m : ℕ) (θ : ℝ) : HasDerivAt (Th ℓ m) (Th' ℓ m θ) θ := by
  have h := (hasDerivAt_sin_pow m θ).mul (hasDerivAt_gE_cos ℓ (ℓ + m) θ)
  refine h.congr_deriv ?_
  unfold Th'
  rw [pow_succ]
  ring

lemma sin_mul_Th' (ℓ m : ℕ) (θ : ℝ) : sin θ * Th' ℓ m θ = Fl ℓ m θ := by
  unfold Th' Fl
  have := pow_pred_mul m (sin θ)
  rw [show sin θ ^ (m + 2) = sin θ * sin θ ^ (m + 1) by ring]
  linear_combination cos θ * gE ℓ (ℓ + m) (cos θ) * this

theorem hasDerivAt_Fl (ℓ m : ℕ) (θ : ℝ) : HasDerivAt (Fl ℓ m) (Pd ℓ m θ) θ := by
  have h1 := (((hasDerivAt_sin_pow m θ).const_mul (m : ℝ)).fun_mul (hasDerivAt_cos θ)).fun_mul
    (hasDerivAt_gE_cos ℓ (ℓ + m) θ)
  have h2 := (hasDerivAt_sin_pow (m + 2) θ).fun_mul (hasDerivAt_gE_cos ℓ (ℓ + m + 1) θ)
  refine (h1.fun_sub h2).congr_deriv ?_
  unfold Pd
  rw [show m + 2 - 1 = m + 1 by omega]
  push_cast
  ring

/-- **The polar equation in Sturm–Liouville form**: `sin θ · (sin θ Θ')' = (m² - λ_ℓ sin² θ) Θ`. -/
theorem sin_mul_P (ℓ m : ℕ) (θ : ℝ) :
    sin θ * Pd ℓ m θ = ((m : ℝ) ^ 2 - lamℓ ℓ * sin θ ^ 2) * Th ℓ m θ := by
  unfold Pd Th lamℓ
  have hp := pow_pred_mul m (sin θ)
  have hode := legendre_ode ℓ m (cos θ)
  have hs : sin θ ^ 2 = 1 - cos θ ^ 2 := sin_sq θ
  linear_combination (m : ℝ) * cos θ ^ 2 * gE ℓ (ℓ + m) (cos θ) * hp +
    sin θ ^ (m + 2) * hode +
    ((m : ℝ) ^ 2 * sin θ ^ m * gE ℓ (ℓ + m) (cos θ) +
      sin θ ^ (m + 2) * gE ℓ (ℓ + m + 1 + 1) (cos θ)) * hs

lemma continuous_Th (ℓ m : ℕ) : Continuous (Th ℓ m) := by
  unfold Th; exact (continuous_sin.pow m).mul ((continuous_gE _ _).comp continuous_cos)

lemma continuous_Th' (ℓ m : ℕ) : Continuous (Th' ℓ m) := by
  unfold Th'
  exact ((((continuous_const.mul (continuous_sin.pow _)).mul continuous_cos).mul
    ((continuous_gE _ _).comp continuous_cos))).sub
    ((continuous_sin.pow _).mul ((continuous_gE _ _).comp continuous_cos))

lemma continuous_Fl (ℓ m : ℕ) : Continuous (Fl ℓ m) := by
  unfold Fl
  exact ((((continuous_const.mul (continuous_sin.pow _)).mul continuous_cos).mul
    ((continuous_gE _ _).comp continuous_cos))).sub
    ((continuous_sin.pow _).mul ((continuous_gE _ _).comp continuous_cos))

lemma Fl_zero (ℓ m : ℕ) : Fl ℓ m 0 = 0 := by
  unfold Fl; rcases m with _ | m <;> simp

lemma Fl_pi (ℓ m : ℕ) : Fl ℓ m π = 0 := by
  unfold Fl; rcases m with _ | m <;> simp

/-- The Wronskian-type flux `W = F_ℓ Θ_ℓ' - F_ℓ' Θ_ℓ`. -/
def Wr (ℓ ℓ' m : ℕ) (θ : ℝ) : ℝ := Fl ℓ m θ * Th ℓ' m θ - Fl ℓ' m θ * Th ℓ m θ

/-- `W' = (λ_ℓ' - λ_ℓ) sin θ Θ_ℓ Θ_ℓ'`. -/
theorem hasDerivAt_Wr (ℓ ℓ' m : ℕ) (θ : ℝ) :
    HasDerivAt (Wr ℓ ℓ' m) ((lamℓ ℓ' - lamℓ ℓ) * sin θ * (Th ℓ m θ * Th ℓ' m θ)) θ := by
  have h := ((hasDerivAt_Fl ℓ m θ).mul (hasDerivAt_Th ℓ' m θ)).sub
    ((hasDerivAt_Fl ℓ' m θ).mul (hasDerivAt_Th ℓ m θ))
  refine h.congr_deriv ?_
  -- the cross terms `F Θ'` cancel since both equal `sin θ Θ_ℓ' Θ_ℓ'`
  rw [← sin_mul_Th', ← sin_mul_Th']
  -- reduce to the polar equations
  unfold Pd Th lamℓ
  have h1 := legendre_ode ℓ m (cos θ)
  have h2 := legendre_ode ℓ' m (cos θ)
  have hs : sin θ ^ 2 = 1 - cos θ ^ 2 := sin_sq θ
  rw [show sin θ ^ (m + 1) = sin θ ^ m * sin θ from pow_succ _ _,
    show sin θ ^ (m + 3) = sin θ ^ m * sin θ * sin θ ^ 2 by ring]
  linear_combination (sin θ ^ m * sin θ * sin θ ^ m) *
    (gE ℓ' (ℓ' + m) (cos θ) * h1 - gE ℓ (ℓ + m) (cos θ) * h2) +
    (sin θ ^ m * sin θ * sin θ ^ m) * (gE ℓ (ℓ + m + 1 + 1) (cos θ) * gE ℓ' (ℓ' + m) (cos θ) -
      gE ℓ' (ℓ' + m + 1 + 1) (cos θ) * gE ℓ (ℓ + m) (cos θ)) * hs

/-- **Orthogonality in `θ`**: `∫_0^π sin θ Θ_ℓm Θ_ℓ'm dθ = 0` for `ℓ ≠ ℓ'`. -/
theorem integral_Th_orth {ℓ ℓ' : ℕ} (h : ℓ ≠ ℓ') (m : ℕ) :
    ∫ θ in (0:ℝ)..π, sin θ * (Th ℓ m θ * Th ℓ' m θ) = 0 := by
  have hW := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (fun θ _ => hasDerivAt_Wr ℓ ℓ' m θ)
    ((((continuous_const.mul continuous_sin).mul
      ((continuous_Th ℓ m).mul (continuous_Th ℓ' m)))).intervalIntegrable _ _)
  have h0 : Wr ℓ ℓ' m π - Wr ℓ ℓ' m 0 = 0 := by unfold Wr; simp [Fl_zero, Fl_pi]
  rw [h0] at hW
  have hne : lamℓ ℓ' - lamℓ ℓ ≠ 0 := by
    unfold lamℓ
    intro he
    have : ((ℓ' : ℝ) - ℓ) * ((ℓ' : ℝ) + ℓ + 1) = 0 := by linear_combination he
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h (by exact_mod_cast (sub_eq_zero.1 h1).symm)
    · have : (0 : ℝ) < (ℓ' : ℝ) + ℓ + 1 := by positivity
      linarith
  have e : ∫ θ in (0:ℝ)..π, (lamℓ ℓ' - lamℓ ℓ) * sin θ * (Th ℓ m θ * Th ℓ' m θ) =
      (lamℓ ℓ' - lamℓ ℓ) * ∫ θ in (0:ℝ)..π, sin θ * (Th ℓ m θ * Th ℓ' m θ) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext θ; ring
  rw [e] at hW
  exact (mul_eq_zero.1 hW).resolve_left hne

/-! ## 3. Azimuthal factors and the eigen-equation on the sky -/

/-- The azimuthal factor: `cos(mφ)` (`false`) or `sin(mφ)` (`true`). -/
def az (m : ℕ) : Bool → ℝ → ℝ
  | false, φ => cos ((m : ℝ) * φ)
  | true, φ => sin ((m : ℝ) * φ)

/-- Its derivative. -/
def az' (m : ℕ) : Bool → ℝ → ℝ
  | false, φ => -((m : ℝ) * sin ((m : ℝ) * φ))
  | true, φ => (m : ℝ) * cos ((m : ℝ) * φ)

lemma hasDerivAt_az (m : ℕ) (s : Bool) (φ : ℝ) : HasDerivAt (az m s) (az' m s φ) φ := by
  cases s
  · show HasDerivAt (fun φ => cos ((m : ℝ) * φ)) (-((m : ℝ) * sin ((m : ℝ) * φ))) φ
    convert ((hasDerivAt_id' φ).const_mul (m : ℝ)).cos using 1; ring
  · show HasDerivAt (fun φ => sin ((m : ℝ) * φ)) ((m : ℝ) * cos ((m : ℝ) * φ)) φ
    convert ((hasDerivAt_id' φ).const_mul (m : ℝ)).sin using 1; ring

lemma hasDerivAt_az' (m : ℕ) (s : Bool) (φ : ℝ) :
    HasDerivAt (az' m s) (-(m : ℝ) ^ 2 * az m s φ) φ := by
  cases s
  · show HasDerivAt (fun φ => -((m : ℝ) * sin ((m : ℝ) * φ))) (-(m : ℝ) ^ 2 * cos ((m : ℝ) * φ)) φ
    convert (((hasDerivAt_id' φ).const_mul (m : ℝ)).sin.const_mul (m : ℝ)).neg using 1; ring
  · show HasDerivAt (fun φ => (m : ℝ) * cos ((m : ℝ) * φ)) (-(m : ℝ) ^ 2 * sin ((m : ℝ) * φ)) φ
    convert ((hasDerivAt_id' φ).const_mul (m : ℝ)).cos.const_mul (m : ℝ) using 1; ring

lemma continuous_az (m : ℕ) (s : Bool) : Continuous (az m s) := by
  cases s
  · exact continuous_cos.comp (continuous_const.mul continuous_id)
  · exact continuous_sin.comp (continuous_const.mul continuous_id)

/-- The separated harmonic `Θ_ℓm(θ) · az_m(φ)`. -/
def Ysep (ℓ m : ℕ) (s : Bool) (θ φ : ℝ) : ℝ := Th ℓ m θ * az m s φ

/-- **The eigen-equation `-Δ_S Y = ℓ(ℓ+1) Y` in flux form**, for `Y = c Θ_ℓm az_m`. With
`∂_θ Y = c Θ' az` and `∂_φ Y = c Θ az'`: `∂_θ(sin θ ∂_θ Y) = c P az`, `∂_φ(∂_φ Y) = -m² c Θ az`, and
`sin θ ∂_θ(sin θ ∂_θ Y) + ∂_φ² Y = -λ_ℓ sin² θ · Y`. -/
theorem eigen (ℓ m : ℕ) (s : Bool) (c θ φ : ℝ) :
    HasDerivAt (fun θ => c * Ysep ℓ m s θ φ) (c * (Th' ℓ m θ * az m s φ)) θ ∧
      HasDerivAt (fun φ => c * Ysep ℓ m s θ φ) (c * (Th ℓ m θ * az' m s φ)) φ ∧
      HasDerivAt (fun θ => sin θ * (c * (Th' ℓ m θ * az m s φ))) (c * (Pd ℓ m θ * az m s φ)) θ ∧
      HasDerivAt (fun φ => c * (Th ℓ m θ * az' m s φ))
        (c * (Th ℓ m θ * (-(m : ℝ) ^ 2 * az m s φ))) φ ∧
      sin θ * (c * (Pd ℓ m θ * az m s φ)) + c * (Th ℓ m θ * (-(m : ℝ) ^ 2 * az m s φ)) =
        -lamℓ ℓ * sin θ ^ 2 * (c * Ysep ℓ m s θ φ) := by
  refine ⟨((hasDerivAt_Th ℓ m θ).mul_const _).const_mul c,
    ((hasDerivAt_az m s φ).const_mul _).const_mul c, ?_,
    ((hasDerivAt_az' m s φ).const_mul _).const_mul c, ?_⟩
  · have e : (fun θ => sin θ * (c * (Th' ℓ m θ * az m s φ))) =
        fun θ => c * (Fl ℓ m θ * az m s φ) :=
      funext fun θ => by rw [← sin_mul_Th']; ring
    rw [e]; exact ((hasDerivAt_Fl ℓ m θ).mul_const _).const_mul c
  · unfold Ysep; linear_combination c * az m s φ * sin_mul_P ℓ m θ

/-! ## 4. Orthogonality -/

lemma integral_cos_intMul {k : ℤ} (hk : k ≠ 0) :
    ∫ φ in (0:ℝ)..2 * π, cos ((k : ℝ) * φ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (f := fun φ => sin ((k : ℝ) * φ) / k) (f' := fun φ => cos ((k : ℝ) * φ))
    (fun φ _ => by
      convert (((hasDerivAt_id' φ).const_mul (k : ℝ)).sin.div_const (k : ℝ)) using 1
      rw [mul_one, mul_div_assoc, div_self hk', mul_one])
    ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  have hs : sin ((k : ℝ) * (2 * π)) = 0 := by
    rw [show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]
  rw [h]
  simp only [hs, mul_zero, sin_zero, zero_div, sub_zero]

lemma integral_sin_intMul (k : ℤ) : ∫ φ in (0:ℝ)..2 * π, sin ((k : ℝ) * φ) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (f := fun φ => -cos ((k : ℝ) * φ) / k) (f' := fun φ => sin ((k : ℝ) * φ))
    (fun φ _ => by
      convert (((hasDerivAt_id' φ).const_mul (k : ℝ)).cos.neg.div_const (k : ℝ)) using 1
      rw [mul_one, neg_mul, neg_neg, mul_div_assoc, div_self hk', mul_one])
    ((continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [h]
  simp only [cos_int_mul_two_pi, mul_zero, cos_zero, sub_self]

lemma integral_cos_intMul_nonneg (k : ℤ) : 0 ≤ ∫ φ in (0:ℝ)..2 * π, cos ((k : ℝ) * φ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Int.cast_zero, zero_mul, cos_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
    positivity
  · rw [integral_cos_intMul hk]

lemma contI {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f MeasureTheory.volume 0 (2 * π) :=
  hf.intervalIntegrable _ _

lemma continuous_cos_intMul (k : ℤ) : Continuous fun φ => cos ((k : ℝ) * φ) :=
  continuous_cos.comp (continuous_const.mul continuous_id)

lemma continuous_sin_intMul (k : ℤ) : Continuous fun φ => sin ((k : ℝ) * φ) :=
  continuous_sin.comp (continuous_const.mul continuous_id)

/-- Product-to-sum for the azimuthal factors. -/
lemma az_mul_az (m m' : ℕ) (s s' : Bool) (φ : ℝ) :
    az m s φ * az m' s' φ =
      match s, s' with
      | false, false => (cos ((((m : ℤ) - m' : ℤ) : ℝ) * φ) + cos ((((m : ℤ) + m' : ℤ) : ℝ) * φ)) / 2
      | true, true => (cos ((((m : ℤ) - m' : ℤ) : ℝ) * φ) - cos ((((m : ℤ) + m' : ℤ) : ℝ) * φ)) / 2
      | false, true => (sin ((((m : ℤ) + m' : ℤ) : ℝ) * φ) - sin ((((m : ℤ) - m' : ℤ) : ℝ) * φ)) / 2
      | true, false => (sin ((((m : ℤ) + m' : ℤ) : ℝ) * φ) + sin ((((m : ℤ) - m' : ℤ) : ℝ) * φ)) / 2 := by
  cases s <;> cases s' <;> simp only [az] <;> push_cast <;>
    simp only [sub_mul, add_mul, cos_add, cos_sub, sin_add, sin_sub] <;> ring

/-- **Orthogonality in `φ`.** Distinct azimuthal data are orthogonal on `[0, 2π]`. -/
theorem integral_az_mul_of_ne {m m' : ℕ} {s s' : Bool} (h : (m, s) ≠ (m', s')) :
    ∫ φ in (0:ℝ)..2 * π, az m s φ * az m' s' φ = 0 := by
  have hsum : ((m : ℤ) + m') = 0 → (m : ℤ) - m' = 0 := fun h0 => by omega
  cases s <;> cases s' <;> simp only [az_mul_az]
  · have hd : (m : ℤ) - m' ≠ 0 := fun h0 => h (by simp only [Prod.mk.injEq, and_true]; omega)
    have hp : (m : ℤ) + m' ≠ 0 := fun h0 => hd (hsum h0)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (contI (continuous_cos_intMul _))
      (contI (continuous_cos_intMul _)), integral_cos_intMul hd, integral_cos_intMul hp]
    simp
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (contI (continuous_sin_intMul _))
      (contI (continuous_sin_intMul _)), integral_sin_intMul, integral_sin_intMul]
    simp
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_add (contI (continuous_sin_intMul _))
      (contI (continuous_sin_intMul _)), integral_sin_intMul, integral_sin_intMul]
    simp
  · have hd : (m : ℤ) - m' ≠ 0 := fun h0 => h (by simp only [Prod.mk.injEq, and_true]; omega)
    have hp : (m : ℤ) + m' ≠ 0 := fun h0 => hd (hsum h0)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (contI (continuous_cos_intMul _))
      (contI (continuous_cos_intMul _)), integral_cos_intMul hd, integral_cos_intMul hp]
    simp

/-- The azimuthal norms are positive (`sin(0 · φ)` is excluded). -/
theorem integral_az_sq_pos {m : ℕ} {s : Bool} (hs : s = true → m ≠ 0) :
    0 < ∫ φ in (0:ℝ)..2 * π, az m s φ * az m s φ := by
  have h0 : ∫ φ in (0:ℝ)..2 * π, cos ((((m : ℤ) - m : ℤ) : ℝ) * φ) = 2 * π := by simp
  have hpi := pi_pos
  cases s <;> simp only [az_mul_az]
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_add (contI (continuous_cos_intMul _))
      (contI (continuous_cos_intMul _)), h0]
    linarith [integral_cos_intMul_nonneg ((m : ℤ) + m)]
  · have hm : (m : ℤ) + m ≠ 0 := by have := hs rfl; omega
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (contI (continuous_cos_intMul _))
      (contI (continuous_cos_intMul _)), h0, integral_cos_intMul hm]
    linarith

/-- A nonzero polynomial does not vanish identically on `(-1, 1)`. -/
lemma exists_eval_ne {p : ℝ[X]} (hp : p ≠ 0) : ∃ z ∈ Ioo (-1:ℝ) 1, p.eval z ≠ 0 := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  exact hp (Polynomial.eq_zero_of_infinite_isRoot p
    (Set.Infinite.mono (fun z hz => h z hz) (Set.Ioo_infinite (by norm_num : (-1:ℝ) < 1))))

/-- The polar norms `∫_0^π sin θ Θ_ℓm² dθ` are positive for `m ≤ ℓ`. -/
theorem integral_Th_sq_pos {ℓ m : ℕ} (hm : m ≤ ℓ) :
    0 < ∫ θ in (0:ℝ)..π, sin θ * (Th ℓ m θ * Th ℓ m θ) := by
  obtain ⟨z, hz, hne⟩ := exists_eval_ne (gP_ne_zero hm)
  have h0 : 0 < arccos z := arccos_pos.2 hz.2
  have hπ : arccos z < π := arccos_lt_pi.2 hz.1
  refine intervalIntegral.integral_pos pi_pos
    ((continuous_sin.mul ((continuous_Th ℓ m).mul (continuous_Th ℓ m))).continuousOn)
    (fun θ hθ => mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2) (mul_self_nonneg _))
    ⟨arccos z, ⟨h0.le, hπ.le⟩, ?_⟩
  have hs : 0 < sin (arccos z) := sin_pos_of_pos_of_lt_pi h0 hπ
  have hT : Th ℓ m (arccos z) ≠ 0 := by
    unfold Th
    rw [cos_arccos hz.1.le hz.2.le]
    exact mul_ne_zero (pow_ne_zero _ hs.ne') hne
  exact mul_pos hs (mul_self_pos.2 hT)

/-- Separation of a sky integral of two separated harmonics. -/
theorem integral_sep (ℓ ℓ' m m' : ℕ) (s s' : Bool) :
    ∫ p, Ysep ℓ m s p.1 p.2 * Ysep ℓ' m' s' p.1 p.2 ∂skyProb =
      (4 * π)⁻¹ * ((∫ θ in (0:ℝ)..π, sin θ * (Th ℓ m θ * Th ℓ' m' θ)) *
        ∫ φ in (0:ℝ)..2 * π, az m s φ * az m' s' φ) := by
  have hc : Continuous fun p : ℝ × ℝ => Ysep ℓ m s p.1 p.2 * Ysep ℓ' m' s' p.1 p.2 := by
    unfold Ysep
    exact (((continuous_Th ℓ m).comp continuous_fst).mul ((continuous_az m s).comp continuous_snd)).mul
      (((continuous_Th ℓ' m').comp continuous_fst).mul ((continuous_az m' s').comp continuous_snd))
  rw [integral_skyProb hc.continuousOn, ← intervalIntegral.integral_mul_const]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [Ysep]
  ring

/-! ## 5. The orthonormal family on `Idx` -/

open NullPenrose.SphericalHodge

/-- The azimuthal order of `j : Fin (2ℓ+1)`: `j` for `j ≤ ℓ`, `j - ℓ` for `j > ℓ`. -/
def mOf (i : Idx) : ℕ := if (i.2 : ℕ) ≤ i.1 then i.2 else (i.2 : ℕ) - i.1

/-- The azimuthal type of `j`: `cos` for `j ≤ ℓ`, `sin` for `j > ℓ`. -/
def sOf (i : Idx) : Bool := decide (i.1 < (i.2 : ℕ))

lemma mOf_le (i : Idx) : mOf i ≤ i.1 := by
  have := i.2.isLt; unfold mOf; split_ifs <;> omega

lemma mOf_ne_zero (i : Idx) : sOf i = true → mOf i ≠ 0 := by
  unfold sOf mOf; intro h; simp only [decide_eq_true_eq] at h; split_ifs <;> omega

lemma idx_eq {i i' : Idx} (hℓ : i.1 = i'.1) (hm : mOf i = mOf i') (hs : sOf i = sOf i') :
    i = i' := by
  obtain ⟨ℓ, j⟩ := i
  obtain ⟨ℓ', j'⟩ := i'
  simp only at hℓ
  subst hℓ
  have hj : j = j' := by
    have h1 := j.isLt
    have h2 := j'.isLt
    apply Fin.ext
    unfold mOf at hm
    unfold sOf at hs
    simp only [decide_eq_decide] at hs hm
    split_ifs at hm with c1 c2 c2 <;> omega
  subst hj
  rfl

/-- The unnormalized harmonic of index `i`. -/
def yRaw (i : Idx) (θ φ : ℝ) : ℝ := Ysep i.1 (mOf i) (sOf i) θ φ

/-- Its squared `L²(skyProb)` norm. -/
def nrm (i : Idx) : ℝ := ∫ p, yRaw i p.1 p.2 * yRaw i p.1 p.2 ∂skyProb

theorem nrm_pos (i : Idx) : 0 < nrm i := by
  unfold nrm yRaw
  rw [integral_sep]
  exact mul_pos (by positivity)
    (mul_pos (integral_Th_sq_pos (mOf_le i)) (integral_az_sq_pos (mOf_ne_zero i)))

theorem integral_yRaw_of_ne {i i' : Idx} (h : i ≠ i') :
    ∫ p, yRaw i p.1 p.2 * yRaw i' p.1 p.2 ∂skyProb = 0 := by
  unfold yRaw
  rw [integral_sep]
  by_cases hm : (mOf i, sOf i) = (mOf i', sOf i')
  · simp only [Prod.mk.injEq] at hm
    obtain ⟨hm1, hs1⟩ := hm
    have hℓ : i.1 ≠ i'.1 := fun hℓ => h (idx_eq hℓ hm1 hs1)
    rw [hm1, integral_Th_orth hℓ]
    simp
  · rw [integral_az_mul_of_ne hm]
    simp

/-- **The concrete real spherical harmonics** `Y_ℓj` in sky coordinates, normalized in
`L²(skyProb)`. -/
def Yh (i : Idx) (θ φ : ℝ) : ℝ := yRaw i θ φ / Real.sqrt (nrm i)

lemma Yh_eq (i : Idx) (θ φ : ℝ) :
    Yh i θ φ = (Real.sqrt (nrm i))⁻¹ * Ysep i.1 (mOf i) (sOf i) θ φ := by
  unfold Yh yRaw; ring

lemma continuous_Yh (i : Idx) : Continuous fun p : ℝ × ℝ => Yh i p.1 p.2 := by
  unfold Yh yRaw Ysep
  exact ((((continuous_Th _ _).comp continuous_fst).mul
    ((continuous_az _ _).comp continuous_snd))).div_const _

/-- **Orthonormality**: `∫ Y_i Y_i' ∂skyProb = δ_ii'` on the harmonic indices. -/
theorem orthonormal_Yh (i i' : Idx) :
    ∫ p, Yh i p.1 p.2 * Yh i' p.1 p.2 ∂skyProb = if i = i' then 1 else 0 := by
  have e : ∀ p : ℝ × ℝ, Yh i p.1 p.2 * Yh i' p.1 p.2 =
      (Real.sqrt (nrm i) * Real.sqrt (nrm i'))⁻¹ * (yRaw i p.1 p.2 * yRaw i' p.1 p.2) :=
    fun p => by unfold Yh; rw [div_mul_div_comm, div_eq_inv_mul]
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul]
  split_ifs with h
  · subst h
    rw [Real.mul_self_sqrt (nrm_pos i).le]
    exact inv_mul_cancel₀ (nrm_pos i).ne'
  · rw [integral_yRaw_of_ne h, mul_zero]

/-- **The eigen-equation for `Y_ℓj`** (`eigen` with the normalizing constant
`c = ‖Y_raw‖⁻¹`): `sin θ ∂_θ(sin θ ∂_θ Y) + ∂_φ² Y = -λ_ℓ sin² θ Y`. -/
theorem eigen_Yh (i : Idx) (θ φ : ℝ) :
    HasDerivAt (fun θ => Yh i θ φ)
        ((Real.sqrt (nrm i))⁻¹ * (Th' i.1 (mOf i) θ * az (mOf i) (sOf i) φ)) θ ∧
      HasDerivAt (fun φ => Yh i θ φ)
        ((Real.sqrt (nrm i))⁻¹ * (Th i.1 (mOf i) θ * az' (mOf i) (sOf i) φ)) φ ∧
      HasDerivAt (fun θ => sin θ * ((Real.sqrt (nrm i))⁻¹ *
          (Th' i.1 (mOf i) θ * az (mOf i) (sOf i) φ)))
        ((Real.sqrt (nrm i))⁻¹ * (Pd i.1 (mOf i) θ * az (mOf i) (sOf i) φ)) θ ∧
      HasDerivAt (fun φ => (Real.sqrt (nrm i))⁻¹ * (Th i.1 (mOf i) θ * az' (mOf i) (sOf i) φ))
        ((Real.sqrt (nrm i))⁻¹ * (Th i.1 (mOf i) θ * (-(mOf i : ℝ) ^ 2 * az (mOf i) (sOf i) φ))) φ ∧
      sin θ * ((Real.sqrt (nrm i))⁻¹ * (Pd i.1 (mOf i) θ * az (mOf i) (sOf i) φ)) +
          (Real.sqrt (nrm i))⁻¹ * (Th i.1 (mOf i) θ * (-(mOf i : ℝ) ^ 2 * az (mOf i) (sOf i) φ)) =
        -lamℓ i.1 * sin θ ^ 2 * Yh i θ φ := by
  simp only [Yh_eq]
  exact eigen _ _ _ _ θ φ

/-- `λ_ℓ = ℓ(ℓ+1)` is the eigenvalue `lam` of `SphericalHodge` on `Idx`, and `lam0` on `Idx0`
(`ℓ = n + 1`). -/
lemma lam_eq (i : Idx) : lam i = lamℓ i.1 := rfl

lemma lam0_eq (i : Idx0) : lam0 i = lamℓ (i.1 + 1) := by
  unfold lam0 lamℓ; push_cast; ring

/-! ## 6. The div–curl correspondence of `SphericalHodge` -/

lemma lamℓ_pos {ℓ : ℕ} (hℓ : ℓ ≠ 0) : 0 < lamℓ ℓ := by
  unfold lamℓ
  have : (0:ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero hℓ
  positivity

/-- The `e_θ` frame component of `X = (a ∇Y + b ⋆∇Y)/√λ_ℓ`, `Y = Θ_ℓm az_m`:
`∇Y = (∂_θ Y, ∂_φ Y / sin θ)`, `⋆∇Y = (-∂_φ Y / sin θ, ∂_θ Y)`. -/
def Xθ (ℓ m : ℕ) (s : Bool) (a b θ φ : ℝ) : ℝ :=
  (a * (Th' ℓ m θ * az m s φ) - b * (Th ℓ m θ * az' m s φ / sin θ)) / Real.sqrt (lamℓ ℓ)

/-- The `e_φ` frame component of `X = (a ∇Y + b ⋆∇Y)/√λ_ℓ`. -/
def Xφ (ℓ m : ℕ) (s : Bool) (a b θ φ : ℝ) : ℝ :=
  (a * (Th ℓ m θ * az' m s φ / sin θ) + b * (Th' ℓ m θ * az m s φ)) / Real.sqrt (lamℓ ℓ)

lemma pd_split (ℓ m : ℕ) (s : Bool) {θ : ℝ} (φ : ℝ) (hs : sin θ ≠ 0) :
    Th ℓ m θ * (-(m : ℝ) ^ 2 * az m s φ) / sin θ =
      -az m s φ * (Pd ℓ m θ + lamℓ ℓ * sin θ * Th ℓ m θ) := by
  rw [div_eq_iff hs]
  linear_combination az m s φ * sin_mul_P ℓ m θ

/-- **Divergence of a mode field** in the flux form of `SphereCalculus.divergence_formula`:
`∂_θ(sin θ X_θ) + ∂_φ X_φ = sin θ · (-√λ_ℓ a Y)`, i.e. `div X = -√λ a Y`. -/
theorem div_mode (ℓ m : ℕ) (s : Bool) (a b : ℝ) (hℓ : ℓ ≠ 0) {θ φ : ℝ} (hs : sin θ ≠ 0) :
    ∃ Dθ Dφ, HasDerivAt (fun θ => sin θ * Xθ ℓ m s a b θ φ) Dθ θ ∧
      HasDerivAt (fun φ => Xφ ℓ m s a b θ φ) Dφ φ ∧
      Dθ + Dφ = sin θ * (-Real.sqrt (lamℓ ℓ) * a * Ysep ℓ m s θ φ) := by
  set r := Real.sqrt (lamℓ ℓ) with hrdef
  have hr : r ≠ 0 := (Real.sqrt_pos.2 (lamℓ_pos hℓ)).ne'
  have hr2 : r ^ 2 = lamℓ ℓ := Real.sq_sqrt (lamℓ_pos hℓ).le
  have hθ : HasDerivAt (fun θ => (a * (Fl ℓ m θ * az m s φ) - b * (Th ℓ m θ * az' m s φ)) / r)
      ((a * (Pd ℓ m θ * az m s φ) - b * (Th' ℓ m θ * az' m s φ)) / r) θ :=
    ((((hasDerivAt_Fl ℓ m θ).mul_const _).const_mul a).fun_sub
      (((hasDerivAt_Th ℓ m θ).mul_const _).const_mul b)).div_const r
  have hev : (fun θ => sin θ * Xθ ℓ m s a b θ φ) =ᶠ[𝓝 θ]
      fun θ => (a * (Fl ℓ m θ * az m s φ) - b * (Th ℓ m θ * az' m s φ)) / r := by
    filter_upwards [continuous_sin.continuousAt.eventually_ne hs] with θ' h'
    unfold Xθ
    rw [← hrdef, ← sin_mul_Th']
    field_simp
  have hφ : HasDerivAt (fun φ => Xφ ℓ m s a b θ φ)
      ((a * (Th ℓ m θ * (-(m : ℝ) ^ 2 * az m s φ) / sin θ) + b * (Th' ℓ m θ * az' m s φ)) / r) φ :=
    (((((hasDerivAt_az' m s φ).const_mul (Th ℓ m θ)).div_const (sin θ)).const_mul a).fun_add
      (((hasDerivAt_az m s φ).const_mul (Th' ℓ m θ)).const_mul b)).div_const r
  refine ⟨_, _, hθ.congr_of_eventuallyEq hev, hφ, ?_⟩
  rw [pd_split ℓ m s φ hs, ← add_div, div_eq_iff hr]
  unfold Ysep
  linear_combination (a * az m s φ * sin θ * Th ℓ m θ) * hr2

/-- **Curl of a mode field**: `∂_θ(sin θ X_φ) - ∂_φ X_θ = sin θ · (-√λ_ℓ b Y)`, i.e.
`curl X = -√λ b Y`. -/
theorem curl_mode (ℓ m : ℕ) (s : Bool) (a b : ℝ) (hℓ : ℓ ≠ 0) {θ φ : ℝ} (hs : sin θ ≠ 0) :
    ∃ Dθ Dφ, HasDerivAt (fun θ => sin θ * Xφ ℓ m s a b θ φ) Dθ θ ∧
      HasDerivAt (fun φ => Xθ ℓ m s a b θ φ) Dφ φ ∧
      Dθ - Dφ = sin θ * (-Real.sqrt (lamℓ ℓ) * b * Ysep ℓ m s θ φ) := by
  set r := Real.sqrt (lamℓ ℓ) with hrdef
  have hr : r ≠ 0 := (Real.sqrt_pos.2 (lamℓ_pos hℓ)).ne'
  have hr2 : r ^ 2 = lamℓ ℓ := Real.sq_sqrt (lamℓ_pos hℓ).le
  have hθ : HasDerivAt (fun θ => (a * (Th ℓ m θ * az' m s φ) + b * (Fl ℓ m θ * az m s φ)) / r)
      ((a * (Th' ℓ m θ * az' m s φ) + b * (Pd ℓ m θ * az m s φ)) / r) θ :=
    ((((hasDerivAt_Th ℓ m θ).mul_const _).const_mul a).fun_add
      (((hasDerivAt_Fl ℓ m θ).mul_const _).const_mul b)).div_const r
  have hev : (fun θ => sin θ * Xφ ℓ m s a b θ φ) =ᶠ[𝓝 θ]
      fun θ => (a * (Th ℓ m θ * az' m s φ) + b * (Fl ℓ m θ * az m s φ)) / r := by
    filter_upwards [continuous_sin.continuousAt.eventually_ne hs] with θ' h'
    unfold Xφ
    rw [← hrdef, ← sin_mul_Th']
    field_simp
  have hφ : HasDerivAt (fun φ => Xθ ℓ m s a b θ φ)
      ((a * (Th' ℓ m θ * az' m s φ) - b * (Th ℓ m θ * (-(m : ℝ) ^ 2 * az m s φ) / sin θ)) / r) φ :=
    ((((hasDerivAt_az m s φ).const_mul (Th' ℓ m θ)).const_mul a).fun_sub
      ((((hasDerivAt_az' m s φ).const_mul (Th ℓ m θ)).div_const (sin θ)).const_mul b)).div_const r
  refine ⟨_, _, hθ.congr_of_eventuallyEq hev, hφ, ?_⟩
  rw [pd_split ℓ m s φ hs, ← sub_div, div_eq_iff hr]
  unfold Ysep
  linear_combination (b * az m s φ * sin θ * Th ℓ m θ) * hr2

/-- **The Hodge bridge.** Let `B` be an ambient `C¹` field tangent to `𝕊²` whose frame
components `(⟨B, e_θ⟩, ⟨B, e_φ⟩)` are those of `X = (a ∇Y + b ⋆∇Y)/√λ_ℓ` away from the poles.
Then `SphereCalculus.divS B = -√λ_ℓ a Y` and `curlS B = -√λ_ℓ b Y`: the coefficient maps
`divC`, `curlC` of `SphericalHodge` (`-√λ` times the `∇`/`⋆∇` coefficients) are the spherical
divergence and curl on single modes. -/
theorem divS_curlS_mode (ℓ m : ℕ) (s : Bool) (a b : ℝ) (hℓ : ℓ ≠ 0) {B : V3 → V3}
    (hB : ContDiff ℝ 1 B) (htan : ∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0)
    (hθc : ∀ θ φ, sin θ ≠ 0 → B (nVec θ φ) ⬝ᵥ eθ θ φ = Xθ ℓ m s a b θ φ)
    (hφc : ∀ θ φ, sin θ ≠ 0 → B (nVec θ φ) ⬝ᵥ eφ θ φ = Xφ ℓ m s a b θ φ)
    {θ φ : ℝ} (hs : sin θ ≠ 0) :
    divS B θ φ = -Real.sqrt (lamℓ ℓ) * a * Ysep ℓ m s θ φ ∧
      curlS B θ φ = -Real.sqrt (lamℓ ℓ) * b * Ysep ℓ m s θ φ := by
  have hn : B (nVec θ φ) ⬝ᵥ nVec θ φ = 0 := htan _ (nVec_dot_self (θ := θ) (φ := φ))
  constructor
  · obtain ⟨Dθ, Dφ, h1, h2, h3⟩ := div_mode ℓ m s a b hℓ (φ := φ) hs
    have ev1 : (fun θ => sin θ * (B (nVec θ φ) ⬝ᵥ eθ θ φ)) =ᶠ[𝓝 θ]
        fun θ => sin θ * Xθ ℓ m s a b θ φ := by
      filter_upwards [continuous_sin.continuousAt.eventually_ne hs] with θ' h'
      rw [hθc θ' φ h']
    have ev2 : (fun φ => B (nVec θ φ) ⬝ᵥ eφ θ φ) = fun φ => Xφ ℓ m s a b θ φ :=
      funext fun φ' => hφc θ φ' hs
    have u1 := (hasDerivAt_flux_θ hB θ φ).unique (h1.congr_of_eventuallyEq ev1)
    have f2 := hasDerivAt_flux_φ hB θ φ
    rw [ev2] at f2
    have u2 := f2.unique h2
    refine mul_left_cancel₀ hs ?_
    unfold divS
    linear_combination u1 + u2 + h3 + 2 * sin θ * hn
  · obtain ⟨Dθ, Dφ, h1, h2, h3⟩ := curl_mode ℓ m s a b hℓ (φ := φ) hs
    have ev1 : (fun θ => sin θ * (B (nVec θ φ) ⬝ᵥ eφ θ φ)) =ᶠ[𝓝 θ]
        fun θ => sin θ * Xφ ℓ m s a b θ φ := by
      filter_upwards [continuous_sin.continuousAt.eventually_ne hs] with θ' h'
      rw [hφc θ' φ h']
    have ev2 : (fun φ => B (nVec θ φ) ⬝ᵥ eθ θ φ) = fun φ => Xθ ℓ m s a b θ φ :=
      funext fun φ' => hθc θ φ' hs
    have u1 := (hasDerivAt_curlflux_θ hB θ φ).unique (h1.congr_of_eventuallyEq ev1)
    have f2 := hasDerivAt_curlflux_φ hB θ φ
    rw [ev2] at f2
    have u2 := f2.unique h2
    refine mul_left_cancel₀ hs ?_
    unfold curlS
    linear_combination u1 - u2 + h3

/-! ## 7. A concrete instance: the gradient of `2x₃` -/

/-- `B(x) = 2(e₃ - x₃ x)`: on `𝕊²` the tangential gradient of `2x₃ = Θ_10(θ)`. -/
def gradZ (x : V3) : V3 := (2 : ℝ) • (![0, 0, 1] - x 2 • x)

lemma contDiff_gradZ : ContDiff ℝ 1 gradZ := by
  unfold gradZ; fun_prop

lemma gradZ_apply (x : V3) (k : Fin 3) : gradZ x k = 2 * ((![0, 0, 1] : V3) k - x 2 * x k) :=
  rfl

lemma gradZ_tan (x : V3) (hx : x ⬝ᵥ x = 1) : gradZ x ⬝ᵥ x = 0 := by
  rw [dot3] at hx ⊢
  simp [gradZ_apply]
  linear_combination (-2 * x 2) * hx

lemma gE_one_one (z : ℝ) : gE 1 1 z = 2 * z := by
  simp [gE, gP, rod]
  norm_num

lemma gE_one_two (z : ℝ) : gE 1 2 z = 2 := by
  show (derivative (derivative (rod 1))).eval z = 2
  simp [rod]
  norm_num

lemma Th_one_zero (θ : ℝ) : Th 1 0 θ = 2 * cos θ := by
  simp [Th, gE_one_one]

lemma Th'_one_zero (θ : ℝ) : Th' 1 0 θ = -(2 * sin θ) := by
  simp [Th', gE_one_two]; ring

lemma lamℓ_one : lamℓ 1 = 2 := by norm_num [lamℓ]

lemma Xθ_gradZ (θ φ : ℝ) : Xθ 1 0 false (Real.sqrt 2) 0 θ φ = -(2 * sin θ) := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  unfold Xθ
  rw [lamℓ_one, Th'_one_zero]
  simp only [az, Nat.cast_zero, zero_mul, cos_zero, mul_one, sub_zero]
  field_simp

lemma Xφ_gradZ (θ φ : ℝ) : Xφ 1 0 false (Real.sqrt 2) 0 θ φ = 0 := by
  simp [Xφ, az']

lemma gradZ_eθ (θ φ : ℝ) : gradZ (nVec θ φ) ⬝ᵥ eθ θ φ = -(2 * sin θ) := by
  rw [dot3]
  simp [gradZ, nVec, eθ]
  linear_combination (-2 * cos θ ^ 2 * sin θ) * sin_sq_add_cos_sq φ

lemma gradZ_eφ (θ φ : ℝ) : gradZ (nVec θ φ) ⬝ᵥ eφ θ φ = 0 := by
  rw [dot3]
  simp [gradZ, nVec, eφ]
  ring

/-- **`div_S ∇(2x₃) = -λ_1 · 2x₃`**, through `divS_curlS_mode`: `div_S B = -4 cos θ` and
`curl_S B = 0` off the poles. -/
theorem divS_gradZ {θ φ : ℝ} (hs : sin θ ≠ 0) :
    divS gradZ θ φ = -(4 * cos θ) ∧ curlS gradZ θ φ = 0 := by
  obtain ⟨h1, h2⟩ := divS_curlS_mode 1 0 false (Real.sqrt 2) 0 one_ne_zero contDiff_gradZ
    gradZ_tan (fun θ φ _ => by rw [gradZ_eθ, Xθ_gradZ]) (fun θ φ _ => by rw [gradZ_eφ, Xφ_gradZ]) hs
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [h1, lamℓ_one]
    simp only [Ysep, Th_one_zero, az, Nat.cast_zero, zero_mul, cos_zero, mul_one]
    linear_combination (-(2 * cos θ)) * hs2
  · rw [h2]; ring

end

end NullPenrose.SphericalHarmonics
