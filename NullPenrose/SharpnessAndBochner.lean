module

public import NullPenrose.ChargedPenrose
public import NullPenrose.GeneralCoframeReduction

/-!
# Sharpness constructions, the fixed-point Bochner identity and general coframe moments

* **Section 6 realization (`tau_one_third_realization`).** The forced-tail family
  `ϕ = 1 + εx`, `ϱ = ϕ²`, `r = s + ϱ`, `q = r²γ`, `Z = 3ϱ² d log ϕ/r²`, `w = Z - d log r`,
  `p₀ = 0`, with zero matter, written in the height coordinate `x = n³` of the round sky
  (`γ = dx²/(1 - x²) + (1 - x²)dφ²`, so a zonal function `F(x)` has `|dF|² = (1 - x²)F'²` and a
  zonal one-form `β = B dx` has `div_γ β = ((1 - x²)B)'`). We verify the three null constraints
  pointwise: focusing `r'' = 0 = -(σ² + j)r` (`six_focusing`), the momentum constraint
  `w' + θw = -div_q B + dθ = d(1/r)` (`six_momentum`), and the transverse constraint
  `(r²p)' = r²(-K_q + div_q w + |w|_q²)` (`six_cross`) with `p(0) = 0` (`six_p0`). Then
  `r³F_{1/3} = 1 + 2ε² - 3ε²x²` on every level (`six_F_third`), the terminal density is
  `R̃³F_τ = 1 + 2ε² - 3ε²x² + (τ - 1/3) 9ε²ϕ⁶(1 - x²)/(T + ϕ²)³` (`six_F_tau`, `six_rZsq`),
  and the sky averages reproduce `FiniteInequality.twoEτ` and `aCirc`, so the realized family
  is exactly the one of `FiniteInequality.tau_one_third_sharp`.
* **General coframe moments.** `TcofM` extends the moment `Tcof` to general `2×2` coframes,
  `𝒯⁺ = ½(∫(kE₁₁ + KE₂₂) + i∫(KE₂₁ - kE₁₂))`, with the bound
  `kernel_moment_of_crit2_M2`.
* **The fixed-point Bochner identity (Lemma 10).** `boch_fixed_point` at a positive maximum of
  `|b|`, separating parallel-transported derivatives from rotation terms, and the a priori
  conclusions `fixed_point_apriori`.
* **`prop:chresolution` (`prop_chresolution_construction`).** An explicit antipodal two-cap
  family with logarithmic capacitary annuli and inner charge bumps; the outer value is fixed by
  the intermediate value theorem and `a∘ → a₊`.
-/

@[expose] public section

namespace NullPenrose.SharpnessAndBochner

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild NullPenrose.FiniteInequality

/-! ## 1. Section 6: the forced-tail family `ϕ = 1 + εx` -/

section Realization

/-- `r = s + ϕ²` with `ϕ = 1 + εx`. -/
def r6 (ε s x : ℝ) : ℝ := s + (1 + ε * x) ^ 2

/-- The `dx`-component of `Z = 3ϱ² d log ϕ/r²`: `Z_x = 3εϕ³/r²`. -/
def Zx6 (ε s x : ℝ) : ℝ := 3 * ε * (1 + ε * x) ^ 3 / (s + (1 + ε * x) ^ 2) ^ 2

/-- The `dx`-component of `d log r = dϱ/r`: `2εϕ/r`. -/
def dlogr6 (ε s x : ℝ) : ℝ := 2 * ε * (1 + ε * x) / (s + (1 + ε * x) ^ 2)

/-- The `dx`-component of `w = Z - d log r`. -/
def wx6 (ε s x : ℝ) : ℝ := Zx6 ε s x - dlogr6 ε s x

/-- `div_γ Z = ∂_x((1 - x²) Z_x)`. -/
def divZ6 (ε s x : ℝ) : ℝ :=
  3 * ε * (-2 * x * (1 + ε * x) ^ 3 / (s + (1 + ε * x) ^ 2) ^ 2 +
    3 * ε * (1 - x ^ 2) * (1 + ε * x) ^ 2 / (s + (1 + ε * x) ^ 2) ^ 2 -
    4 * ε * (1 - x ^ 2) * (1 + ε * x) ^ 4 / (s + (1 + ε * x) ^ 2) ^ 3)

/-- `Δ_γ log r = ∂_x((1 - x²) ∂_x log r)`. -/
def lap6 (ε s x : ℝ) : ℝ :=
  2 * ε * (-2 * x * (1 + ε * x) / (s + (1 + ε * x) ^ 2) +
    ε * (1 - x ^ 2) / (s + (1 + ε * x) ^ 2) -
    2 * ε * (1 - x ^ 2) * (1 + ε * x) ^ 2 / (s + (1 + ε * x) ^ 2) ^ 2)

/-- `div_γ w = div_γ Z - Δ_γ log r`. -/
def divw6 (ε s x : ℝ) : ℝ := divZ6 ε s x - lap6 ε s x

/-- `|Z|_γ² = (1 - x²) Z_x²`. -/
def Zsq6 (ε s x : ℝ) : ℝ := (1 - x ^ 2) * Zx6 ε s x ^ 2

/-- `|w|_γ² = (1 - x²) w_x²`. -/
def wsq6 (ε s x : ℝ) : ℝ := (1 - x ^ 2) * wx6 ε s x ^ 2

/-- The Gauss curvature of `q = r²γ`: `K_q = (1 - Δ_γ log r)/r²`. -/
def K6 (ε s x : ℝ) : ℝ := (1 - lap6 ε s x) / r6 ε s x ^ 2

/-- The conserved value `1 + 2ε² - 3ε²x²`. -/
def P6 (ε x : ℝ) : ℝ := 1 + 2 * ε ^ 2 - 3 * ε ^ 2 * x ^ 2

/-- The transverse expansion, from `r + r²p + r div_γ w + r|Z|_γ²/3 = 1 + 2ε² - 3ε²x²`. -/
def p6 (ε s x : ℝ) : ℝ :=
  (P6 ε x - r6 ε s x - r6 ε s x * divw6 ε s x - r6 ε s x * Zsq6 ε s x / 3) / r6 ε s x ^ 2

/-- The flux `F_τ = K_q + θp/2 + div_q Z + τ|Z|_q²` with `θ = 2/r`, `div_q Z = div_γ Z/r²`,
`|Z|_q² = |Z|_γ²/r²`. -/
def F6 (τ ε s x : ℝ) : ℝ :=
  K6 ε s x + (2 / r6 ε s x) * p6 ε s x / 2 + divZ6 ε s x / r6 ε s x ^ 2 +
    τ * Zsq6 ε s x / r6 ε s x ^ 2

variable {ε s x : ℝ}

lemma r6_pos (hs : 0 ≤ s) (hϕ : 1 + ε * x ≠ 0) : 0 < r6 ε s x := by
  unfold r6; positivity

/-- **Focusing (`eq:focus`)**: `r' = 1` and `r'' = 0 = -(σ² + j) r`, since `q = r²γ` is
shear free and the matter density `j` vanishes. -/
theorem six_focusing (ε x s : ℝ) :
    HasDerivAt (fun s => r6 ε s x) 1 s ∧ HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := by
  refine ⟨?_, hasDerivAt_const s 1⟩
  simpa [r6] using (hasDerivAt_id s).add_const ((1 + ε * x) ^ 2)

/-- `∂_x ϕ = ε`. -/
lemma hasDerivAt_phi6 (ε x : ℝ) : HasDerivAt (fun x : ℝ => 1 + ε * x) ε x := by
  simpa using ((hasDerivAt_id x).const_mul ε).const_add 1

/-- `∂_x(1 - x²) = -2x`. -/
lemma hasDerivAt_oneSubSq (x : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
  simpa using (hasDerivAt_pow 2 x).const_sub 1

/-- The angular derivative of `r`: `∂_x r = 2εϕ`. -/
lemma hasDerivAt_r6_x (ε s x : ℝ) :
    HasDerivAt (fun x => r6 ε s x) (2 * ε * (1 + ε * x)) x := by
  show HasDerivAt (fun x => s + (1 + ε * x) ^ 2) _ x
  have := ((hasDerivAt_phi6 ε x).pow 2).const_add s
  convert this using 1
  push_cast; ring

/-- `d log r = dϱ/r`. -/
lemma hasDerivAt_log_r6_x (h : r6 ε s x ≠ 0) :
    HasDerivAt (fun x => Real.log (r6 ε s x)) (dlogr6 ε s x) x := by
  have := (hasDerivAt_r6_x ε s x).log h
  convert this using 1
  unfold dlogr6 r6; ring

/-- `Z = 3ϱ² d log ϕ/r²`. -/
lemma Zx6_eq (hϕ : 1 + ε * x ≠ 0) :
    Zx6 ε s x = 3 * ((1 + ε * x) ^ 2) ^ 2 * (ε / (1 + ε * x)) / r6 ε s x ^ 2 := by
  unfold Zx6 r6; field_simp

/-- **The divergence of `Z`**: `∂_x((1 - x²)Z_x) = div_γ Z`. -/
theorem hasDerivAt_divZ6 (h : r6 ε s x ≠ 0) :
    HasDerivAt (fun x => (1 - x ^ 2) * Zx6 ε s x) (divZ6 ε s x) x := by
  have hr := hasDerivAt_r6_x ε s x
  have h' : s + (1 + ε * x) ^ 2 ≠ 0 := h
  show HasDerivAt (fun x => (1 - x ^ 2) *
    (3 * ε * (1 + ε * x) ^ 3 / (s + (1 + ε * x) ^ 2) ^ 2)) _ x
  have hq := (((hasDerivAt_phi6 ε x).pow 3).const_mul (3 * ε)).div (hr.pow 2)
    (pow_ne_zero 2 h)
  have := (hasDerivAt_oneSubSq x).mul hq
  convert this using 1
  · funext y; simp [r6]
  · simp only [Pi.pow_apply, Pi.div_apply]
    unfold divZ6 r6
    push_cast
    field_simp
    ring

/-- **The Laplacian of `log r`**: `∂_x((1 - x²) ∂_x log r) = Δ_γ log r`. -/
theorem hasDerivAt_lap6 (h : r6 ε s x ≠ 0) :
    HasDerivAt (fun x => (1 - x ^ 2) * dlogr6 ε s x) (lap6 ε s x) x := by
  have hr := hasDerivAt_r6_x ε s x
  have h' : s + (1 + ε * x) ^ 2 ≠ 0 := h
  show HasDerivAt (fun x => (1 - x ^ 2) * (2 * ε * (1 + ε * x) / (s + (1 + ε * x) ^ 2))) _ x
  have hq := ((hasDerivAt_phi6 ε x).const_mul (2 * ε)).div hr h
  have := (hasDerivAt_oneSubSq x).mul hq
  convert this using 1
  · funext y; simp [r6]
  · simp only [Pi.div_apply]
    unfold lap6 r6
    field_simp
    ring

/-- **The divergence of `w`**: `∂_x((1 - x²) w_x) = div_γ w`. -/
theorem hasDerivAt_divw6 (h : r6 ε s x ≠ 0) :
    HasDerivAt (fun x => (1 - x ^ 2) * wx6 ε s x) (divw6 ε s x) x := by
  have := (hasDerivAt_divZ6 h).fun_sub (hasDerivAt_lap6 h)
  convert this using 1
  · funext y; unfold wx6; ring
  · rfl

/-- `t ↦ 1/(t + ρ)^(n+1)` has derivative `-(n+1)/(t + ρ)^(n+2)`. -/
lemma hasDerivAt_inv_pow_shift (n : ℕ) {ρ s : ℝ} (h : s + ρ ≠ 0) :
    HasDerivAt (fun t => 1 / (t + ρ) ^ (n + 1)) (-((n : ℝ) + 1) / (s + ρ) ^ (n + 2)) s := by
  have hr : HasDerivAt (fun t => t + ρ) 1 s := by simpa using (hasDerivAt_id s).add_const ρ
  have := (hr.pow (n + 1)).inv (pow_ne_zero (n + 1) h)
  convert this using 1
  · funext t; simp
  · simp only [Pi.pow_apply, Nat.add_sub_cancel]
    push_cast; field_simp; ring

/-- **The momentum constraint (`eq:mom`)**: with `B = Id/r`, `θ = 2/r`, `J_m = 0`,
`-div_q B + dθ = -d(1/r) + d(2/r) = d(1/r)`, and `w' + θ w = d(1/r)`, i.e.
`w_x' = -(2/r) w_x + ∂_x(1/r)`. -/
theorem six_momentum (h : r6 ε s x ≠ 0) :
    HasDerivAt (fun x => 1 / r6 ε s x) (-(2 * ε * (1 + ε * x)) / r6 ε s x ^ 2) x ∧
      HasDerivAt (fun s => wx6 ε s x)
        (-(2 / r6 ε s x) * wx6 ε s x + -(2 * ε * (1 + ε * x)) / r6 ε s x ^ 2) s := by
  have h' : s + (1 + ε * x) ^ 2 ≠ 0 := h
  refine ⟨?_, ?_⟩
  · have := (hasDerivAt_r6_x ε s x).inv h
    convert this using 1
    funext y; simp
  · have hZ := (hasDerivAt_inv_pow_shift 1 h').const_mul (3 * ε * (1 + ε * x) ^ 3)
    have hL := (hasDerivAt_inv_pow_shift 0 h').const_mul (2 * ε * (1 + ε * x))
    have := hZ.fun_sub hL
    convert this using 1
    · funext t; unfold wx6 Zx6 dlogr6; ring
    · unfold wx6 Zx6 dlogr6 r6; push_cast; field_simp; ring

/-- The `s`-dependence of `r²p`: away from `r = 0`, `r²p = 1 + 2ε² - 3ε²x² - r - r div_γ w -
r|Z|_γ²/3`. -/
lemma r2p6_eq (h : r6 ε s x ≠ 0) :
    r6 ε s x ^ 2 * p6 ε s x =
      P6 ε x - r6 ε s x - r6 ε s x * divw6 ε s x - r6 ε s x * Zsq6 ε s x / 3 := by
  unfold p6; field_simp

/-- **The transverse constraint (`eq:cross`)** with `ν = 0` and `e = 0`:
`(r²p)' = r²(-K_q + div_q w + |w|_q²)`, where `div_q w = div_γ w/r²` and
`|w|_q² = |w|_γ²/r²`. -/
theorem six_cross (h : r6 ε s x ≠ 0) :
    HasDerivAt (fun s => r6 ε s x ^ 2 * p6 ε s x)
      (r6 ε s x ^ 2 * (-K6 ε s x + divw6 ε s x / r6 ε s x ^ 2 +
        wsq6 ε s x / r6 ε s x ^ 2 + 0 - 3 * 0)) s := by
  have h' : s + (1 + ε * x) ^ 2 ≠ 0 := h
  set ϕ := 1 + ε * x with hϕ
  set A := 1 - x ^ 2 with hA
  set c₀ := P6 ε x - 4 * ε * x * ϕ + 2 * ε ^ 2 * A with hc₀
  set c₁ := 3 * ε * (-2 * x * ϕ ^ 3 + 3 * ε * A * ϕ ^ 2) + 4 * ε ^ 2 * A * ϕ ^ 2 with hc₁
  set c₂ := 12 * ε ^ 2 * A * ϕ ^ 4 with hc₂
  set c₃ := 3 * ε ^ 2 * A * ϕ ^ 6 with hc₃
  -- `r²p` is a Laurent polynomial in `r = s + ϕ²` near `s`
  have hev : (fun s => r6 ε s x ^ 2 * p6 ε s x) =ᶠ[𝓝 s] fun s =>
      c₀ - (s + ϕ ^ 2) - c₁ * (1 / (s + ϕ ^ 2) ^ (0 + 1)) + c₂ * (1 / (s + ϕ ^ 2) ^ (1 + 1)) -
        c₃ * (1 / (s + ϕ ^ 2) ^ (2 + 1)) := by
    have hc : ContinuousAt (fun s => r6 ε s x) s := (six_focusing ε x s).1.continuousAt
    filter_upwards [hc.eventually_ne h] with t ht
    rw [r2p6_eq ht]
    have ht' : t + ϕ ^ 2 ≠ 0 := ht
    unfold r6 divw6 divZ6 lap6 Zsq6 Zx6
    rw [← hϕ, ← hA]
    field_simp
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hr : HasDerivAt (fun s => s + ϕ ^ 2) 1 s := by
    simpa using (hasDerivAt_id s).add_const (ϕ ^ 2)
  have := ((((hasDerivAt_const s c₀).sub hr).sub
    ((hasDerivAt_inv_pow_shift 0 h').const_mul c₁)).add
    ((hasDerivAt_inv_pow_shift 1 h').const_mul c₂)).sub
    ((hasDerivAt_inv_pow_shift 2 h').const_mul c₃)
  convert this using 1
  unfold K6 wsq6 wx6 Zx6 dlogr6 divw6 divZ6 lap6 r6
  rw [← hϕ, ← hA]
  push_cast
  field_simp
  ring


/-- **`p₀ = 0`**: on the initial sphere `r = ϱ`, `w = d log ϕ`, `Z = 3 d log ϕ`, and
`ϱ + ϱ div_γ(d log ϕ) + 3|dϕ|² = ϕ² + ϕΔϕ + 2|dϕ|² = 1 + 2ε² - 3ε²x²`. -/
theorem six_p0 (hϕ : 1 + ε * x ≠ 0) : p6 ε 0 x = 0 := by
  unfold p6 P6 r6 divw6 divZ6 lap6 Zsq6 Zx6
  have h2 : (0 : ℝ) + (1 + ε * x) ^ 2 ≠ 0 := by rw [zero_add]; exact pow_ne_zero 2 hϕ
  rw [div_eq_zero_iff]
  left
  field_simp
  ring

/-- **`r³F_{1/3} = 1 + 2ε² - 3ε²x²` on every level** (the conserved quantity of §6). -/
theorem six_F_third (h : r6 ε s x ≠ 0) : r6 ε s x ^ 3 * F6 (1 / 3) ε s x = P6 ε x := by
  unfold F6 K6 p6 divw6
  field_simp
  ring

/-- `R̃³F_τ = 1 + 2ε² - 3ε²x² + (τ - 1/3) R̃|Z|_γ²` at a level `R̃ = r(s)`. -/
theorem six_F_tau (τ : ℝ) (h : r6 ε s x ≠ 0) :
    r6 ε s x ^ 3 * F6 τ ε s x = P6 ε x + (τ - 1 / 3) * (r6 ε s x * Zsq6 ε s x) := by
  unfold F6 K6 p6 divw6
  field_simp
  ring

/-- `R̃|Z|_γ² = 9ε²ϕ⁶(1 - x²)/(T + ϕ²)³`. -/
theorem six_rZsq (T : ℝ) (h : r6 ε T x ≠ 0) :
    r6 ε T x * Zsq6 ε T x =
      9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) / (T + (1 + ε * x) ^ 2) ^ 3 := by
  have h' : T + (1 + ε * x) ^ 2 ≠ 0 := h
  unfold Zsq6 Zx6 r6
  field_simp
  ring

/-- The doubled terminal energy density `R̃³(F_τ + ν)` at `ν = 0`. -/
def dens6 (τ ε T x : ℝ) : ℝ := r6 ε T x ^ 3 * F6 τ ε T x

lemma dens6_eq {τ T : ℝ} (hT : 0 < T) (ε x : ℝ) :
    dens6 τ ε T x = P6 ε x +
      (τ - 1 / 3) * (9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) / (T + (1 + ε * x) ^ 2) ^ 3) := by
  have h : r6 ε T x ≠ 0 := by unfold r6; positivity
  rw [dens6, six_F_tau τ h, six_rZsq T h]

/-- **Section 6 realized (`tau_one_third_realization`).** For the forced-tail family
`ϕ = 1 + εx` cut at the round affine level `s = T > 0` (so `θ = 2/R̃` there and `q₁ = R̃²γ`):
the sky average of the doubled terminal density is `2𝓔_τ = FiniteInequality.twoEτ τ ε T`, the
initial area radius is `a∘ = ⟨r_i²⟩^{1/2} = FiniteInequality.aCirc ε`, `p₀ = 0`, and hence every
coefficient `τ < 1/3` is violated at small `ε ≠ 0`, while at `τ = 1/3` the bound is strict. -/
theorem tau_one_third_realization :
    (∀ τ ε T : ℝ, 0 < T → avg (fun x => dens6 τ ε T x) = twoEτ τ ε T) ∧
    (∀ ε : ℝ, aCirc ε = Real.sqrt (avg fun x => r6 ε 0 x ^ 2)) ∧
    (∀ ε x : ℝ, 1 + ε * x ≠ 0 → p6 ε 0 x = 0) ∧
    (∀ ε T : ℝ, 0 < T → ε ≠ 0 →
      aCirc ε < avg (fun x => dens6 (1 / 3) ε T x)) ∧
    (∀ τ T : ℝ, τ < 1 / 3 → 0 < T → ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      avg (fun x => dens6 τ ε T x) < aCirc ε) := by
  have havg : ∀ τ ε T : ℝ, 0 < T → avg (fun x => dens6 τ ε T x) = twoEτ τ ε T := by
    intro τ ε T hT
    have hden : ∀ x : ℝ, 0 < T + (1 + ε * x) ^ 2 := fun x => by positivity
    have hc1 : Continuous fun x : ℝ => P6 ε x := by unfold P6; fun_prop
    have hc2 : Continuous fun x : ℝ =>
        9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) / (T + (1 + ε * x) ^ 2) ^ 3 :=
      Continuous.div (f := fun x : ℝ => 9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2))
        (g := fun x : ℝ => (T + (1 + ε * x) ^ 2) ^ 3) (by fun_prop) (by fun_prop)
        (fun x => (pow_pos (hden x) 3).ne')
    unfold avg twoEτ Wcorr avg
    rw [show (fun x => dens6 τ ε T x) = fun x => P6 ε x + (τ - 1 / 3) *
        (9 * ε ^ 2 * (1 + ε * x) ^ 6 * (1 - x ^ 2) / (T + (1 + ε * x) ^ 2) ^ 3) from
      funext fun x => dens6_eq hT ε x]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      ((hc2.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul]
    have he := energy_avg ε
    unfold avg P6 at *
    linarith
  have harea : ∀ ε : ℝ, aCirc ε = Real.sqrt (avg fun x => r6 ε 0 x ^ 2) := fun ε => by
    unfold aCirc
    congr 2
    funext x; unfold r6; ring
  refine ⟨havg, harea, fun ε x hϕ => six_p0 hϕ, fun ε T hT hε => ?_, fun τ T hτ hT => ?_⟩
  · rw [havg _ _ _ hT]
    exact (tau_one_third_sharp.1 ε T).2 hε
  · obtain ⟨ε₀, hε₀, h⟩ := tau_one_third_sharp.2 τ T hτ hT
    exact ⟨ε₀, hε₀, fun ε h1 h2 => by rw [havg _ _ _ hT]; exact h ε h1 h2⟩

end Realization

/-! ## 2. The general `2 × 2` coframe moment `𝒯⁺` -/

section GeneralMoment

open NullPenrose.Matrix2x2 NullPenrose.DelayAndDegree

/-- **The complex-linear part of `𝒦E` in the adapted basis.** With `𝒦 = diag(k, K)`
(`GeneralCoframeReduction.Kmat_adapted`), `(𝒦E)⁺ = ½((kE₁₁ + KE₂₂) + i(KE₂₁ - kE₁₂))` for every
real `2 × 2` matrix `E`. -/
theorem plus_diag_mul (kk KK : ℝ) (E : M2) :
    plus (!![kk, 0; 0, KK] * E) =
      ⟨(kk * E 0 0 + KK * E 1 1) / 2, (KK * E 1 0 - kk * E 0 1) / 2⟩ := by
  apply Complex.ext <;> simp [plus, Matrix.mul_apply, Fin.sum_univ_two]

/-- **`𝒯⁺` for a general `2 × 2` coframe** `E = s Id + N` in the areal variable `ds = dR/D`,
`s = s(R)`: `𝒯⁺ = ½(∫(k E₁₁ + K E₂₂) + i ∫(K E₂₁ - k E₁₂))`. Its real part is the diagonal
moment `DelayAndDegree.Tcof` (`TcofM_re`). -/
def TcofM (a d : ℝ) (N : ℝ → M2) : ℂ :=
  ⟨Tcof a d (fun R => N R 0 0) (fun R => N R 1 1),
    1 / 2 * ∫ R in Ioi a, (Kker a d R * N R 1 0 - k a R * N R 0 1) / D a d R⟩

lemma TcofM_re (a d : ℝ) (N : ℝ → M2) :
    (TcofM a d N).re = Tcof a d (fun R => N R 0 0) (fun R => N R 1 1) := rfl

/-- For a diagonal (symmetric, unrotated) coframe the general moment is the diagonal one. -/
theorem TcofM_diag (a d : ℝ) (e₁ e₂ : ℝ → ℝ) :
    TcofM a d (fun R => !![e₁ R, 0; 0, e₂ R]) = (Tcof a d e₁ e₂ : ℂ) := by
  apply Complex.ext
  · simp [TcofM]
  · simp [TcofM]

variable {a d : ℝ}

/-- The integrand of the rotational (imaginary) part of `TcofM`. -/
def tcofImDens (a d : ℝ) (N : ℝ → M2) (R : ℝ) : ℝ :=
  (Kker a d R * N R 1 0 - k a R * N R 0 1) / D a d R

open Moment in
/-- **`eq:crit2` for a general `2 × 2` coframe.** If every entry of `N = E - s Id` is bounded by
`C_E`, then `|𝒯⁺ - 1|/L ≤ 1/L + 6000 a N_c + 1400 C_E`. The real part is
`DelayAndDegree.kernel_moment_of_crit2`; the rotational (imaginary) part is bounded by
`½ C_E ∫ (k + K)/D = ½ C_E L ∫ critDens ≤ 700 C_E L` (`crit2_first`). -/
theorem kernel_moment_of_crit2_M2 (h : Subcrit a d) {CE : ℝ} {N : ℝ → M2}
    (hm : ∀ i j, AEStronglyMeasurable (fun R => N R i j) (volume.restrict (Ioi a)))
    (hN : ∀ R, a < R → ∀ i j, |N R i j| ≤ CE) :
    IntegrableOn (tcofDens a d (fun R => N R 0 0) (fun R => N R 1 1)) (Ioi a) ∧
    IntegrableOn (tcofImDens a d N) (Ioi a) ∧
    ‖(TcofM a d N - 1) / (Lker a d : ℂ)‖ ≤
      1 / Lker a d + (6000 * a * Nc a d + 1400 * CE) := by
  have ha := h.ha
  have hL := h.Lker_pos
  have hCE : 0 ≤ CE := le_trans (abs_nonneg _) (hN (a + 1) (by linarith) 0 0)
  obtain ⟨hire,hre⟩ := kernel_moment_of_crit2 h (e₁ := fun R => N R 0 0) (e₂ := fun R => N R 1 1)
    (hm 0 0) (hm 1 1)
    (fun R hR => hN R hR 0 0) (fun R hR => hN R hR 1 1)
  set Tr := Tcof a d (fun R => N R 0 0) (fun R => N R 1 1)
  set Im := 1 / 2 * ∫ R in Ioi a, (Kker a d R * N R 1 0 - k a R * N R 0 1) / D a d R
  have hre' : |Tr - 1| / Lker a d ≤ 1 / Lker a d + (6000 * a * Nc a d + 700 * CE) := by
    have e : ((Tr : ℂ) - 1) / (Lker a d : ℂ) = (((Tr - 1) / Lker a d : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hL] at hre
    exact hre
  -- the rotational part
  have hk := (continuousOn_k h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hK := (continuousOn_Kker h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hD := (continuousOn_D h).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (tcofImDens a d N) (volume.restrict (Ioi a)) :=
    (((hK.aemeasurable.mul (hm 1 0).aemeasurable).sub
      (hk.aemeasurable.mul (hm 0 1).aemeasurable)).div hD.aemeasurable).aestronglyMeasurable
  have him : IntegrableOn (tcofImDens a d N) (Ioi a) ∧ |Im| ≤ 700 * CE * Lker a d := by
    have hg : IntegrableOn (fun R => CE * Lker a d * critDens a d R) (Ioi a) :=
      (integrableOn_critDens h).const_mul _
    have hdom : ∀ᵐ R ∂volume.restrict (Ioi a), ‖tcofImDens a d N R‖ ≤ CE * Lker a d * critDens a d R := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
      intro R hR
      have hRa : a ≤ R := le_of_lt hR
      have hD := h.Dpos hRa
      have hk : 0 ≤ k a R := by unfold k; have : 0 < R := lt_of_lt_of_le ha hRa; positivity
      have hK := h.Kker_nonneg hRa
      have h1 := abs_le.1 (hN R hR 1 0)
      have h2 := abs_le.1 (hN R hR 0 1)
      unfold tcofImDens
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hD, div_le_iff₀ hD]
      have e : CE * Lker a d * critDens a d R * D a d R = CE * (k a R + Kker a d R) := by
        unfold critDens; field_simp
      rw [e, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hK,
        mul_le_mul_of_nonneg_left h1.2 hK, mul_le_mul_of_nonneg_left h2.1 hk,
        mul_le_mul_of_nonneg_left h2.2 hk]
    refine ⟨hg.mono' hmeas hdom, ?_⟩
    have hb := norm_integral_le_of_norm_le hg hdom
    unfold tcofImDens at hb
    rw [MeasureTheory.integral_const_mul] at hb
    have c1 := crit2_first h
    have : CE * Lker a d * ∫ R in Ioi a, critDens a d R ≤ CE * Lker a d * 1400 :=
      mul_le_mul_of_nonneg_left c1 (by positivity)
    rw [Real.norm_eq_abs] at hb
    have : |Im| = 1 / 2 * |∫ R in Ioi a, (Kker a d R * N R 1 0 - k a R * N R 0 1) / D a d R| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    nlinarith
  obtain ⟨hiim,him⟩ := him
  refine ⟨hire,hiim,?_⟩
  have hz : (TcofM a d N - 1) / (Lker a d : ℂ) = ⟨(Tr - 1) / Lker a d, Im / Lker a d⟩ := by
    apply Complex.ext <;> simp [TcofM, Complex.div_re, Complex.div_im, Tr, Im] <;>
      field_simp
  rw [hz]
  calc ‖(⟨(Tr - 1) / Lker a d, Im / Lker a d⟩ : ℂ)‖
      ≤ |(Tr - 1) / Lker a d| + |Im / Lker a d| := Complex.norm_le_abs_re_add_abs_im _
    _ = |Tr - 1| / Lker a d + |Im| / Lker a d := by
        rw [abs_div, abs_div, abs_of_pos hL]
    _ ≤ (1 / Lker a d + (6000 * a * Nc a d + 700 * CE)) + 700 * CE := by
        have : |Im| / Lker a d ≤ 700 * CE := by rw [div_le_iff₀ hL]; linarith
        linarith
    _ = 1 / Lker a d + (6000 * a * Nc a d + 1400 * CE) := by ring

end GeneralMoment

/-! ## 3. The fixed-point Bochner identity at a maximum of `|b|` (`eq:boch`, Lemma 10) -/

section FixedPointBochner

open NullPenrose.SphereCalculus

variable {b : V3 → V3} (hb : ContDiff ℝ 2 b) (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
include hb htan

/-- **First-order structure at a positive maximum of `|b|`.** In the frame `(e₁, e₂, n₀)` with
`b(n₀) = d e₁`, `d > 0`: `Db(n₀)e₁ = C e₂ - d n₀` and `Db(n₀)e₂ = F e₂`, where `F = div_S b(n₀)`
and `C = curl_S b(n₀)`; in particular `∇_{e₁}b♯ = C e₂`, `∇_{e₂}b♯ = F e₂`. -/
theorem fderiv_at_max {n₀ e₁ e₂ : V3} {d : ℝ} (hn₀ : n₀ ∈ S2)
    (hmax : ∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) (F : Frame e₁ e₂ n₀) (hbe : b n₀ = d • e₁)
    (hd : 0 < d) :
    fderiv ℝ b n₀ e₁ = curlA b n₀ • e₂ - d • n₀ ∧ fderiv ℝ b n₀ e₂ = divA b n₀ • e₂ := by
  have hn : n₀ ⬝ᵥ n₀ = 1 := hn₀
  have hdb := (contDiff_one_of_two hb).differentiable one_ne_zero n₀
  have hne₁ : n₀ ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm]; exact F.hux
  have hne₂ : n₀ ⬝ᵥ e₂ = 0 := by rw [dotProduct_comm]; exact F.hvx
  obtain ⟨t₁a, -⟩ := great_circle_tests hb hn₀ hmax F.hu hne₁
  obtain ⟨t₂a, -⟩ := great_circle_tests hb hn₀ hmax F.hv hne₂
  have hbe' : ∀ w : V3, w ⬝ᵥ b n₀ = d * (w ⬝ᵥ e₁) := fun w => by
    rw [hbe, dotProduct_smul, smul_eq_mul]
  rw [hbe'] at t₁a t₂a
  have h11 : fderiv ℝ b n₀ e₁ ⬝ᵥ e₁ = 0 :=
    (mul_eq_zero.1 t₁a).resolve_left hd.ne'
  have h21 : fderiv ℝ b n₀ e₂ ⬝ᵥ e₁ = 0 :=
    (mul_eq_zero.1 t₂a).resolve_left hd.ne'
  have hb1 : b n₀ ⬝ᵥ e₁ = d := by rw [hbe, smul_dotProduct, F.hu, smul_eq_mul, mul_one]
  have hb2 : b n₀ ⬝ᵥ e₂ = 0 := by rw [hbe, smul_dotProduct, F.huv, smul_eq_mul, mul_zero]
  have h1n : fderiv ℝ b n₀ e₁ ⬝ᵥ n₀ = -d := by
    rw [tangent_deriv htan hdb hn F.hu hne₁, hb1]
  have h2n : fderiv ℝ b n₀ e₂ ⬝ᵥ n₀ = 0 := by
    rw [tangent_deriv htan hdb hn F.hv hne₂, hb2, neg_zero]
  have hF := F.divA_eq b
  have hC := F.curlA_eq b
  refine ⟨?_, ?_⟩
  · funext i
    rw [F.decomp_apply (fderiv ℝ b n₀ e₁) i, h11, h1n, hC, h21]
    simp; ring
  · funext i
    rw [F.decomp_apply (fderiv ℝ b n₀ e₂) i, h21, h2n, hF, h11]
    simp

/-- **The fixed-point Bochner identity `eq:boch` (Lemma 10).** Suppose `b` solves the fixed-point
equations `div_S b = Σ_d(x, b(x))`, `curl_S b = Σ_c(x, b(x))` on the sphere, with sources
differentiable at `(n₀, b(n₀))`, and `|b|²` is maximal at `n₀` with `b(n₀) = d e₁`, `d > 0`.
Then, separating the parallel-transported derivatives from the rotation of `b`,
`d² + Σ_d² + Σ_c² + d(∂_{e₁}^∥Σ_d - ∂_{e₂}^∥Σ_c) + Σ_c ∂_rotΣ_d - Σ_d ∂_rotΣ_c ≤ 0`, where
`∂_{e₁}^∥Σ = DΣ(e₁, -d n₀)` (move along `e₁`, `b` parallel), `∂_{e₂}^∥Σ = DΣ(e₂, 0)` and
`∂_rotΣ = DΣ(0, d e₂)` (rotate `b` towards `Jb` at fixed `d`); see
`hasDerivAt_parallel_e₁`, `hasDerivAt_parallel_e₂`, `hasDerivAt_rot`. -/
theorem boch_fixed_point {Sd Sc : V3 × V3 → ℝ} {Ld Lc : V3 × V3 →L[ℝ] ℝ}
    {n₀ e₁ e₂ : V3} {d : ℝ} (hn₀ : n₀ ∈ S2)
    (hmax : ∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) (F : Frame e₁ e₂ n₀) (hbe : b n₀ = d • e₁)
    (hd : 0 < d) (hSd : HasFDerivAt Sd Ld (n₀, b n₀)) (hSc : HasFDerivAt Sc Lc (n₀, b n₀))
    (hfixd : ∀ x ∈ S2, divA b x = Sd (x, b x)) (hfixc : ∀ x ∈ S2, curlA b x = Sc (x, b x)) :
    d ^ 2 + Sd (n₀, b n₀) ^ 2 + Sc (n₀, b n₀) ^ 2 +
      d * (Ld (e₁, -d • n₀) - Lc (e₂, 0)) +
      Sc (n₀, b n₀) * Ld (0, d • e₂) - Sd (n₀, b n₀) * Lc (0, d • e₂) ≤ 0 := by
  have hn : n₀ ⬝ᵥ n₀ = 1 := hn₀
  have hdb := (contDiff_one_of_two hb).differentiable one_ne_zero
  have hne₁ : n₀ ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm]; exact F.hux
  have hne₂ : n₀ ⬝ᵥ e₂ = 0 := by rw [dotProduct_comm]; exact F.hvx
  -- the chain rule along the two great circles
  have chain : ∀ (S' : V3 × V3 → ℝ) (L' : V3 × V3 →L[ℝ] ℝ), HasFDerivAt S' L' (n₀, b n₀) →
      ∀ e : V3, HasDerivAt (fun t => S' (gc n₀ e t, b (gc n₀ e t)))
        (L' (e, fderiv ℝ b n₀ e)) 0 := by
    intro S' L' hS0 e
    have hγ := hasDerivAt_gc_zero n₀ e
    have hbγ : HasDerivAt (fun t => b (gc n₀ e t)) (fderiv ℝ b n₀ e) 0 := by
      have hdb' : DifferentiableAt ℝ b (gc n₀ e 0) := by rw [gc_zero]; exact hdb n₀
      have := hdb'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
      rwa [gc_zero] at this
    have hc : HasDerivAt (fun t => (gc n₀ e t, b (gc n₀ e t))) (e, fderiv ℝ b n₀ e) 0 :=
      hγ.prodMk hbγ
    have hS' : HasFDerivAt S' L' (gc n₀ e 0, b (gc n₀ e 0)) := by rw [gc_zero]; exact hS0
    exact hS'.comp_hasDerivAt (0:ℝ) hc
  have hdiv : ddivA b n₀ e₁ = Ld (e₁, fderiv ℝ b n₀ e₁) := by
    have h1 := hasDerivAt_divA_gc hb n₀ e₁
    have h2 := chain Sd Ld hSd e₁
    have he : (fun t => divA b (gc n₀ e₁ t)) = fun t => Sd (gc n₀ e₁ t, b (gc n₀ e₁ t)) :=
      funext fun t => hfixd _ (gc_unit hn F.hu hne₁ t)
    rw [he] at h1
    exact h1.unique h2
  have hcurl : dcurlA b n₀ e₂ = Lc (e₂, fderiv ℝ b n₀ e₂) := by
    have h1 := hasDerivAt_curlA_gc hb n₀ e₂
    have h2 := chain Sc Lc hSc e₂
    have he : (fun t => curlA b (gc n₀ e₂ t)) = fun t => Sc (gc n₀ e₂ t, b (gc n₀ e₂ t)) :=
      funext fun t => hfixc _ (gc_unit hn F.hv hne₂ t)
    rw [he] at h1
    exact h1.unique h2
  obtain ⟨hD1, hD2⟩ := fderiv_at_max hb htan hn₀ hmax F hbe hd
  have hB := bochner_at_max hb htan hn₀ hmax F hbe hd.le
  rw [hdiv, hcurl, hD1, hD2] at hB
  have e1 : ((e₁, curlA b n₀ • e₂ - d • n₀) : V3 × V3) =
      (e₁, -d • n₀) + (curlA b n₀ / d) • ((0 : V3), d • e₂) := by
    ext i
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.neg_apply, neg_smul]
      field_simp
      ring
  have e2 : ((e₂, divA b n₀ • e₂) : V3 × V3) =
      (e₂, (0 : V3)) + (divA b n₀ / d) • ((0 : V3), d • e₂) := by
    ext i
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, zero_add]
      field_simp
  rw [e1, e2, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hB
  rw [← hfixd n₀ hn₀, ← hfixc n₀ hn₀]
  have : d * (Ld (e₁, -d • n₀) + curlA b n₀ / d * Ld (0, d • e₂) -
      (Lc (e₂, 0) + divA b n₀ / d * Lc (0, d • e₂))) =
      d * (Ld (e₁, -d • n₀) - Lc (e₂, 0)) + curlA b n₀ * Ld (0, d • e₂) -
        divA b n₀ * Lc (0, d • e₂) := by
    field_simp
    ring
  linarith

omit hb htan in
/-- `∂_{e₁}^∥Σ = DΣ(e₁, -d n₀)` is the derivative along the great circle in direction `e₁` with
`b(n₀) = d e₁` carried by parallel transport (`d γ₁'(t)`). -/
theorem hasDerivAt_parallel_e₁ {S' : V3 × V3 → ℝ} {L' : V3 × V3 →L[ℝ] ℝ} {n₀ e₁ : V3}
    {d : ℝ} (hS0 : HasFDerivAt S' L' (n₀, d • e₁)) :
    HasDerivAt (fun t => S' (gc n₀ e₁ t, d • (-sin t • n₀ + cos t • e₁)))
      (L' (e₁, -d • n₀)) 0 := by
  have hγ := hasDerivAt_gc_zero n₀ e₁
  have hp := (hasDerivAt_gc' n₀ e₁ 0).const_smul d
  have hc := hγ.prodMk hp
  have hS' : HasFDerivAt S' L' (gc n₀ e₁ 0, d • (-sin 0 • n₀ + cos 0 • e₁)) := by
    simpa [gc_zero] using hS0
  exact (hS'.comp_hasDerivAt (0:ℝ) hc).congr_deriv (by simp [gc_zero, neg_smul, smul_neg])

omit hb htan in
/-- `∂_{e₂}^∥Σ = DΣ(e₂, 0)`: along the great circle in direction `e₂` the parallel transport of
`b(n₀) = d e₁` is constant, since `e₁ ⟂ span(n₀, e₂)`. -/
theorem hasDerivAt_parallel_e₂ {S' : V3 × V3 → ℝ} {L' : V3 × V3 →L[ℝ] ℝ} {n₀ e₁ e₂ : V3}
    {d : ℝ} (hS0 : HasFDerivAt S' L' (n₀, d • e₁)) :
    HasDerivAt (fun t => S' (gc n₀ e₂ t, d • e₁)) (L' (e₂, 0)) 0 := by
  have hc := (hasDerivAt_gc_zero n₀ e₂).prodMk (hasDerivAt_const (0:ℝ) (d • e₁))
  have hS' : HasFDerivAt S' L' (gc n₀ e₂ 0, d • e₁) := by simpa [gc_zero] using hS0
  exact hS'.comp_hasDerivAt (0:ℝ) hc

omit hb htan in
/-- `∂_rotΣ = DΣ(0, d e₂)`: rotate `b = d e₁` towards `Jb = d e₂` at fixed `n₀` and fixed `d`. -/
theorem hasDerivAt_rot {S' : V3 × V3 → ℝ} {L' : V3 × V3 →L[ℝ] ℝ} {n₀ e₁ e₂ : V3}
    {d : ℝ} (hS0 : HasFDerivAt S' L' (n₀, d • e₁)) :
    HasDerivAt (fun t => S' (n₀, d • (cos t • e₁ + sin t • e₂))) (L' (0, d • e₂)) 0 := by
  have hr : HasDerivAt (fun t : ℝ => d • (cos t • e₁ + sin t • e₂))
      (d • (-sin 0 • e₁ + cos 0 • e₂)) 0 :=
    (((hasDerivAt_cos 0).smul_const e₁).add ((hasDerivAt_sin 0).smul_const e₂)).const_smul d
  have hc := (hasDerivAt_const (0:ℝ) n₀).prodMk hr
  have hS' : HasFDerivAt S' L' (n₀, d • (cos 0 • e₁ + sin 0 • e₂)) := by simpa using hS0
  exact (hS'.comp_hasDerivAt (0:ℝ) hc).congr_deriv (by simp)

/-- **The Bochner record at a maximum of a fixed point (Lemma 10).** If `b` is a `C²` tangent
field solving `div_S b = Σ_d(x, b)`, `curl_S b = Σ_c(x, b)` on the sphere, with differentiable
sources whose parallel and rotational derivatives are bounded by `C_E` at every point and every
frame, then at a maximum point `n₀` of `|b|²` there is a genuine `BochnerFit.BochnerMax` record
with `d = max |b|`, `F = Σ_d`, `C = Σ_c`, `n_F = ∂_{e₁}^∥Σ_d`, `m_C = ∂_{e₂}^∥Σ_c`,
`F_ϑ = ∂_rotΣ_d`, `C_ϑ = ∂_rotΣ_c` and `M_E = C_E`. No bound on `∇b` is assumed: the derivative
of the sources through `b` is absorbed into the rotational terms of `eq:boch`. -/
theorem exists_bochnerMax_of_fixed_point {Sd Sc : V3 × V3 → ℝ} {CE : ℝ}
    (hSd : ∀ p, DifferentiableAt ℝ Sd p) (hSc : ∀ p, DifferentiableAt ℝ Sc p)
    (hfixd : ∀ x ∈ S2, divA b x = Sd (x, b x)) (hfixc : ∀ x ∈ S2, curlA b x = Sc (x, b x))
    (hCE : ∀ x ∈ S2, ∀ e₁ e₂ : V3, Frame e₁ e₂ x → ∀ d : ℝ, 0 ≤ d →
      |fderiv ℝ Sd (x, d • e₁) (e₁, -d • x)| + |fderiv ℝ Sc (x, d • e₁) (e₂, 0)| +
        |fderiv ℝ Sd (x, d • e₁) (0, d • e₂)| + |fderiv ℝ Sc (x, d • e₁) (0, d • e₂)| ≤ CE) :
    ∃ n₀ ∈ S2, (∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) ∧
      ∃ e₁ e₂ : V3, Frame e₁ e₂ n₀ ∧ b n₀ = Real.sqrt (b n₀ ⬝ᵥ b n₀) • e₁ ∧
        BochnerFit.BochnerMax (Real.sqrt (b n₀ ⬝ᵥ b n₀)) (divA b n₀) (curlA b n₀)
          (fderiv ℝ Sd (n₀, b n₀) (e₁, -Real.sqrt (b n₀ ⬝ᵥ b n₀) • n₀))
          (fderiv ℝ Sc (n₀, b n₀) (e₂, 0))
          (fderiv ℝ Sd (n₀, b n₀) (0, Real.sqrt (b n₀ ⬝ᵥ b n₀) • e₂))
          (fderiv ℝ Sc (n₀, b n₀) (0, Real.sqrt (b n₀ ⬝ᵥ b n₀) • e₂)) CE := by
  have hcont : ContinuousOn (fun x => b x ⬝ᵥ b x) S2 :=
    (hb.continuous.dotProduct hb.continuous).continuousOn
  obtain ⟨n₀, hn₀, hmax⟩ := isCompact_S2.exists_isMaxOn ⟨_, north_mem_S2⟩ hcont
  have hmax' : ∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀ := fun x hx => hmax hx
  have hn : n₀ ⬝ᵥ n₀ = 1 := hn₀
  set d := Real.sqrt (b n₀ ⬝ᵥ b n₀) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hsq : b n₀ ⬝ᵥ b n₀ = d * d := by
    rw [hd, Real.mul_self_sqrt (dot_self_nonneg' _)]
  obtain ⟨e₁, he₁, hne₁, hbe⟩ : ∃ e₁ : V3, e₁ ⬝ᵥ e₁ = 1 ∧ n₀ ⬝ᵥ e₁ = 0 ∧ b n₀ = d • e₁ := by
    rcases hd0.lt_or_eq with hdpos | hdz
    · refine ⟨d⁻¹ • b n₀, ?_, ?_, ?_⟩
      · rw [smul_dotProduct, dotProduct_smul, hsq, smul_eq_mul, smul_eq_mul]; field_simp
      · rw [dotProduct_smul, dotProduct_comm, htan _ hn, smul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
    · obtain ⟨u, hu, hxu⟩ := exists_unit_tangent hn
      refine ⟨u, hu, hxu, ?_⟩
      rw [← hdz, zero_smul]
      apply eq_zero_of_dot_self_le
      rw [hsq, ← hdz, mul_zero]
  have F := frame_of_tangent hn he₁ hne₁
  refine ⟨n₀, hn₀, hmax', e₁, crossProduct n₀ e₁, F, hbe, ⟨hd0, ?_, ?_⟩⟩
  · rcases hd0.lt_or_eq with hdpos | hdz
    · have h := boch_fixed_point hb htan hn₀ hmax' F hbe hdpos (hSd _).hasFDerivAt
        (hSc _).hasFDerivAt hfixd hfixc
      rw [← hfixd n₀ hn₀, ← hfixc n₀ hn₀] at h
      exact h
    · have h := bochner_at_max hb htan hn₀ hmax' F hbe hd0
      rw [← hdz] at h
      have hF2 : divA b n₀ ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg (curlA b n₀)]) (sq_nonneg _)
      have hC2 : curlA b n₀ ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg (divA b n₀)]) (sq_nonneg _)
      rw [← hd, ← hdz, pow_eq_zero_iff two_ne_zero |>.1 hF2, pow_eq_zero_iff two_ne_zero |>.1 hC2]
      simp
  · have := hCE n₀ hn₀ e₁ (crossProduct n₀ e₁) F d hd0
    rwa [← hbe] at this

/-- **`FitData` from a fixed point (Lemma 10, `A_*` and `δ_*`).** As
`DelayAndDegree.exists_fitData_of_sphereField`, but the Bochner record comes from the fixed-point
identity `eq:boch` with the partial-derivative bound `C_E` on the sources
(`exists_bochnerMax_of_fixed_point`), so no bound on the total derivatives of `div b`, `curl b`
is assumed. -/
theorem exists_fitData_of_fixed_point {Sd Sc : V3 × V3 → ℝ} {CE : ℝ}
    (hSd : ∀ p, DifferentiableAt ℝ Sd p) (hSc : ∀ p, DifferentiableAt ℝ Sc p)
    (hfixd : ∀ x ∈ S2, divA b x = Sd (x, b x)) (hfixc : ∀ x ∈ S2, curlA b x = Sc (x, b x))
    (hCE : ∀ x ∈ S2, ∀ e₁ e₂ : V3, Frame e₁ e₂ x → ∀ d : ℝ, 0 ≤ d →
      |fderiv ℝ Sd (x, d • e₁) (e₁, -d • x)| + |fderiv ℝ Sc (x, d • e₁) (e₂, 0)| +
        |fderiv ℝ Sd (x, d • e₁) (0, d • e₂)| + |fderiv ℝ Sc (x, d • e₁) (0, d • e₂)| ≤ CE)
    {a ubar κ mkm err : ℝ} {ζ : ℂ} {Tplus : ℝ × ℝ → ℂ}
    (ha : 0 < a) (hsub : ∀ x ∈ S2, Real.sqrt (b x ⬝ᵥ b x) < dc a) (hu : 0 < ubar)
    (hκ : 0 ≤ κ)
    (meas_c : Measurable fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2)))
    (int_c : Integrable (fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_invL : Integrable (fun ω : ℝ × ℝ => 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_T : Integrable
      (fun ω : ℝ × ℝ => (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)) skyProb)
    (fit : ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb = ubar)
    (homotopy : ((∫ ω : ℝ × ℝ, 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb : ℝ) : ℂ) * ζ =
      ∫ ω : ℝ × ℝ, (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ) ∂skyProb)
    (kernel_moment : ∀ ω : ℝ × ℝ,
      ‖(Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)‖ ≤
        1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) + κ)
    (htrace : ∀ n₀ ∈ S2, (∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) →
      divA b n₀ = 2 * (1 + ζ.re) / Lker a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) -
        (momentK a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) + mkm) + err)
    (hmk : 0 ≤ mkm) (herr : |err| ≤ CE) :
    ∃ X : BochnerFit.FitData (ℝ × ℝ) skyProb, X.a = a ∧ X.ubar = ubar ∧ X.ζ = ζ ∧
      X.ME = CE ∧ X.κ = κ ∧ ∀ ω : ℝ × ℝ, X.d ω = Real.sqrt (sqS b ω.1 ω.2) := by
  obtain ⟨n₀, hn₀, hmax, e₁, e₂, -, -, hB⟩ :=
    exists_bochnerMax_of_fixed_point hb htan hSd hSc hfixd hfixc hCE
  have hdle : ∀ ω : ℝ × ℝ, Real.sqrt (sqS b ω.1 ω.2) ≤ Real.sqrt (b n₀ ⬝ᵥ b n₀) := fun ω =>
    Real.sqrt_le_sqrt (hmax _ (nVec_dot_self _ _))
  exact ⟨{
      a := a, ubar := ubar, ME := CE, κ := κ, d := fun ω => Real.sqrt (sqS b ω.1 ω.2),
      ζ := ζ, Tplus := Tplus, dmax := Real.sqrt (b n₀ ⬝ᵥ b n₀), F := divA b n₀,
      C := curlA b n₀, nF := _, mC := _, Fθ := _, Cθ := _,
      mkm := mkm, err := err,
      sub := fun ω => ⟨ha, Real.sqrt_nonneg _, lt_of_le_of_lt (hdle ω) (hsub n₀ hn₀)⟩,
      hu := hu, hκ := hκ, meas_c := meas_c, int_c := int_c, int_invL := int_invL,
      int_T := int_T, fit := fit, homotopy := homotopy, kernel_moment := kernel_moment,
      hmax := hdle, sub_max := ⟨ha, Real.sqrt_nonneg _, hsub n₀ hn₀⟩, bochner := hB,
      trace := htrace n₀ hn₀ hmax, hmk := hmk, herr := herr }, rfl, rfl, rfl, rfl, rfl,
    fun _ => rfl⟩

/-- **Lemma 10 (`lem:apriori`), the `A_*`/`δ_*` conclusions at a fixed point.** Under the
hypotheses of `exists_fitData_of_fixed_point`: `ū ≤ a ≤ a_max(ū, C_E) =: A_*`,
`|ζ| ≤ 1 + 2e⁹κ/ū`, `|b| ≤ 3 C_E` on the whole sky, and the uniform subcritical gap
`Δ_c(a, |b|) ≥ Δ_min(ū, C_E, κ) =: δ_* > 0` in every direction. -/
theorem fixed_point_apriori {Sd Sc : V3 × V3 → ℝ} {CE : ℝ}
    (hSd : ∀ p, DifferentiableAt ℝ Sd p) (hSc : ∀ p, DifferentiableAt ℝ Sc p)
    (hfixd : ∀ x ∈ S2, divA b x = Sd (x, b x)) (hfixc : ∀ x ∈ S2, curlA b x = Sc (x, b x))
    (hCE : ∀ x ∈ S2, ∀ e₁ e₂ : V3, Frame e₁ e₂ x → ∀ d : ℝ, 0 ≤ d →
      |fderiv ℝ Sd (x, d • e₁) (e₁, -d • x)| + |fderiv ℝ Sc (x, d • e₁) (e₂, 0)| +
        |fderiv ℝ Sd (x, d • e₁) (0, d • e₂)| + |fderiv ℝ Sc (x, d • e₁) (0, d • e₂)| ≤ CE)
    {a ubar κ mkm err : ℝ} {ζ : ℂ} {Tplus : ℝ × ℝ → ℂ}
    (ha : 0 < a) (hsub : ∀ x ∈ S2, Real.sqrt (b x ⬝ᵥ b x) < dc a) (hu : 0 < ubar)
    (hκ : 0 ≤ κ)
    (meas_c : Measurable fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2)))
    (int_c : Integrable (fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_invL : Integrable (fun ω : ℝ × ℝ => 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2))) skyProb)
    (int_T : Integrable
      (fun ω : ℝ × ℝ => (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)) skyProb)
    (fit : ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb = ubar)
    (homotopy : ((∫ ω : ℝ × ℝ, 1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb : ℝ) : ℂ) * ζ =
      ∫ ω : ℝ × ℝ, (Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ) ∂skyProb)
    (kernel_moment : ∀ ω : ℝ × ℝ,
      ‖(Tplus ω - 1) / (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ)‖ ≤
        1 / Lker a (Real.sqrt (sqS b ω.1 ω.2)) + κ)
    (htrace : ∀ n₀ ∈ S2, (∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) →
      divA b n₀ = 2 * (1 + ζ.re) / Lker a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) -
        (momentK a (Real.sqrt (b n₀ ⬝ᵥ b n₀)) + mkm) + err)
    (hmk : 0 ≤ mkm) (herr : |err| ≤ CE) :
    ubar ≤ a ∧ a ≤ BochnerFit.amax ubar CE ∧ ‖ζ‖ ≤ BochnerFit.Zbound ubar κ ∧
      (∀ ω : ℝ × ℝ, Real.sqrt (sqS b ω.1 ω.2) ≤ 3 * CE) ∧
      ∀ ω : ℝ × ℝ, BochnerFit.Δmin ubar CE κ ≤ Δc a (Real.sqrt (sqS b ω.1 ω.2)) := by
  obtain ⟨X, hXa, hXu, hXz, hXM, hXk, hXd⟩ := exists_fitData_of_fixed_point hb htan hSd hSc
    hfixd hfixc hCE ha hsub hu hκ meas_c int_c int_invL int_T fit homotopy kernel_moment htrace
    hmk herr
  obtain ⟨h1, h2, h3, h4, h5⟩ := X.bochner_apriori_confinement
  simp only [hXa, hXu, hXM, hXz, hXk, hXd] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

end FixedPointBochner

/-! ## 4. `prop:chresolution`: an explicit cap family with fixed low harmonics

Zonal data on the sky, `f(z) = F(1 - |z|)` with `z = cos θ`, are even under the antipodal map
`z ↦ -z`, so their sky mean is `∫₀¹ F(ρ) dρ` in the polar variable `ρ = 1 - |z|` (distance to the
nearer pole) and every odd-degree moment vanishes (`odd_moment_zero`); with no azimuthal modes,
their spherical harmonics through degree `N = 1` are those of their mean. For two antipodal caps
of radius `δ` (`ρ ≤ δ`) put `√u = s + (S - s)k`, with `k = 1` on the inner caps `ρ ≤ δ²` (where
`u = U = R₀(1 - δ⁸)`, `S = √U`), the capacitary interpolation `k = log(δ/ρ)/|log δ|` on the
annulus and `k = 0` outside (`u = v = s²`), and the charge `G = Q/δ²` on the inner caps (mean `Q`).
Since `|du|²/u = 4|d√u|²`, the mean of the doubled energy density
`u + νu³ - Δu + |du|²/u + G²(1/u - 1/R₀)` (the Laplacian has zero mean) is the polynomial
`chMean` in `s` with coefficients the cap moments `⟨k^i⟩ ≤ δ`, the Dirichlet energy
`⟨ρ(2-ρ)k'²⟩ ≤ 2/|log δ|` and the inner-cap term `O(δ⁶)`. The intermediate value theorem then
fixes the prescribed reading exactly, and `a∘ = ⟨u²⟩^{1/2} → a₊`. -/

section Resolution

open NullPenrose.ChargedPenrose

/-- `|log δ|` for `0 < δ < 1`. -/
def Lδ (δ : ℝ) : ℝ := -Real.log δ

/-- The cap shape in the polar variable `ρ`. -/
def capk (δ ρ : ℝ) : ℝ := if ρ ≤ δ ^ 2 then 1 else if ρ ≤ δ then Real.log (δ / ρ) / Lδ δ else 0

/-- Its derivative off the two junction circles `ρ ∈ {δ², δ}`. -/
def capdk (δ ρ : ℝ) : ℝ := if δ ^ 2 < ρ ∧ ρ ≤ δ then -1 / (ρ * Lδ δ) else 0

/-- The cap moments `⟨k^i⟩`. -/
def capK (δ : ℝ) (i : ℕ) : ℝ := ∫ ρ in (0:ℝ)..1, capk δ ρ ^ i

/-- The Dirichlet energy `⟨|dk|²_γ⟩ = ∫₀¹ ρ(2 - ρ) k'² dρ` (`|dk|² = (1 - z²)k_z²`). -/
def capE (δ : ℝ) : ℝ := ∫ ρ in (0:ℝ)..1, ρ * (2 - ρ) * capdk δ ρ ^ 2

/-- The charge bumps on the inner caps. -/
def capG (Q δ ρ : ℝ) : ℝ := if ρ ≤ δ ^ 2 then Q / δ ^ 2 else 0

/-- The inner value `U = R₀(1 - δ⁸)` of `u`. -/
def capU (R₀ δ : ℝ) : ℝ := R₀ * (1 - δ ^ 8)

/-- `S = √U`. -/
def capS (R₀ δ : ℝ) : ℝ := Real.sqrt (capU R₀ δ)

/-- The moments `⟨(s + (S - s)k)ⁿ⟩` expanded binomially in the cap moments. -/
def Mom (δ s S : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), s ^ m * (S - s) ^ (n - m) * (n.choose m : ℝ) * capK δ (n - m)

/-- The inner-cap charge term `⟨G²(1/u - 1/R₀)⟩ = δ²(Q/δ²)²(1/U - 1/R₀)`. -/
def capC (Q R₀ δ : ℝ) : ℝ := δ ^ 2 * (Q / δ ^ 2) ^ 2 * (1 / capU R₀ δ - 1 / R₀)

/-- **The mean doubled energy density of the cap family** at outer value `v = s²`. -/
def chMean (ν Q R₀ δ s : ℝ) : ℝ :=
  Mom δ s (capS R₀ δ) 2 + ν * Mom δ s (capS R₀ δ) 6 + 4 * (capS R₀ δ - s) ^ 2 * capE δ +
    capC Q R₀ δ

/-- **Odd moments of antipodally even zonal data vanish**: `∫_{-1}^{1} z F(1 - |z|) dz = 0`. -/
theorem odd_moment_zero (F : ℝ → ℝ) : ∫ z in (-1:ℝ)..1, z * F (1 - |z|) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 1)
    (fun z => z * F (1 - |z|))
  simp only [neg_neg, abs_neg, neg_mul, intervalIntegral.integral_neg] at h
  linarith

variable {δ : ℝ}

lemma Lδ_pos (h0 : 0 < δ) (h1 : δ < 1) : 0 < Lδ δ := by
  have := Real.log_neg h0 h1; unfold Lδ; linarith

lemma sq_lt_self' (h0 : 0 < δ) (h1 : δ < 1) : δ ^ 2 < δ := by nlinarith

lemma capk_in {ρ : ℝ} (h : ρ ≤ δ ^ 2) : capk δ ρ = 1 := by simp [capk, h]

lemma capk_ann {ρ : ℝ} (h : ρ ∈ Ioc (δ ^ 2) δ) :
    capk δ ρ = Real.log (δ / ρ) / Lδ δ := by
  simp [capk, not_le.2 h.1, h.2]

lemma capk_out (h0 : 0 < δ) (h1 : δ < 1) {ρ : ℝ} (h : δ < ρ) : capk δ ρ = 0 := by
  have := sq_lt_self' h0 h1
  have h' : ¬ρ ≤ δ ^ 2 := by intro h'; linarith
  simp [capk, h', not_le.2 h]

lemma log_ratio_mem (h0 : 0 < δ) (h1 : δ < 1) {ρ : ℝ} (h : ρ ∈ Icc (δ ^ 2) δ) :
    0 ≤ Real.log (δ / ρ) / Lδ δ ∧ Real.log (δ / ρ) / Lδ δ ≤ 1 := by
  have hL := Lδ_pos h0 h1
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) h.1
  refine ⟨div_nonneg (Real.log_nonneg ((one_le_div hρ).2 h.2)) hL.le, ?_⟩
  rw [div_le_one hL]
  have : δ / ρ ≤ δ⁻¹ := by
    rw [div_le_iff₀ hρ, inv_mul_eq_div, le_div_iff₀ h0]; nlinarith [h.1]
  calc Real.log (δ / ρ) ≤ Real.log δ⁻¹ := Real.log_le_log (div_pos h0 hρ) this
    _ = Lδ δ := by rw [Real.log_inv]; rfl

/-- Integrability and value of a function agreeing on `Ι a b` with an integrable one. -/
lemma ii_congr {f g : ℝ → ℝ} {a b : ℝ} (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Set.uIoc a b, f x = g x) :
    IntervalIntegrable f volume a b ∧ ∫ x in a..b, f x = ∫ x in a..b, g x :=
  ⟨hg.congr fun x hx => (h x hx).symm,
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => h x hx)⟩

/-- The three-piece decomposition of the cap moments. -/
lemma capK_split (h0 : 0 < δ) (h1 : δ < 1) (j : ℕ) :
    IntervalIntegrable (fun ρ => capk δ ρ ^ j) volume 0 1 ∧
      capK δ j = δ ^ 2 + (∫ ρ in δ ^ 2..δ, (Real.log (δ / ρ) / Lδ δ) ^ j) + (1 - δ) * 0 ^ j := by
  have hsq := sq_lt_self' h0 h1
  have p1 := ii_congr (f := fun ρ => capk δ ρ ^ j) (g := fun _ => (1:ℝ)) (a := 0) (b := δ ^ 2)
    intervalIntegrable_const fun ρ hρ => by
      rw [uIoc_of_le (by positivity)] at hρ; simp [capk_in hρ.2]
  have hc : ContinuousOn (fun ρ => (Real.log (δ / ρ) / Lδ δ) ^ j) (uIcc (δ ^ 2) δ) := by
    intro ρ hρ
    rw [uIcc_of_le hsq.le] at hρ
    have hρ0 : ρ ≠ 0 := (lt_of_lt_of_le (by positivity) hρ.1).ne'
    exact ((((continuousAt_const.div continuousAt_id hρ0).log
      (div_ne_zero h0.ne' hρ0)).div_const _).pow j).continuousWithinAt
  have p2 := ii_congr (f := fun ρ => capk δ ρ ^ j) (a := δ ^ 2) (b := δ)
    hc.intervalIntegrable fun ρ hρ => by
      rw [uIoc_of_le hsq.le] at hρ; simp only [capk_ann hρ]
  have p3 := ii_congr (f := fun ρ => capk δ ρ ^ j) (g := fun _ => (0:ℝ) ^ j) (a := δ) (b := 1)
    intervalIntegrable_const fun ρ hρ => by
      rw [uIoc_of_le h1.le] at hρ; simp only [capk_out h0 h1 hρ.1]
  refine ⟨(p1.1.trans p2.1).trans p3.1, ?_⟩
  rw [capK, ← intervalIntegral.integral_add_adjacent_intervals (p1.1.trans p2.1) p3.1,
    ← intervalIntegral.integral_add_adjacent_intervals p1.1 p2.1, p1.2, p2.2, p3.2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

lemma capK_zero (h0 : 0 < δ) (h1 : δ < 1) : capK δ 0 = 1 := by
  have := (capK_split h0 h1 0).2
  simp only [pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
  rw [this]; ring

/-- **The cap moments are at most the cap area**: `0 ≤ ⟨kʲ⟩ ≤ δ` for `j ≥ 1`. -/
lemma capK_bounds (h0 : 0 < δ) (h1 : δ < 1) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ capK δ j ∧ capK δ j ≤ δ := by
  have hsq := sq_lt_self' h0 h1
  have hval := (capK_split h0 h1 j).2
  rw [zero_pow (by omega), mul_zero, add_zero] at hval
  have hc : ContinuousOn (fun ρ => (Real.log (δ / ρ) / Lδ δ) ^ j) (uIcc (δ ^ 2) δ) := by
    intro ρ hρ
    rw [uIcc_of_le hsq.le] at hρ
    have hρ0 : ρ ≠ 0 := (lt_of_lt_of_le (by positivity) hρ.1).ne'
    exact ((((continuousAt_const.div continuousAt_id hρ0).log
      (div_ne_zero h0.ne' hρ0)).div_const _).pow j).continuousWithinAt
  have hlo : 0 ≤ ∫ ρ in δ ^ 2..δ, (Real.log (δ / ρ) / Lδ δ) ^ j :=
    intervalIntegral.integral_nonneg hsq.le fun ρ hρ => pow_nonneg (log_ratio_mem h0 h1 hρ).1 j
  have hhi : ∫ ρ in δ ^ 2..δ, (Real.log (δ / ρ) / Lδ δ) ^ j ≤ ∫ _ in δ ^ 2..δ, (1:ℝ) :=
    intervalIntegral.integral_mono_on hsq.le hc.intervalIntegrable intervalIntegrable_const
      fun ρ hρ => pow_le_one₀ (log_ratio_mem h0 h1 hρ).1 (log_ratio_mem h0 h1 hρ).2
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hhi
  constructor <;> nlinarith

/-- **The capacitary Dirichlet energy**: `⟨|dk|²⟩ = (2|log δ| - (δ - δ²))/|log δ|²`, so
`0 ≤ ⟨|dk|²⟩ ≤ 2/|log δ|`. -/
lemma capE_bounds (h0 : 0 < δ) (h1 : δ < 1) : 0 ≤ capE δ ∧ capE δ ≤ 2 / Lδ δ := by
  have hsq := sq_lt_self' h0 h1
  have hL := Lδ_pos h0 h1
  have hnn : 0 ≤ capE δ := intervalIntegral.integral_nonneg zero_le_one fun ρ hρ =>
    mul_nonneg (mul_nonneg hρ.1 (by linarith [hρ.2])) (sq_nonneg _)
  refine ⟨hnn, ?_⟩
  have p1 := ii_congr (f := fun ρ => ρ * (2 - ρ) * capdk δ ρ ^ 2) (g := fun _ => (0:ℝ))
    (a := 0) (b := δ ^ 2) intervalIntegrable_const fun ρ hρ => by
      rw [uIoc_of_le (by positivity)] at hρ
      simp [capdk, not_lt.2 hρ.2]
  have hc : ContinuousOn (fun ρ : ℝ => 2 / Lδ δ ^ 2 * ρ⁻¹ - 1 / Lδ δ ^ 2) (uIcc (δ ^ 2) δ) := by
    intro ρ hρ
    rw [uIcc_of_le hsq.le] at hρ
    have hρ0 : ρ ≠ 0 := (lt_of_lt_of_le (by positivity) hρ.1).ne'
    exact ((continuousAt_const.mul (continuousAt_inv₀ hρ0)).sub
      continuousAt_const).continuousWithinAt
  have p2 := ii_congr (f := fun ρ => ρ * (2 - ρ) * capdk δ ρ ^ 2) (a := δ ^ 2) (b := δ)
    hc.intervalIntegrable fun ρ hρ => by
      rw [uIoc_of_le hsq.le] at hρ
      have hρ0 : ρ ≠ 0 := (lt_trans (by positivity) hρ.1).ne'
      simp only [capdk, hρ.1, hρ.2, and_self, ↓reduceIte]
      field_simp
  have p3 := ii_congr (f := fun ρ => ρ * (2 - ρ) * capdk δ ρ ^ 2) (g := fun _ => (0:ℝ))
    (a := δ) (b := 1) intervalIntegrable_const fun ρ hρ => by
      rw [uIoc_of_le h1.le] at hρ
      simp [capdk, not_le.2 hρ.1]
  have hint : ∫ ρ in δ ^ 2..δ, (2 / Lδ δ ^ 2 * ρ⁻¹ - 1 / Lδ δ ^ 2) =
      2 / Lδ δ ^ 2 * Real.log (δ / δ ^ 2) - (δ - δ ^ 2) * (1 / Lδ δ ^ 2) := by
    have hinv : IntervalIntegrable (fun ρ : ℝ => ρ⁻¹) volume (δ ^ 2) δ := by
      apply ContinuousOn.intervalIntegrable
      intro ρ hρ
      rw [uIcc_of_le hsq.le] at hρ
      exact (continuousAt_inv₀ (lt_of_lt_of_le (by positivity) hρ.1).ne').continuousWithinAt
    rw [intervalIntegral.integral_sub (hinv.const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by positivity) h0, intervalIntegral.integral_const, smul_eq_mul]
  have hlog : Real.log (δ / δ ^ 2) = Lδ δ := by
    rw [show δ / δ ^ 2 = δ⁻¹ by field_simp, Real.log_inv]; rfl
  have hE : capE δ = 2 / Lδ δ ^ 2 * Lδ δ - (δ - δ ^ 2) * (1 / Lδ δ ^ 2) := by
    rw [capE, ← intervalIntegral.integral_add_adjacent_intervals (p1.1.trans p2.1) p3.1,
      ← intervalIntegral.integral_add_adjacent_intervals p1.1 p2.1, p1.2, p2.2, p3.2, hint, hlog]
    simp
  rw [hE]
  have : 0 ≤ (δ - δ ^ 2) * (1 / Lδ δ ^ 2) := mul_nonneg (by linarith) (by positivity)
  have e : 2 / Lδ δ ^ 2 * Lδ δ = 2 / Lδ δ := by field_simp
  linarith

/-- **The charge bumps have mean `Q`.** -/
lemma capG_mean (h0 : 0 < δ) (h1 : δ < 1) (Q : ℝ) : ∫ ρ in (0:ℝ)..1, capG Q δ ρ = Q := by
  have hsq := sq_lt_self' h0 h1
  have p1 := ii_congr (f := capG Q δ) (g := fun _ => Q / δ ^ 2) (a := 0) (b := δ ^ 2)
    intervalIntegrable_const fun ρ hρ => by
      rw [uIoc_of_le (by positivity)] at hρ; simp [capG, hρ.2]
  have p2 := ii_congr (f := capG Q δ) (g := fun _ => (0:ℝ)) (a := δ ^ 2) (b := 1)
    intervalIntegrable_const fun ρ hρ => by
      rw [uIoc_of_le (by nlinarith)] at hρ; simp [capG, not_le.2 hρ.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals p1.1 p2.1, p1.2, p2.2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, add_zero, sub_zero]
  field_simp

/-- **The inner-cap charge term** `⟨G²(1/u - 1/R₀)⟩ = capC`, since `u = U` on the inner caps. -/
lemma capC_eq (h0 : 0 < δ) (h1 : δ < 1) {R₀ : ℝ} (hR : 0 ≤ R₀) (Q s : ℝ) :
    ∫ ρ in (0:ℝ)..1, capG Q δ ρ ^ 2 *
      (1 / (s + (capS R₀ δ - s) * capk δ ρ) ^ 2 - 1 / R₀) = capC Q R₀ δ := by
  have hsq := sq_lt_self' h0 h1
  have hU : 0 ≤ capU R₀ δ := mul_nonneg hR (by nlinarith [pow_le_one₀ h0.le h1.le (n := 8)])
  have p1 := ii_congr (f := fun ρ => capG Q δ ρ ^ 2 *
      (1 / (s + (capS R₀ δ - s) * capk δ ρ) ^ 2 - 1 / R₀))
    (g := fun _ => (Q / δ ^ 2) ^ 2 * (1 / capU R₀ δ - 1 / R₀)) (a := 0) (b := δ ^ 2)
    intervalIntegrable_const fun ρ hρ => by
      rw [uIoc_of_le (by positivity)] at hρ
      simp only [capG, hρ.2, ↓reduceIte, capk_in hρ.2, mul_one, add_sub_cancel, capS,
        Real.sq_sqrt hU]
  have p2 := ii_congr (f := fun ρ => capG Q δ ρ ^ 2 *
      (1 / (s + (capS R₀ δ - s) * capk δ ρ) ^ 2 - 1 / R₀))
    (g := fun _ => (0:ℝ)) (a := δ ^ 2) (b := 1) intervalIntegrable_const fun ρ hρ => by
      rw [uIoc_of_le (by nlinarith)] at hρ; simp [capG, not_le.2 hρ.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals p1.1 p2.1, p1.2, p2.2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, add_zero, sub_zero, capC]
  ring

/-- `capdk` is the derivative of the cap shape on the open annulus. -/
lemma hasDerivAt_capk (h0 : 0 < δ) {ρ : ℝ} (hρ : ρ ∈ Ioo (δ ^ 2) δ) :
    HasDerivAt (capk δ) (capdk δ ρ) ρ := by
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ.1
  have hev : capk δ =ᶠ[𝓝 ρ] fun t => (Real.log δ - Real.log t) / Lδ δ := by
    filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with t ht
    have ht0 : t ≠ 0 := (lt_trans (by positivity) ht.1).ne'
    rw [capk_ann ⟨ht.1, ht.2.le⟩, Real.log_div h0.ne' ht0]
  have hd := ((Real.hasDerivAt_log hρ0.ne').const_sub (Real.log δ)).div_const (Lδ δ)
  simp only [capdk, hρ.1, hρ.2.le, and_self, ↓reduceIte]
  convert hd.congr_of_eventuallyEq hev using 1
  field_simp

/-- `|du|²/u = 4|d√u|²`: for `√u = w` with `w' = (S - s)k'`, `u = w²`, `|du|_γ² = ρ(2-ρ)u'²`. -/
lemma energy_term {ρ w w' : ℝ} (hw : w ≠ 0) :
    ρ * (2 - ρ) * (2 * w * w') ^ 2 / w ^ 2 = 4 * (ρ * (2 - ρ) * w' ^ 2) := by
  field_simp
  ring

/-- The moments are the sky means: `Mom n = ⟨(s + (S - s)k)ⁿ⟩ = ⟨u^{n/2}⟩`. -/
lemma Mom_eq_integral (h0 : 0 < δ) (h1 : δ < 1) (s S : ℝ) (n : ℕ) :
    Mom δ s S n = ∫ ρ in (0:ℝ)..1, (s + (S - s) * capk δ ρ) ^ n := by
  have hexp : ∀ ρ, (s + (S - s) * capk δ ρ) ^ n = ∑ m ∈ Finset.range (n + 1),
      s ^ m * (S - s) ^ (n - m) * (n.choose m : ℝ) * capk δ ρ ^ (n - m) := fun ρ => by
    rw [add_pow]; refine Finset.sum_congr rfl fun m _ => by rw [mul_pow]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun m _ =>
    (capK_split h0 h1 (n - m)).1.const_mul (s ^ m * (S - s) ^ (n - m) * (n.choose m : ℝ))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_const_mul]; rfl

lemma continuous_Mom (S : ℝ) (n : ℕ) : Continuous fun s => Mom δ s S n :=
  continuous_finsetSum _ fun _ _ => by fun_prop

lemma Mom_self (h0 : 0 < δ) (h1 : δ < 1) (S : ℝ) (n : ℕ) : Mom δ S S n = S ^ n := by
  unfold Mom
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => by
    rw [sub_self, zero_pow (by have := Finset.mem_range.1 hm; omega)]; ring]
  simp [capK_zero h0 h1]

/-- **The moments are near those of the constant**: `|⟨wⁿ⟩ - sⁿ| ≤ 2ⁿSⁿδ` for `0 ≤ s ≤ S`. -/
lemma Mom_bound (h0 : 0 < δ) (h1 : δ < 1) {s S : ℝ} (hs : 0 ≤ s) (hsS : s ≤ S) (n : ℕ) :
    |Mom δ s S n - s ^ n| ≤ 2 ^ n * S ^ n * δ := by
  have hS : 0 ≤ S := le_trans hs hsS
  have key : ∀ m ∈ Finset.range n,
      0 ≤ s ^ m * (S - s) ^ (n - m) * (n.choose m : ℝ) * capK δ (n - m) ∧
        s ^ m * (S - s) ^ (n - m) * (n.choose m : ℝ) * capK δ (n - m) ≤
          (n.choose m : ℝ) * (S ^ n * δ) := by
    intro m hm
    have hmn : m < n := Finset.mem_range.1 hm
    obtain ⟨hK0, hK1⟩ := capK_bounds h0 h1 (j := n - m) (by omega)
    have hp0 : 0 ≤ s ^ m * (S - s) ^ (n - m) :=
      mul_nonneg (pow_nonneg hs _) (pow_nonneg (by linarith) _)
    have hp : s ^ m * (S - s) ^ (n - m) ≤ S ^ n := by
      calc s ^ m * (S - s) ^ (n - m) ≤ S ^ m * S ^ (n - m) :=
            mul_le_mul (pow_le_pow_left₀ hs hsS m) (pow_le_pow_left₀ (by linarith) (by linarith) _)
              (pow_nonneg (by linarith) _) (pow_nonneg hS _)
        _ = S ^ n := by rw [← pow_add]; congr 1; omega
    have hc : (0:ℝ) ≤ n.choose m := Nat.cast_nonneg _
    refine ⟨mul_nonneg (mul_nonneg hp0 hc) hK0, ?_⟩
    calc s ^ m * (S - s) ^ (n - m) * (n.choose m : ℝ) * capK δ (n - m)
        ≤ S ^ n * (n.choose m : ℝ) * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hp hc) hK1 hK0 (by positivity)
      _ = (n.choose m : ℝ) * (S ^ n * δ) := by ring
  have hlast : s ^ n * (S - s) ^ (n - n) * (n.choose n : ℝ) * capK δ (n - n) = s ^ n := by
    simp [capK_zero h0 h1]
  unfold Mom
  rw [Finset.sum_range_succ, hlast, add_sub_cancel_right,
    abs_of_nonneg (Finset.sum_nonneg fun m hm => (key m hm).1)]
  have hsum : ∑ m ∈ Finset.range n, (n.choose m : ℝ) ≤ 2 ^ n := by
    have h2 : ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [Finset.sum_range_succ] at h2
    have : (0:ℝ) ≤ n.choose n := Nat.cast_nonneg _
    linarith
  calc ∑ m ∈ Finset.range n, s ^ m * (S - s) ^ (n - m) * (n.choose m : ℝ) * capK δ (n - m)
      ≤ ∑ m ∈ Finset.range n, (n.choose m : ℝ) * (S ^ n * δ) :=
        Finset.sum_le_sum fun m hm => (key m hm).2
    _ = (∑ m ∈ Finset.range n, (n.choose m : ℝ)) * (S ^ n * δ) := by rw [Finset.sum_mul]
    _ ≤ 2 ^ n * (S ^ n * δ) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 2 ^ n * S ^ n * δ := by ring

/-- The error budget `4R₀δ + 64νR₀³δ + 8R₀/|log δ| + ⟨G²(1/u - 1/R₀)⟩`. -/
def Bnd (ν Q R₀ δ : ℝ) : ℝ := 4 * R₀ * δ + ν * (64 * R₀ ^ 3 * δ) + 8 * R₀ * (1 / Lδ δ) + capC Q R₀ δ

lemma capU_le (h0 : 0 < δ) {R₀ : ℝ} (hR : 0 < R₀) : capU R₀ δ ≤ R₀ := by
  unfold capU; nlinarith [pow_pos h0 8]

lemma capU_pos (h0 : 0 < δ) (h1 : δ < 1) {R₀ : ℝ} (hR : 0 < R₀) : 0 < capU R₀ δ := by
  unfold capU; have := pow_lt_one₀ h0.le h1 (n := 8) (by norm_num); nlinarith

lemma capC_nonneg (h0 : 0 < δ) (h1 : δ < 1) {R₀ : ℝ} (hR : 0 < R₀) (Q : ℝ) :
    0 ≤ capC Q R₀ δ := by
  unfold capC
  have hU := capU_pos h0 h1 hR
  have : 1 / R₀ ≤ 1 / capU R₀ δ := one_div_le_one_div_of_le hU (capU_le h0 hR)
  have : 0 ≤ 1 / capU R₀ δ - 1 / R₀ := by linarith
  positivity

/-- **The mean energy density differs from `v + νv³` by at most the error budget.** -/
lemma chMean_bound (h0 : 0 < δ) (h1 : δ < 1) {ν Q R₀ : ℝ} (hν : 0 ≤ ν) (hR : 0 < R₀) {s : ℝ}
    (hs : 0 ≤ s) (hsS : s ≤ capS R₀ δ) :
    |chMean ν Q R₀ δ s - (s ^ 2 + ν * s ^ 6)| ≤ Bnd ν Q R₀ δ := by
  set S := capS R₀ δ
  have hU := capU_pos h0 h1 hR
  have hS2 : S ^ 2 = capU R₀ δ := Real.sq_sqrt hU.le
  have hS2R : S ^ 2 ≤ R₀ := hS2 ▸ capU_le h0 hR
  have hS6 : S ^ 6 ≤ R₀ ^ 3 := by
    rw [show S ^ 6 = (S ^ 2) ^ 3 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hS2R 3
  have m2 := abs_le.1 (Mom_bound h0 h1 hs hsS 2)
  have m6 := abs_le.1 (Mom_bound h0 h1 hs hsS 6)
  obtain ⟨hE0, hE1⟩ := capE_bounds h0 h1
  have hL := Lδ_pos h0 h1
  have hC := capC_nonneg h0 h1 hR Q
  have hSs : (S - s) ^ 2 ≤ R₀ := by nlinarith
  have hEt : 0 ≤ 4 * (S - s) ^ 2 * capE δ ∧ 4 * (S - s) ^ 2 * capE δ ≤ 8 * R₀ * (1 / Lδ δ) := by
    refine ⟨by positivity, ?_⟩
    calc 4 * (S - s) ^ 2 * capE δ ≤ 4 * R₀ * (2 / Lδ δ) :=
          mul_le_mul (by linarith) hE1 hE0 (by positivity)
      _ = 8 * R₀ * (1 / Lδ δ) := by ring
  have h2a : 2 ^ 2 * S ^ 2 * δ ≤ 4 * R₀ * δ := by nlinarith
  have h6a : 2 ^ 6 * S ^ 6 * δ ≤ 64 * R₀ ^ 3 * δ := by nlinarith
  have n6 : ν * (Mom δ s S 6 - s ^ 6) ≤ ν * (64 * R₀ ^ 3 * δ) :=
    mul_le_mul_of_nonneg_left (by linarith [m6.2]) hν
  have n6' : -(ν * (64 * R₀ ^ 3 * δ)) ≤ ν * (Mom δ s S 6 - s ^ 6) := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith [m6.1]) hν
  unfold chMean Bnd
  rw [abs_le]
  constructor <;> nlinarith [m2.1, m2.2, hEt.1, hEt.2]

lemma continuous_chMean (ν Q R₀ δ : ℝ) : Continuous (chMean ν Q R₀ δ) := by
  unfold chMean
  have := continuous_Mom (δ := δ) (capS R₀ δ) 2
  have := continuous_Mom (δ := δ) (capS R₀ δ) 6
  fun_prop

lemma chMean_self (h0 : 0 < δ) (h1 : δ < 1) {ν Q R₀ : ℝ} (hR : 0 < R₀) :
    chMean ν Q R₀ δ (capS R₀ δ) =
      capU R₀ δ + ν * capU R₀ δ ^ 3 + capC Q R₀ δ := by
  have hS2 : capS R₀ δ ^ 2 = capU R₀ δ := Real.sq_sqrt (capU_pos h0 h1 hR).le
  unfold chMean
  rw [Mom_self h0 h1, Mom_self h0 h1, sub_self, hS2, show capS R₀ δ ^ 6 = (capS R₀ δ ^ 2) ^ 3 by
    ring, hS2]
  ring

/-- **`prop:chresolution`, the construction.** For `0 < Q < a₀ < R₀` and `ν ≥ 0` let `a₊` solve
`eq:chres`. The explicit antipodal two-cap family above (`ρ ≤ δ`, inner caps `ρ ≤ δ²` carrying
`u = R₀(1 - δ⁸)` and the charge, capacitary annulus, outer value `v = s(δ)²`) has, for all small
`δ`, mean charge `Q`, vanishing degree-one moments (`odd_moment_zero`), and — with `s(δ)` fixed
by the intermediate value theorem — exactly the prescribed mean doubled energy
`a₊ + νa₊³ = a₀ + νa₀³ + Q²(1/a₀ - 1/R₀)`; its area radius `a∘ = ⟨u²⟩^{1/2}` tends to `a₊`. The
outer value, the error and the area radius are derived (`chMean_bound`, `Mom_bound`), not
postulated, and fed into `tendsto_aC_of_caps`. -/
theorem prop_chresolution_construction {ν Q a₀ R₀ : ℝ} (hν : 0 ≤ ν) (hQ : 0 < Q)
    (hQa : Q < a₀) (haR : a₀ < R₀) :
    ∃ aplus ∈ Ioo a₀ R₀,
      aplus + ν * aplus ^ 3 = a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R₀) ∧
      ∃ s : ℝ → ℝ, (∀ᶠ δ in 𝓝[>] (0:ℝ), 0 ≤ s δ ∧ s δ ≤ capS R₀ δ ∧
          chMean ν Q R₀ δ (s δ) = aplus + ν * aplus ^ 3 ∧
          ∫ ρ in (0:ℝ)..1, capG Q δ ρ = Q) ∧
        Tendsto (fun δ => Real.sqrt (Mom δ (s δ) (capS R₀ δ) 4)) (𝓝[>] 0) (𝓝 aplus) := by
  obtain ⟨x, ⟨hx, hxeq⟩, -⟩ := exists_unique_aplus hν hQ hQa haR
  refine ⟨x, hx, hxeq, ?_⟩
  have ha0 : 0 < a₀ := lt_trans hQ hQa
  have hR : 0 < R₀ := lt_trans ha0 haR
  have hx0 : 0 < x := lt_trans ha0 hx.1
  set X := x + ν * x ^ 3 with hXdef
  have hX : 0 < X := by positivity
  have hXR : X < R₀ + ν * R₀ ^ 3 := by
    have h3 : x ^ 3 < R₀ ^ 3 := pow_lt_pow_left₀ hx.2 hx0.le (by norm_num)
    have := mul_le_mul_of_nonneg_left h3.le hν
    linarith [hx.2]
  -- limits as `δ ↓ 0`
  have t1 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t2 : Tendsto (fun δ : ℝ => 1 / Lδ δ) (𝓝[>] 0) (𝓝 0) := tendsto_log_cutoff_energy
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ using hδ
  have t3 : Tendsto (capC Q R₀) (𝓝[>] 0) (𝓝 0) := by
    have hg : Tendsto (fun δ : ℝ => Q ^ 2 * δ ^ 6 / (R₀ * (1 - δ ^ 8))) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun δ : ℝ => Q ^ 2 * δ ^ 6 / (R₀ * (1 - δ ^ 8))) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hR.ne'])
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
    refine hg.congr' ?_
    filter_upwards [hsmall] with δ hδ
    have h8 : 1 - δ ^ 8 ≠ 0 := (sub_pos.2 (pow_lt_one₀ hδ.1.le hδ.2 (by norm_num))).ne'
    have := hδ.1.ne'
    unfold capC capU
    field_simp
    ring
  have tB : Tendsto (Bnd ν Q R₀) (𝓝[>] 0) (𝓝 0) := by
    have := (((t1.const_mul (4 * R₀)).add ((t1.const_mul (64 * R₀ ^ 3)).const_mul ν)).add
      (t2.const_mul (8 * R₀))).add t3
    simp only [mul_zero, add_zero] at this
    refine this.congr fun δ => ?_
    unfold Bnd; ring
  have tU : Tendsto (fun δ => capU R₀ δ + ν * capU R₀ δ ^ 3) (𝓝[>] 0)
      (𝓝 (R₀ + ν * R₀ ^ 3)) := by
    have hc : Continuous fun δ : ℝ => capU R₀ δ + ν * capU R₀ δ ^ 3 := by unfold capU; fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa [capU] using this
  have eB : ∀ᶠ δ in 𝓝[>] (0:ℝ), Bnd ν Q R₀ δ < X := tB.eventually (gt_mem_nhds hX)
  have eU : ∀ᶠ δ in 𝓝[>] (0:ℝ), X < capU R₀ δ + ν * capU R₀ δ ^ 3 :=
    tU.eventually (lt_mem_nhds hXR)
  -- the intermediate value theorem fixes the reading
  have hgood : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 ∧
      ∃ y ∈ Icc 0 (capS R₀ δ), chMean ν Q R₀ δ y = X := by
    filter_upwards [hsmall, eB, eU] with δ hδ hB hU
    refine ⟨hδ.1, hδ.2, ?_⟩
    have hS0 : 0 ≤ capS R₀ δ := Real.sqrt_nonneg _
    have hlo : chMean ν Q R₀ δ 0 ≤ X := by
      have := (abs_le.1 (chMean_bound hδ.1 hδ.2 (Q := Q) hν hR le_rfl hS0)).2
      norm_num at this; linarith
    have hhi : X ≤ chMean ν Q R₀ δ (capS R₀ δ) := by
      rw [chMean_self hδ.1 hδ.2 hR]; linarith [capC_nonneg hδ.1 hδ.2 hR Q]
    obtain ⟨y, hy, hyX⟩ := intermediate_value_Icc hS0 (continuous_chMean ν Q R₀ δ).continuousOn
      ⟨hlo, hhi⟩
    exact ⟨y, hy, hyX⟩
  classical
  let s : ℝ → ℝ := fun δ =>
    if h : ∃ y ∈ Icc 0 (capS R₀ δ), chMean ν Q R₀ δ y = X then h.choose else 0
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 ∧ 0 ≤ s δ ∧ s δ ≤ capS R₀ δ ∧
      chMean ν Q R₀ δ (s δ) = X := by
    filter_upwards [hgood] with δ ⟨h0, h1, h⟩
    have hsd : s δ = h.choose := dite_eq_left h
    obtain ⟨⟨hy0, hy1⟩, hyX⟩ := h.choose_spec
    exact ⟨h0, h1, by rw [hsd]; exact hy0, by rw [hsd]; exact hy1, by rw [hsd]; exact hyX⟩
  refine ⟨s, ?_, ?_⟩
  · filter_upwards [hs] with δ ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h2, h3, h4, capG_mean h0 h1 Q⟩
  -- feed `tendsto_aC_of_caps`
  have herr : Tendsto (fun δ => X - (s δ ^ 2 + ν * (s δ ^ 2) ^ 3)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tB
    filter_upwards [hs] with δ ⟨h0, h1, h2, h3, h4⟩
    have hb := chMean_bound h0 h1 (Q := Q) hν hR h2 h3
    rw [h4] at hb
    rw [Real.norm_eq_abs, show (s δ ^ 2) ^ 3 = s δ ^ 6 by ring]
    exact hb
  have tB4 : Tendsto (fun δ : ℝ => 2 ^ 4 * R₀ ^ 2 * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using t1.const_mul (2 ^ 4 * R₀ ^ 2)
  have harea : Tendsto (fun δ => Real.sqrt (Mom δ (s δ) (capS R₀ δ) 4) ^ 2 - (s δ ^ 2) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tB4
    filter_upwards [hs] with δ ⟨h0, h1, h2, h3, h4⟩
    have hnn : 0 ≤ Mom δ (s δ) (capS R₀ δ) 4 := by
      rw [Mom_eq_integral h0 h1]
      exact intervalIntegral.integral_nonneg zero_le_one fun ρ _ => by positivity
    have hS4 : capS R₀ δ ^ 4 ≤ R₀ ^ 2 := by
      have hS2 : capS R₀ δ ^ 2 = capU R₀ δ := Real.sq_sqrt (capU_pos h0 h1 hR).le
      rw [show capS R₀ δ ^ 4 = (capS R₀ δ ^ 2) ^ 2 by ring, hS2]
      exact pow_le_pow_left₀ (capU_pos h0 h1 hR).le (capU_le h0 hR) 2
    have hb := Mom_bound h0 h1 h2 h3 4
    rw [Real.sq_sqrt hnn, Real.norm_eq_abs, show (s δ ^ 2) ^ 2 = s δ ^ 4 by ring]
    calc |Mom δ (s δ) (capS R₀ δ) 4 - s δ ^ 4| ≤ 2 ^ 4 * capS R₀ δ ^ 4 * δ := hb
      _ ≤ 2 ^ 4 * R₀ ^ 2 * δ := by nlinarith
  exact tendsto_aC_of_caps (v := fun δ => s δ ^ 2) hν hx0.le (fun δ => sq_nonneg _)
    (fun δ => by ring) herr (fun δ => Real.sqrt_nonneg _) harea

end Resolution

end

end NullPenrose.SharpnessAndBochner
