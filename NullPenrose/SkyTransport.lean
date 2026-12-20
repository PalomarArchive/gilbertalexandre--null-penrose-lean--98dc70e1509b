module

public import NullPenrose.RoundRay
public import NullPenrose.AdaptedFrame
public import NullPenrose.NonzeroImpactFull

/-!
# The sky half of `eq:transport` and solved cones of round generators

The pairing of `eq:transport` with `X = k_a b` in the proof of `prop:first` has a per-ray half
(`RoundRay.Cflat_sub_Cm`: the current square and `eq:rho`) and a sky half: the angular
integration by parts `⟨X·ℒE⟩ = -⟨cof(∇X):E⟩`, exchanged with the radial integral. For round
generators with sky-varying `u` (`ℒE = ∇u`) the sky half is Stokes' theorem for the fields
`Z_s = (s + u) k_a(R_{|b|²}(s)) b`, whose spherical divergence is computed with the impact
derivative of the canonical rays (`RayFamily.hasDerivAt_rayY_y`, `eq:nablaX`), followed by
Fubini on `(0, ∞) × S²`.

* `kap`, `kap'`: the comparison kernel `κ_s(y) = k_a(R_y(s))` and its impact derivative
  `∂_y κ_s = 3a D l/(2R⁴)` (`hasDerivAt_kap`), jointly continuous (`continuousOn_kapC`,
  `continuousOn_kap'C`) and decaying like `(s + a)⁻³`, `(s + a)⁻⁴` (`kap_le`, `kap'_bounds`).
* `divD_Zs`, `integral_divZ_skyProb`: the spherical divergence of `Z_s` and Stokes.
* `sky_pairing_zero`: domination by `C/(s + a)²` and Fubini, so `⟨∫_0^∞ div_S Z_s ds⟩ = 0`.
* `integrand_ray_eq`, `int_integrand_of`: the integrand of `eq:squares` is integrable once
  `r²p₀`, `r²` and `𝒞 - Ξ - lin` are.
* `pairing_skyRay`: the per-ray pairing `∫|w|² - 𝒞 + Ξ + lin = ∫_0^∞ div_S Z_s ds`.
* `RoundSkyCone.toSolved`: a `SolvedNonzeroImpactCone` with `transport` derived.
-/

@[expose] public section

namespace NullPenrose.SkyTransport

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.RayFamily

/-! ## 1. The comparison kernel along the family -/

/-- `κ_s(y) = k_a(R_y(s)) = a/R_y(s)³`. -/
def kap (a y s : ℝ) : ℝ := k a (rayY a y s)

/-- `∂_y κ_s(y) = 3a D_y(R) l(y, R)/(2R⁴)` at `R = R_y(s)`. -/
def kap' (a y s : ℝ) : ℝ :=
  3 * a * DY a y (rayY a y s) * lkerY a y (rayY a y s) / (2 * rayY a y s ^ 4)

lemma rayY_gt_half {a y s : ℝ} (ha : 0 < a) (hy : y ∈ YD a) (hs : 0 ≤ s) :
    a / 2 < rayY a y s :=
  (rayY_spec ha hy (lt_of_lt_of_le (travelY_half_neg ha hy) hs)).1

/-- **The impact derivative of the kernel** (`eq:impactder`, `eq:nablaX`). -/
theorem hasDerivAt_kap {a y s : ℝ} (ha : 0 < a) (hy : y ∈ YD a) (hs : 0 ≤ s) :
    HasDerivAt (fun y => kap a y s) (kap' a y s) y := by
  have hR := rayY_gt_half ha hy hs
  have hR0 : rayY a y s ≠ 0 := (lt_trans (half_pos ha) hR).ne'
  have hray := hasDerivAt_rayY_y ha hy (lt_of_lt_of_le (travelY_half_neg ha hy) hs)
  have hk : HasDerivAt (fun R => a / R ^ 3) (-(3 * a) / rayY a y s ^ 4) (rayY a y s) := by
    have h := (hasDerivAt_pow 3 (rayY a y s)).inv (pow_ne_zero 3 hR0)
    have h2 := h.const_mul a
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun R => ?_)
    · field_simp; ring
    · simp [div_eq_mul_inv]
  have h := hk.comp y hray
  unfold kap kap'
  refine h.congr_deriv ?_
  field_simp

/-- Joint continuity on `YD × [0, ∞)` (clamped in `s`). -/
lemma continuousAt_kap {a y s : ℝ} (ha : 0 < a) (hy : y ∈ YD a) (hs : 0 ≤ s) :
    ContinuousAt (fun p : ℝ × ℝ => kap a p.1 p.2) (y, s) := by
  have hR := rayY_gt_half ha hy hs
  have hc := continuousAt_rayY ha hy (lt_of_lt_of_le (travelY_half_neg ha hy) hs)
  have hk : ContinuousAt (fun R => k a R) (rayY a y s) := by
    unfold k
    exact continuousAt_const.div (continuousAt_id.pow 3)
      (pow_ne_zero 3 (lt_trans (half_pos ha) hR).ne')
  show ContinuousAt (fun p : ℝ × ℝ => k a (rayY a p.1 p.2)) (y, s)
  exact hk.comp_of_eq hc rfl

lemma continuousAt_kap' {a y s : ℝ} (ha : 0 < a) (hy : y ∈ YD a) (hs : 0 ≤ s) :
    ContinuousAt (fun p : ℝ × ℝ => kap' a p.1 p.2) (y, s) := by
  have hR := rayY_gt_half ha hy hs
  have hR0 : rayY a y s ≠ 0 := (lt_trans (half_pos ha) hR).ne'
  have hc := continuousAt_rayY ha hy (lt_of_lt_of_le (travelY_half_neg ha hy) hs)
  have hp : ContinuousAt (fun p : ℝ × ℝ => (p.1, rayY a p.1 p.2)) (y, s) :=
    continuousAt_fst.prodMk hc
  have hD : ContinuousAt (fun p : ℝ × ℝ => DY a p.1 (rayY a p.1 p.2)) (y, s) :=
    ContinuousAt.comp_of_eq (g := fun q : ℝ × ℝ => DY a q.1 q.2)
      (f := fun p : ℝ × ℝ => (p.1, rayY a p.1 p.2)) (continuousAt_DY_joint hR0) hp rfl
  have hl : ContinuousAt (fun p : ℝ × ℝ => lkerY a p.1 (rayY a p.1 p.2)) (y, s) :=
    ContinuousAt.comp_of_eq (g := fun q : ℝ × ℝ => lkerY a q.1 q.2)
      (f := fun p : ℝ × ℝ => (p.1, rayY a p.1 p.2)) (continuousAt_lkerY ha hy hR) hp rfl
  have hnum : ContinuousAt (fun p : ℝ × ℝ =>
      3 * a * DY a p.1 (rayY a p.1 p.2) * lkerY a p.1 (rayY a p.1 p.2)) (y, s) :=
    (continuousAt_const.mul hD).mul hl
  have hden : ContinuousAt (fun p : ℝ × ℝ => 2 * rayY a p.1 p.2 ^ 4) (y, s) :=
    continuousAt_const.mul (hc.pow 4)
  show ContinuousAt (fun p : ℝ × ℝ => 3 * a * DY a p.1 (rayY a p.1 p.2) *
    lkerY a p.1 (rayY a p.1 p.2) / (2 * rayY a p.1 p.2 ^ 4)) (y, s)
  exact hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 4 hR0))

/-- The kernel with `s` clamped to `[0, ∞)`. -/
def kapC (a y s : ℝ) : ℝ := kap a y (max s 0)

/-- The impact derivative with `s` clamped to `[0, ∞)`. -/
def kap'C (a y s : ℝ) : ℝ := kap' a y (max s 0)

lemma continuousOn_kapC {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ => kapC a p.1 p.2) (YD a ×ˢ univ) := fun p hp =>
  ((continuousAt_kap ha hp.1 (le_max_right p.2 0)).comp_of_eq
    (continuousAt_fst.prodMk (continuousAt_snd.max continuousAt_const)) rfl).continuousWithinAt

lemma continuousOn_kap'C {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ => kap'C a p.1 p.2) (YD a ×ˢ univ) := fun p hp =>
  ((continuousAt_kap' ha hp.1 (le_max_right p.2 0)).comp_of_eq
    (continuousAt_fst.prodMk (continuousAt_snd.max continuousAt_const)) rfl).continuousWithinAt

/-! ### Decay of the kernels -/

lemma YD_of_sub {a y : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) : y ∈ YD a :=
  ⟨by nlinarith [sq_nonneg a], hy⟩

/-- `Δ_c` is antitone in the impact. -/
lemma Δc_anti {a y Y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ Y) :
    Δc a (Real.sqrt Y) ≤ Δc a (Real.sqrt y) := by
  unfold Δc
  rw [Real.sq_sqrt hy0, Real.sq_sqrt (le_trans hy0 hyY)]
  have : 0 ≤ dc a ^ 2 := sq_nonneg _
  gcongr

/-- The ray grows linearly, uniformly below a subcritical bound `y ≤ Y`. -/
lemma rayY_ge_lin {a y Y s : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hyY : y ≤ Y) (hY : Y < dc a ^ 2)
    (hs : 0 ≤ s) : Real.sqrt (Δc a (Real.sqrt Y)) / 2 * (s + a) ≤ rayY a y s := by
  have hy : y < dc a ^ 2 := lt_of_le_of_lt hyY hY
  have hr := RoundRay.isRay_round ha hy0 hy
  have h := R_ge_lin hr (RoundRay.rayY_zero_round ha hy0 hy) hs
  have h2 : Real.sqrt (Δc a (Real.sqrt Y)) ≤ Real.sqrt (Δc a (Real.sqrt y)) :=
    Real.sqrt_le_sqrt (Δc_anti hy0 hyY)
  have : 0 ≤ s + a := by linarith
  nlinarith

lemma ΔY_pos {a Y : ℝ} (ha : 0 < a) (hY : Y < dc a ^ 2) :
    0 < Real.sqrt (Δc a (Real.sqrt Y)) :=
  Real.sqrt_pos.2 (Δc_pos ha (Real.sqrt_nonneg _) (RoundRay.sqrt_lt_dc ha hY))

lemma kap_nonneg {a y s : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) (hs : 0 ≤ s) :
    0 ≤ kap a y s := by
  unfold kap k
  have := rayY_gt_half ha (YD_of_sub ha hy0 hy) hs
  have : 0 < rayY a y s := lt_trans (half_pos ha) this
  positivity

/-- `κ_s(y) ≤ a/(c (s + a))³`, `c = √Δ_c(Y)/2`. -/
lemma kap_le {a y Y s : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hyY : y ≤ Y) (hY : Y < dc a ^ 2)
    (hs : 0 ≤ s) :
    kap a y s ≤ a / (Real.sqrt (Δc a (Real.sqrt Y)) / 2 * (s + a)) ^ 3 := by
  have hc := ΔY_pos ha hY
  have hR := rayY_ge_lin ha hy0 hyY hY hs
  have hpos : 0 < Real.sqrt (Δc a (Real.sqrt Y)) / 2 * (s + a) := by
    have : 0 < s + a := by linarith
    positivity
  unfold kap k
  exact div_le_div_of_nonneg_left ha.le (by positivity) (pow_le_pow_left₀ hpos.le hR 3)

/-- `0 ≤ ∂_y κ_s(y) ≤ 3/(2 Δ^{3/2} (c(s + a))⁴)`. -/
lemma kap'_bounds {a y Y s : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hyY : y ≤ Y) (hY : Y < dc a ^ 2)
    (hs : 0 ≤ s) : 0 ≤ kap' a y s ∧ kap' a y s ≤
      3 * a / (2 * (Real.sqrt (Δc a (Real.sqrt Y)) ^ 3 * a)) /
        (Real.sqrt (Δc a (Real.sqrt Y)) / 2 * (s + a)) ^ 4 := by
  have hy : y < dc a ^ 2 := lt_of_le_of_lt hyY hY
  have hc := ΔY_pos ha hY
  have hR := rayY_ge_lin ha hy0 hyY hY hs
  have hr := RoundRay.isRay_round ha hy0 hy
  have hRa : a ≤ rayY a y s := hr.hge s hs
  have hRpos : 0 < rayY a y s := lt_of_lt_of_le ha hRa
  have hsub : Subcrit a (Real.sqrt y) := hr.subcrit
  have hD0 : 0 ≤ DY a y (rayY a y s) := Real.sqrt_nonneg _
  have hD1 : DY a y (rayY a y s) ≤ 1 := by
    have := D_le_one (d := Real.sqrt y) ha hRa
    rwa [D_eq, Real.sq_sqrt hy0] at this
  have hl0 : 0 ≤ lkerY a y (rayY a y s) := by
    have := hsub.lker_nonneg hRa
    rwa [lker_eq, Real.sq_sqrt hy0] at this
  have hl1 : lkerY a y (rayY a y s) ≤ 1 / (Real.sqrt (Δc a (Real.sqrt Y)) ^ 3 * a) := by
    have h1 := hsub.lker_le_Lker hRa
    have h2 := hsub.Lker_le
    rw [lker_eq, Real.sq_sqrt hy0] at h1
    have h3 : Real.sqrt (Δc a (Real.sqrt Y)) ≤ Real.sqrt (Δc a (Real.sqrt y)) :=
      Real.sqrt_le_sqrt (Δc_anti hy0 hyY)
    have h4 : 1 / (Real.sqrt (Δc a (Real.sqrt y)) ^ 3 * a) ≤
        1 / (Real.sqrt (Δc a (Real.sqrt Y)) ^ 3 * a) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le h3 3) ha.le
    linarith
  have hpos : 0 < Real.sqrt (Δc a (Real.sqrt Y)) / 2 * (s + a) := by
    have : 0 < s + a := by linarith
    positivity
  constructor
  · unfold kap'; positivity
  · unfold kap'
    have hR4 : (Real.sqrt (Δc a (Real.sqrt Y)) / 2 * (s + a)) ^ 4 ≤ rayY a y s ^ 4 :=
      pow_le_pow_left₀ hpos.le hR 4
    have hnum : 3 * a * DY a y (rayY a y s) * lkerY a y (rayY a y s) ≤
        3 * a * (1 / (Real.sqrt (Δc a (Real.sqrt Y)) ^ 3 * a)) := by
      have := mul_le_mul hD1 hl1 hl0 zero_le_one
      nlinarith
    calc 3 * a * DY a y (rayY a y s) * lkerY a y (rayY a y s) / (2 * rayY a y s ^ 4)
        ≤ 3 * a * (1 / (Real.sqrt (Δc a (Real.sqrt Y)) ^ 3 * a)) /
            (2 * (Real.sqrt (Δc a (Real.sqrt Y)) / 2 * (s + a)) ^ 4) := by
          apply div_le_div₀ (by positivity) hnum (by positivity)
          exact mul_le_mul_of_nonneg_left hR4 zero_le_two
      _ = _ := by field_simp


/-! ## 2. Stokes on `S²` for fields differentiable along the sphere -/

/-- The spherical divergence `⟨Z' eθ, eθ⟩ + ⟨Z' eφ, eφ⟩` of a derivative along the sphere. -/
def divD (Z' : ℝ → ℝ → (V3 →L[ℝ] V3)) (θ φ : ℝ) : ℝ :=
  Z' θ φ (eθ θ φ) ⬝ᵥ eθ θ φ + Z' θ φ (eφ θ φ) ⬝ᵥ eφ θ φ

/-- **Stokes on `S²`** for a field `Z` that is differentiable at the points of the unit sphere,
tangent to it, with frame derivatives continuous along it: `⟨div_S Z⟩ = 0`. No differentiability
off the sphere is needed. -/
theorem integral_divD_skyProb {Z : V3 → V3} {Z' : ℝ → ℝ → (V3 →L[ℝ] V3)}
    (hZ : ∀ θ φ, HasFDerivAt Z (Z' θ φ) (nVec θ φ))
    (hθ : Continuous fun p : ℝ × ℝ => Z' p.1 p.2 (eθ p.1 p.2))
    (hφ : Continuous fun p : ℝ × ℝ => Z' p.1 p.2 (eφ p.1 p.2))
    (htan : ∀ θ φ, Z (nVec θ φ) ⬝ᵥ nVec θ φ = 0) :
    ∫ p, divD Z' p.1 p.2 ∂skyProb = 0 := by
  have hZn : Continuous fun p : ℝ × ℝ => Z (nVec p.1 p.2) :=
    continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp_of_eq (g := Z) (f := fun p : ℝ × ℝ => nVec p.1 p.2)
        (hZ p.1 p.2).continuousAt continuous_nVec.continuousAt rfl
  have hdθ : ∀ θ φ, HasDerivAt (fun θ => Z (nVec θ φ)) (Z' θ φ (eθ θ φ)) θ := fun θ φ =>
    (hZ θ φ).comp_hasDerivAt θ (hasDerivAt_nVec_θ θ φ)
  have hdφ : ∀ θ φ, HasDerivAt (fun φ => Z (nVec θ φ)) (Z' θ φ (sin θ • eφ θ φ)) φ :=
    fun θ φ => (hZ θ φ).comp_hasDerivAt φ (hasDerivAt_nVec_φ θ φ)
  have hfθ : ∀ θ φ, HasDerivAt (fun θ => sin θ * (Z (nVec θ φ) ⬝ᵥ eθ θ φ))
      (cos θ * (Z (nVec θ φ) ⬝ᵥ eθ θ φ) +
        sin θ * (Z' θ φ (eθ θ φ) ⬝ᵥ eθ θ φ - Z (nVec θ φ) ⬝ᵥ nVec θ φ)) θ := fun θ φ => by
    have h := (hasDerivAt_sin θ).mul (hasDerivAt_dot (hdθ θ φ) (hasDerivAt_eθ_θ θ φ))
    convert h using 1
    rw [dotProduct_neg]; ring
  have hfφ : ∀ θ φ, HasDerivAt (fun φ => Z (nVec θ φ) ⬝ᵥ eφ θ φ)
      (sin θ * (Z' θ φ (eφ θ φ) ⬝ᵥ eφ θ φ - Z (nVec θ φ) ⬝ᵥ nVec θ φ) -
        cos θ * (Z (nVec θ φ) ⬝ᵥ eθ θ φ)) φ := fun θ φ => by
    have h := hasDerivAt_dot (hdφ θ φ) (hasDerivAt_eφ_φ θ φ)
    convert h using 1
    rw [map_smul, smul_dotProduct, dotProduct_neg, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have key := stokes_coord (P := fun θ φ => sin θ * (Z (nVec θ φ) ⬝ᵥ eθ θ φ))
    (W := fun θ φ => Z (nVec θ φ) ⬝ᵥ eφ θ φ) hfθ hfφ ?_ ?_
    (fun φ => by simp) (fun φ => by simp) (fun θ => by
      rw [← zero_add (2 * π), nVec_periodic, eφ_periodic])
  · have hc : ContinuousOn (fun p : ℝ × ℝ => divD Z' p.1 p.2) skyDomain :=
      ((hθ.dotProduct continuous_eθ).add (hφ.dotProduct continuous_eφ)).continuousOn
    rw [integral_skyProb hc]
    have e : ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, sin θ * divD Z' θ φ =
        ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π,
          ((cos θ * (Z (nVec θ φ) ⬝ᵥ eθ θ φ) +
            sin θ * (Z' θ φ (eθ θ φ) ⬝ᵥ eθ θ φ - Z (nVec θ φ) ⬝ᵥ nVec θ φ)) +
          (sin θ * (Z' θ φ (eφ θ φ) ⬝ᵥ eφ θ φ - Z (nVec θ φ) ⬝ᵥ nVec θ φ) -
            cos θ * (Z (nVec θ φ) ⬝ᵥ eθ θ φ))) := by
      congr 1; ext θ; congr 1; ext φ
      rw [htan θ φ, divD]; ring
    simp only
    rw [e, key, mul_zero]
  · exact Continuous.add ((continuous_cos.comp continuous_fst).mul
      (hZn.dotProduct continuous_eθ))
      ((continuous_sin.comp continuous_fst).mul ((hθ.dotProduct continuous_eθ).sub
        (hZn.dotProduct continuous_nVec)))
  · exact Continuous.sub ((continuous_sin.comp continuous_fst).mul
      ((hφ.dotProduct continuous_eφ).sub (hZn.dotProduct continuous_nVec)))
      ((continuous_cos.comp continuous_fst).mul (hZn.dotProduct continuous_eθ))


/-! ## 3. The fields `Z_s = (s + u) κ_s(|b|²) b` and their divergence -/

/-- `Z_s(x) = (s + u(x)) κ_s(|b(x)|²) b(x)`: the field `(s + u) X` of the pairing, with
`X = k_a(R_{|b|²}(s)) b`. -/
def Zs (a : ℝ) (b : V3 → V3) (u : V3 → ℝ) (s : ℝ) (x : V3) : V3 :=
  ((s + u x) * kap a (b x ⬝ᵥ b x) s) • b x

/-- `⟨Db(n) b(n), b(n)⟩`. -/
def βS (b : V3 → V3) (θ φ : ℝ) : ℝ := fderiv ℝ b (nVec θ φ) (b (nVec θ φ)) ⬝ᵥ b (nVec θ φ)

/-- **The divergence of `Z_s`** (`eq:nablaX`):
`div_S Z_s = κ ∇u·b + (s + u)(κ div b + 2κ' ⟨∇_b b, b⟩)`. -/
def divZ (a : ℝ) (b : V3 → V3) (u : V3 → ℝ) (s θ φ : ℝ) : ℝ :=
  kap a (sqS b θ φ) s * fderiv ℝ u (nVec θ φ) (b (nVec θ φ)) +
    (s + u (nVec θ φ)) * (kap a (sqS b θ φ) s * divS b θ φ +
      2 * kap' a (sqS b θ φ) s * βS b θ φ)

lemma differentiableAt_dot_self {b : V3 → V3} {x : V3} (h : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun x => b x ⬝ᵥ b x) x := by
  have hc : ∀ i, DifferentiableAt ℝ (fun x => b x i) x := fun i => differentiableAt_pi.1 h i
  have e : (fun x => b x ⬝ᵥ b x) = fun x => b x 0 * b x 0 + b x 1 * b x 1 + b x 2 * b x 2 :=
    funext fun x => dot3 _ _
  rw [e]
  exact (((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2))

section Field

variable {a : ℝ} (ha : 0 < a) {b : V3 → V3} (hb : ContDiff ℝ 1 b) {u : V3 → ℝ}
  (hu : ContDiff ℝ 1 u) {s : ℝ} (hs : 0 ≤ s)
include ha hb hu hs

lemma differentiableAt_Zs {x : V3} (hy : b x ⬝ᵥ b x ∈ YD a) :
    DifferentiableAt ℝ (Zs a b u s) x := by
  have hbd : DifferentiableAt ℝ b x := hb.differentiable one_ne_zero x
  have hud : DifferentiableAt ℝ u x := hu.differentiable one_ne_zero x
  have hk : DifferentiableAt ℝ (fun x => kap a (b x ⬝ᵥ b x) s) x :=
    DifferentiableAt.comp (g := fun y => kap a y s) (f := fun x => b x ⬝ᵥ b x) x
      (hasDerivAt_kap ha hy hs).differentiableAt (differentiableAt_dot_self hbd)
  exact ((differentiableAt_const _).add hud |>.mul hk).smul hbd

/-- The directional derivative of `Z_s` along a line. -/
lemma hasDerivAt_Zs_line {x₀ v : V3} (hy : b x₀ ⬝ᵥ b x₀ ∈ YD a) :
    HasDerivAt (fun t : ℝ => Zs a b u s (x₀ + t • v))
      (((s + u x₀) * kap a (b x₀ ⬝ᵥ b x₀) s) • fderiv ℝ b x₀ v +
        (fderiv ℝ u x₀ v * kap a (b x₀ ⬝ᵥ b x₀) s + (s + u x₀) *
          (kap' a (b x₀ ⬝ᵥ b x₀) s * (2 * (fderiv ℝ b x₀ v ⬝ᵥ b x₀)))) • b x₀) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x₀
  have hγ0 : x₀ = x₀ + (0:ℝ) • v := by simp
  have hbl : HasDerivAt (fun t : ℝ => b (x₀ + t • v)) (fderiv ℝ b x₀ v) 0 :=
    (hb.differentiable one_ne_zero x₀).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0
  have hul : HasDerivAt (fun t : ℝ => u (x₀ + t • v)) (fderiv ℝ u x₀ v) 0 :=
    (hu.differentiable one_ne_zero x₀).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0
  have hdot := hasDerivAt_dot hbl hbl
  simp only [zero_smul, add_zero] at hdot
  have hk : HasDerivAt (fun t : ℝ => kap a (b (x₀ + t • v) ⬝ᵥ b (x₀ + t • v)) s)
      (kap' a (b x₀ ⬝ᵥ b x₀) s * (fderiv ℝ b x₀ v ⬝ᵥ b x₀ + b x₀ ⬝ᵥ fderiv ℝ b x₀ v)) 0 :=
    HasDerivAt.comp_of_eq (h₂ := fun y => kap a y s) 0 (hasDerivAt_kap ha hy hs) hdot
      (by simp)
  have hc := ((hasDerivAt_const (0:ℝ) s).fun_add hul).fun_mul hk
  have h := hc.smul hbl
  simp only [zero_smul, add_zero, zero_add] at h
  refine h.congr_deriv ?_
  rw [dotProduct_comm (b x₀) (fderiv ℝ b x₀ v)]
  congr 2
  ring

lemma fderiv_Zs_apply {x₀ : V3} (hy : b x₀ ⬝ᵥ b x₀ ∈ YD a) (v : V3) :
    fderiv ℝ (Zs a b u s) x₀ v =
      ((s + u x₀) * kap a (b x₀ ⬝ᵥ b x₀) s) • fderiv ℝ b x₀ v +
        (fderiv ℝ u x₀ v * kap a (b x₀ ⬝ᵥ b x₀) s + (s + u x₀) *
          (kap' a (b x₀ ⬝ᵥ b x₀) s * (2 * (fderiv ℝ b x₀ v ⬝ᵥ b x₀)))) • b x₀ := by
  have hγ : HasDerivAt (fun t : ℝ => x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x₀
  have h1 := (differentiableAt_Zs ha hb hu hs hy).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ
    (by simp)
  exact h1.unique (hasDerivAt_Zs_line ha hb hu hs hy)

/-- **The divergence of `Z_s` on the sphere** is `divZ`. -/
theorem divD_Zs (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
    (hsub : ∀ θ φ, sqS b θ φ ∈ YD a) (θ φ : ℝ) :
    divD (fun θ φ => fderiv ℝ (Zs a b u s) (nVec θ φ)) θ φ = divZ a b u s θ φ := by
  have hy := hsub θ φ
  have hn := htan _ (nVec_dot_self θ φ)
  have hdec := (frameS θ φ).decomp (b (nVec θ φ))
  rw [hn, zero_smul, add_zero] at hdec
  simp only [divD]
  rw [fderiv_Zs_apply ha hb hu hs hy, fderiv_Zs_apply ha hb hu hs hy]
  have hDu : fderiv ℝ u (nVec θ φ) (b (nVec θ φ)) =
      (b (nVec θ φ) ⬝ᵥ eθ θ φ) * fderiv ℝ u (nVec θ φ) (eθ θ φ) +
        (b (nVec θ φ) ⬝ᵥ eφ θ φ) * fderiv ℝ u (nVec θ φ) (eφ θ φ) := by
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hDbv : fderiv ℝ b (nVec θ φ) (b (nVec θ φ)) =
      (b (nVec θ φ) ⬝ᵥ eθ θ φ) • fderiv ℝ b (nVec θ φ) (eθ θ φ) +
        (b (nVec θ φ) ⬝ᵥ eφ θ φ) • fderiv ℝ b (nVec θ φ) (eφ θ φ) := by
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul]
  have hDb : fderiv ℝ b (nVec θ φ) (b (nVec θ φ)) ⬝ᵥ b (nVec θ φ) =
      (b (nVec θ φ) ⬝ᵥ eθ θ φ) * (fderiv ℝ b (nVec θ φ) (eθ θ φ) ⬝ᵥ b (nVec θ φ)) +
        (b (nVec θ φ) ⬝ᵥ eφ θ φ) * (fderiv ℝ b (nVec θ φ) (eφ θ φ) ⬝ᵥ b (nVec θ φ)) := by
    rw [hDbv, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  simp only [divZ, βS, sqS, divS, add_dotProduct, smul_dotProduct, smul_eq_mul, hDu, hDb]
  rw [dotProduct_comm (b (nVec θ φ)) (eθ θ φ), dotProduct_comm (b (nVec θ φ)) (eφ θ φ)]
  ring

end Field


/-! ## 4. Stokes for `Z_s`: `⟨div_S Z_s⟩ = 0` -/

section SkyStokes

variable {a : ℝ} (ha : 0 < a) {b : V3 → V3} (hb : ContDiff ℝ 1 b) {u : V3 → ℝ}
  (hu : ContDiff ℝ 1 u) (hsub : ∀ θ φ, sqS b θ φ ∈ YD a)
include ha hb hu hsub

omit ha hu hsub in
lemma continuous_sqS1 : Continuous fun p : ℝ × ℝ => sqS b p.1 p.2 := by
  have h := hb.continuous.comp continuous_nVec
  exact h.dotProduct h

omit hu in
lemma continuous_kap_sky {s : ℝ} (hs : 0 ≤ s) :
    Continuous fun p : ℝ × ℝ => kap a (sqS b p.1 p.2) s :=
  continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp_of_eq (g := fun q : ℝ × ℝ => kap a q.1 q.2)
      (f := fun p : ℝ × ℝ => (sqS b p.1 p.2, s)) (continuousAt_kap ha (hsub p.1 p.2) hs)
      ((continuous_sqS1 hb).continuousAt.prodMk continuousAt_const) rfl

omit hu in
lemma continuous_kap'_sky {s : ℝ} (hs : 0 ≤ s) :
    Continuous fun p : ℝ × ℝ => kap' a (sqS b p.1 p.2) s :=
  continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp_of_eq (g := fun q : ℝ × ℝ => kap' a q.1 q.2)
      (f := fun p : ℝ × ℝ => (sqS b p.1 p.2, s)) (continuousAt_kap' ha (hsub p.1 p.2) hs)
      ((continuous_sqS1 hb).continuousAt.prodMk continuousAt_const) rfl

omit ha hb hsub in
lemma continuous_fderivU_frame {v : ℝ × ℝ → V3} (hv : Continuous v) :
    Continuous fun p : ℝ × ℝ => fderiv ℝ u (nVec p.1 p.2) (v p) :=
  ((hu.continuous_fderiv one_ne_zero).comp continuous_nVec).clm_apply hv

lemma continuous_fderivZs_frame {s : ℝ} (hs : 0 ≤ s) {v : ℝ × ℝ → V3} (hv : Continuous v) :
    Continuous fun p : ℝ × ℝ => fderiv ℝ (Zs a b u s) (nVec p.1 p.2) (v p) := by
  have e : (fun p : ℝ × ℝ => fderiv ℝ (Zs a b u s) (nVec p.1 p.2) (v p)) = fun p =>
      ((s + u (nVec p.1 p.2)) * kap a (sqS b p.1 p.2) s) • fderiv ℝ b (nVec p.1 p.2) (v p) +
        (fderiv ℝ u (nVec p.1 p.2) (v p) * kap a (sqS b p.1 p.2) s +
          (s + u (nVec p.1 p.2)) * (kap' a (sqS b p.1 p.2) s *
            (2 * (fderiv ℝ b (nVec p.1 p.2) (v p) ⬝ᵥ b (nVec p.1 p.2))))) •
          b (nVec p.1 p.2) :=
    funext fun p => fderiv_Zs_apply ha hb hu hs (hsub p.1 p.2) (v p)
  rw [e]
  have hun : Continuous fun p : ℝ × ℝ => u (nVec p.1 p.2) := hu.continuous.comp continuous_nVec
  have hbn : Continuous fun p : ℝ × ℝ => b (nVec p.1 p.2) := hb.continuous.comp continuous_nVec
  have hk := continuous_kap_sky ha hb hsub hs
  have hk' := continuous_kap'_sky ha hb hsub hs
  have hDb := continuous_fderiv_frame hb hv
  have hDu := continuous_fderivU_frame hu hv
  exact (((continuous_const.add hun).mul hk).smul hDb).add
    (((hDu.mul hk).add ((continuous_const.add hun).mul (hk'.mul
      (continuous_const.mul (hDb.dotProduct hbn))))).smul hbn)

/-- **Stokes for the pairing fields**: `⟨div_S Z_s⟩ = 0` for every `s ≥ 0`. -/
theorem integral_divZ_skyProb (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) {s : ℝ}
    (hs : 0 ≤ s) : ∫ p, divZ a b u s p.1 p.2 ∂skyProb = 0 := by
  have h := integral_divD_skyProb (Z := Zs a b u s)
    (Z' := fun θ φ => fderiv ℝ (Zs a b u s) (nVec θ φ))
    (fun θ φ => (differentiableAt_Zs ha hb hu hs (hsub θ φ)).hasFDerivAt)
    (continuous_fderivZs_frame ha hb hu hsub hs continuous_eθ)
    (continuous_fderivZs_frame ha hb hu hsub hs continuous_eφ)
    (fun θ φ => by
      simp only [Zs, smul_dotProduct, htan _ (nVec_dot_self θ φ), smul_eq_mul, mul_zero])
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun p =>
    (divD_Zs ha hb hu hs htan hsub p.1 p.2).symm)

end SkyStokes

/-! ## 5. Fubini on `(0, ∞) × S²` -/

lemma ae_skyDomain : ∀ᵐ ω ∂skyProb, ω ∈ skyDomain :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_skyDomain)

/-- A continuous integrand on `ℝ × S²` dominated on `(0, ∞) × skyDomain` by an integrable function
of `s` is integrable for the product of `ds|_{(0,∞)}` and the sky measure. -/
lemma integrable_prod_of_bound {F : ℝ → ℝ × ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ s, 0 < s → ∀ ω ∈ skyDomain, |F s ω| ≤ g s) :
    Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod skyProb) := by
  refine (hg.comp_fst skyProb).mono' hF.aestronglyMeasurable ?_
  have hS : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.1 ∈ Ioi 0 ∧ p.2 ∈ skyDomain} :=
    (measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_skyDomain.preimage measurable_snd)
  have hae : ∀ᵐ p ∂((volume.restrict (Ioi 0)).prod skyProb),
      p ∈ {p : ℝ × (ℝ × ℝ) | p.1 ∈ Ioi 0 ∧ p.2 ∈ skyDomain} := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hS]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    filter_upwards [ae_skyDomain] with ω hω
    exact ⟨hs, hω⟩
  filter_upwards [hae] with p hp
  rw [Real.norm_eq_abs]
  exact hb p.1 hp.1 p.2 hp.2

/-- **Fubini on `(0, ∞) × S²`**: the radial integral is sky-integrable and the two integrals
commute. -/
lemma sky_radial_swap {F : ℝ → ℝ × ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ s, 0 < s → ∀ ω ∈ skyDomain, |F s ω| ≤ g s) :
    Integrable (fun ω => ∫ s in Ioi (0:ℝ), F s ω) skyProb ∧
      ∫ ω, (∫ s in Ioi (0:ℝ), F s ω) ∂skyProb = ∫ s in Ioi (0:ℝ), ∫ ω, F s ω ∂skyProb := by
  have hint := integrable_prod_of_bound hF hg hb
  exact ⟨hint.integral_prod_right, (integral_integral_swap hint).symm⟩

/-- Bounds on the sky by compactness. -/
lemma exists_bound_sky {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ∃ M, 0 ≤ M ∧ ∀ ω ∈ skyDomain, |F ω| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_skyDomain.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun ω hω => le_trans (hC ω hω) (le_max_left _ _)⟩

lemma skyDomain_nonempty : skyDomain.Nonempty :=
  ⟨(0, 0), ⟨left_mem_Icc.2 pi_pos.le, left_mem_Icc.2 (by positivity)⟩⟩

lemma exists_lower_sky {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hpos : ∀ ω, 0 < F ω) :
    ∃ m, 0 < m ∧ ∀ ω ∈ skyDomain, m ≤ F ω := by
  obtain ⟨ω₀, _, hω₀⟩ := isCompact_skyDomain.exists_isMinOn skyDomain_nonempty hF.continuousOn
  exact ⟨F ω₀, hpos ω₀, fun ω hω => hω₀ hω⟩

lemma exists_upper_sky {F : ℝ × ℝ → ℝ} (hF : Continuous F) {c : ℝ} (hlt : ∀ ω, F ω < c) :
    ∃ M, M < c ∧ ∀ ω ∈ skyDomain, F ω ≤ M := by
  obtain ⟨ω₀, _, hω₀⟩ := isCompact_skyDomain.exists_isMaxOn skyDomain_nonempty hF.continuousOn
  exact ⟨F ω₀, hlt ω₀, fun ω hω => hω₀ hω⟩


/-! ## 6. The sky integrand of `eq:squares` is determined by the other fields -/

/-- **The integrand of `eq:squares` on a ray**, rearranged with the ray identities
(`first_ray`, `green_ray`, `cross_ray`, `picone_ray` and the capacity, expansion and matter
identities): `r²p₀ + 𝒞 + 𝒢 + |M⁻|²/L` is `r²p₀ + u - a/2 - r²/(2a) + (𝒞 - Ξ - lin)` minus the
divergence terms, twice the cross flux and the Picone far flux. -/
theorem integrand_ray_eq (N : NonzeroImpactRay) (p0 Cm : ℝ) :
    N.X.r 0 ^ 2 * p0 + Cm + (N.dir.QzMu + N.PicBulk + N.dir.MatSq) +
      Complex.normSq (minus N.M) / N.dir.Lc =
    N.X.r 0 ^ 2 * p0 + N.X.u - N.a / 2 - N.X.r 0 ^ 2 / (2 * N.a) + (Cm - N.Xi - N.lin) -
      (intercept N.a N.d - N.a - (N.H 0 0 + N.H 1 1) + N.L * N.H.det) -
      2 * (N.dir.ReQmuz - N.dir.jcross - N.dir.Qvhat N.ζr) -
      (intercept N.a N.d - N.X.u + N.a / 2) * Complex.normSq N.ζr := by
  have hc := N.dir.capacity N.ζr
  have he := N.dir.expand
  have hm := N.dir.matter
  have hp := N.picone_ray
  have hg := N.green_ray
  have hf := N.first_ray
  have hd := det_eq N.M
  have hr : N.X.ρ 0 = N.X.r 0 ^ 2 := (N.X.r_sq le_rfl).symm
  rw [hr] at hf
  have hmin : Complex.normSq (minus N.M) / N.dir.Lc =
      Complex.normSq N.ζr / N.dir.Lc - N.M.det / N.dir.Lc := by
    rw [← sub_div]
    congr 1
    have : N.ζr = plus N.M := rfl
    rw [this]
    linarith
  rw [hmin]
  linarith

/-- **`int_integrand` is redundant**: for solved rays fitted to `(a, b, ζ)`, the sky integrability
of the integrand of `eq:squares` follows from that of `r²p₀`, `r²` and `𝒞 - Ξ - lin`. -/
theorem int_integrand_of {a : ℝ} (ha : 0 < a) {b : V3 → V3} (hb : ContDiff ℝ 2 b)
    (hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2) {ζ : ℂ} {ray : ℝ × ℝ → NonzeroImpactRay}
    (hra : ∀ ω, (ray ω).a = a) (hrd : ∀ ω, (ray ω).d = Real.sqrt (sqS b ω.1 ω.2))
    (hplus : ∀ ω, plus (ray ω).H = plus (Hframe b ω.1 ω.2))
    (hdet : ∀ ω, (ray ω).H.det = detS b ω.1 ω.2) (fit_plus : ∀ ω, (ray ω).ζr = ζ)
    (hu : ContinuousOn (fun ω => (ray ω).X.u) skyDomain) {p0 Cm : ℝ × ℝ → ℝ}
    (int_p0 : Integrable (fun ω => (ray ω).X.r 0 ^ 2 * p0 ω) skyProb)
    (int_ri : Integrable (fun ω => (ray ω).X.r 0 ^ 2) skyProb)
    (int_Cmix : Integrable (fun ω => Cm ω - (ray ω).Xi - (ray ω).lin) skyProb) :
    Integrable (fun ω => (ray ω).X.r 0 ^ 2 * p0 ω + Cm ω +
      ((ray ω).dir.QzMu + (ray ω).PicBulk + (ray ω).dir.MatSq) +
      Complex.normSq (minus (ray ω).M) / (ray ω).dir.Lc) skyProb := by
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  set c : ℝ × ℝ → ℝ := fun ω => intercept a (Real.sqrt (sqS b ω.1 ω.2)) with hc
  have hcc : Continuous c := SkyDivergence.continuous_intercept_sky ha hb hsub
  have iu : Integrable (fun ω => (ray ω).X.u) skyProb := integrable_skyProb hu
  have ic : Integrable c skyProb := integrable_skyProb hcc.continuousOn
  have idiv : Integrable (fun ω : ℝ × ℝ => c ω - a - divS b ω.1 ω.2 +
      Lker a (Real.sqrt (sqS b ω.1 ω.2)) * detS b ω.1 ω.2) skyProb :=
    integrable_skyProb (SkyDivergence.continuous_div_sky ha hb hsub).continuousOn
  have icr : Integrable (fun ω => -(ζ.re * (divS b ω.1 ω.2 / 2 + ((ray ω).X.u - c ω)) +
      ζ.im * (curlS b ω.1 ω.2 / 2))) skyProb :=
    integrable_skyProb ((continuousOn_const.mul (((continuous_divS hb1).continuousOn.div_const
      2).add (hu.sub hcc.continuousOn))).add (continuousOn_const.mul
        ((continuous_curlS hb1).continuousOn.div_const 2))).neg
  have hsum := (((((int_p0.add iu).sub (integrable_const (a / 2))).sub
    (int_ri.div_const (2 * a))).add int_Cmix).sub idiv).sub (icr.const_mul 2) |>.sub
      (((ic.sub iu).add (integrable_const (a / 2))).mul_const (Complex.normSq ζ))
  refine hsum.congr (Eventually.of_forall fun ω => ?_)
  have htr : (ray ω).H 0 0 + (ray ω).H 1 1 = divS b ω.1 ω.2 := by
    have h := congrArg Complex.re (hplus ω)
    rw [plus_Hframe] at h
    simp [plus] at h
    linarith
  have hcr := (ray ω).cross_ray
  rw [fit_plus ω, hplus ω, plus_Hframe, hra ω, hrd ω] at hcr
  have hX : (ray ω).dir.ReQmuz - (ray ω).dir.jcross - (ray ω).dir.Qvhat ζ =
      -(ζ.re * (divS b ω.1 ω.2 / 2 + ((ray ω).X.u - c ω)) + ζ.im * (curlS b ω.1 ω.2 / 2)) := by
    rw [hcr]
    simp only [hc, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im]
    ring
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [integrand_ray_eq, fit_plus ω, hX, htr, hdet ω]
  simp only [NonzeroImpactRay.L]
  rw [hra ω, hrd ω]

/-! ## 7. The per-ray pairing for round rays at a sky point -/

/-- The tangential gradient `∇u = Du(eθ) eθ + Du(eφ) eφ` at a sky point. -/
def gradS (u : V3 → ℝ) (θ φ : ℝ) : V3 :=
  fderiv ℝ u (nVec θ φ) (eθ θ φ) • eθ θ φ + fderiv ℝ u (nVec θ φ) (eφ θ φ) • eφ θ φ

lemma gradS_dot {b : V3 → V3} (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) (u : V3 → ℝ)
    (θ φ : ℝ) : gradS u θ φ ⬝ᵥ b (nVec θ φ) = fderiv ℝ u (nVec θ φ) (b (nVec θ φ)) := by
  have hn := htan _ (nVec_dot_self θ φ)
  have hd := (frameS θ φ).decomp (b (nVec θ φ))
  rw [hn, zero_smul, add_zero] at hd
  have e : fderiv ℝ u (nVec θ φ) (b (nVec θ φ)) =
      (b (nVec θ φ) ⬝ᵥ eθ θ φ) * fderiv ℝ u (nVec θ φ) (eθ θ φ) +
        (b (nVec θ φ) ⬝ᵥ eφ θ φ) * fderiv ℝ u (nVec θ φ) (eφ θ φ) := by
    conv_lhs => rw [hd]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [e]
  simp only [gradS, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (eθ θ φ),
    dotProduct_comm (eφ θ φ)]
  ring

lemma continuous_gradS {u : V3 → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous fun p : ℝ × ℝ => gradS u p.1 p.2 :=
  ((continuous_fderivU_frame hu continuous_eθ).smul continuous_eθ).add
    ((continuous_fderivU_frame hu continuous_eφ).smul continuous_eφ)

/-- **The round ray at a sky point**: the round generator of terminal radius `u(n)` tested
against the canonical comparison ray of squared impact `|b(n)|²`, in the adapted frame. -/
def skyRay (a : ℝ) (ha : 0 < a) (b : V3 → V3) (hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2)
    (u : V3 → ℝ) (hu : ∀ θ φ, 0 < u (nVec θ φ)) (ω : ℝ × ℝ) : NonzeroImpactRay :=
  RoundRay.roundRay a (sqS b ω.1 ω.2) (u (nVec ω.1 ω.2)) ha (dot_self_nonneg' _)
    (hsub ω.1 ω.2) (hu ω.1 ω.2) (AdaptedFrame.Hadapt b ω.1 ω.2)

section Pairing

variable {a : ℝ} (ha : 0 < a) {b : V3 → V3} (hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2)
  {u : V3 → ℝ} (hupos : ∀ θ φ, 0 < u (nVec θ φ)) (ω : ℝ × ℝ)

lemma skyRay_isRound : RoundRay.IsRound (skyRay a ha b hsub u hupos ω) :=
  RoundRay.isRound_roundRay _ _ _ _ _

lemma skyRay_a : (skyRay a ha b hsub u hupos ω).a = a := rfl
lemma skyRay_d : (skyRay a ha b hsub u hupos ω).d = Real.sqrt (sqS b ω.1 ω.2) := rfl
lemma skyRay_R : (skyRay a ha b hsub u hupos ω).R = rayY a (sqS b ω.1 ω.2) := rfl
lemma skyRay_u : (skyRay a ha b hsub u hupos ω).X.u = u (nVec ω.1 ω.2) := rfl
lemma skyRay_H : (skyRay a ha b hsub u hupos ω).H = AdaptedFrame.Hadapt b ω.1 ω.2 := rfl

lemma skyRay_r0 : (skyRay a ha b hsub u hupos ω).X.r 0 = u (nVec ω.1 ω.2) := by
  have hN := skyRay_isRound ha hsub hupos ω
  simp only [GeneralCoframeReduction.ShearRay.r, GeneralCoframeReduction.ShearRay.ρ, hN.hα 0,
    hN.hβ 0, Complex.normSq_ofReal, map_zero, sub_zero, zero_add, skyRay_u]
  exact Real.sqrt_mul_self (hupos ω.1 ω.2).le

omit hsub hupos ω in
lemma trace_Hadapt (θ φ : ℝ) :
    AdaptedFrame.Hadapt b θ φ 0 0 + AdaptedFrame.Hadapt b θ φ 1 1 = divS b θ φ := by
  have h := congrArg Complex.re (AdaptedFrame.plus_Hadapt b θ φ)
  rw [plus_Hframe] at h
  simp [plus] at h
  linarith

variable (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
include htan

/-- The integrand of `lin_eq` at a sky point: `(s + u)(k tr H + (K - k) H₁₁) =
(s + u)(κ div b + 2 κ' ⟨∇_b b, b⟩)`, by `eq:impactder` and the adapted frame. -/
lemma lin_integrand_skyRay (s : ℝ) :
    (s + (skyRay a ha b hsub u hupos ω).X.u) *
      (k (skyRay a ha b hsub u hupos ω).a ((skyRay a ha b hsub u hupos ω).R s) *
        ((skyRay a ha b hsub u hupos ω).H 0 0 + (skyRay a ha b hsub u hupos ω).H 1 1) +
      (Green.Kray (skyRay a ha b hsub u hupos ω).a (skyRay a ha b hsub u hupos ω).d
          (skyRay a ha b hsub u hupos ω).R (lr (skyRay a ha b hsub u hupos ω).a
            (skyRay a ha b hsub u hupos ω).d (skyRay a ha b hsub u hupos ω).R) s -
        k (skyRay a ha b hsub u hupos ω).a ((skyRay a ha b hsub u hupos ω).R s)) *
        (skyRay a ha b hsub u hupos ω).H 0 0) =
    (s + u (nVec ω.1 ω.2)) * (kap a (sqS b ω.1 ω.2) s * divS b ω.1 ω.2 +
      2 * kap' a (sqS b ω.1 ω.2) s * βS b ω.1 ω.2) := by
  rw [RoundRay.Kray_sub_k, skyRay_a, skyRay_d, skyRay_R, skyRay_u, skyRay_H, D_eq, lker_eq,
    Real.sq_sqrt (show 0 ≤ sqS b ω.1 ω.2 from dot_self_nonneg' _), trace_Hadapt]
  have hβ : βS b ω.1 ω.2 = sqS b ω.1 ω.2 * AdaptedFrame.Hadapt b ω.1 ω.2 0 0 :=
    (AdaptedFrame.sqS_mul_Hadapt00 htan ω.1 ω.2).symm
  rw [hβ]
  simp only [kap, kap']
  ring

/-- **The linear part at a sky point**: `lin = ∫_0^∞ (s + u)(κ div b + 2 κ' ⟨∇_b b, b⟩)`. -/
theorem lin_skyRay : (skyRay a ha b hsub u hupos ω).lin = ∫ s in Ioi (0:ℝ),
    (s + u (nVec ω.1 ω.2)) * (kap a (sqS b ω.1 ω.2) s * divS b ω.1 ω.2 +
      2 * kap' a (sqS b ω.1 ω.2) s * βS b ω.1 ω.2) := by
  rw [(skyRay_isRound ha hsub hupos ω).lin_eq]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ =>
    lin_integrand_skyRay ha hsub hupos ω htan s

include ha hsub hupos in
lemma integrableOn_lin_skyRay : IntegrableOn (fun s => (s + u (nVec ω.1 ω.2)) *
    (kap a (sqS b ω.1 ω.2) s * divS b ω.1 ω.2 +
      2 * kap' a (sqS b ω.1 ω.2) s * βS b ω.1 ω.2)) (Ioi 0) := by
  have hN := skyRay_isRound ha hsub hupos ω
  have h := (hN.integrableOn_kσ.mul_const ((skyRay a ha b hsub u hupos ω).H 0 0 +
    (skyRay a ha b hsub u hupos ω).H 1 1)).add
      ((hN.integrableOn_Kσ.sub hN.integrableOn_kσ).mul_const
        ((skyRay a ha b hsub u hupos ω).H 0 0))
  refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
  rw [← lin_integrand_skyRay ha hsub hupos ω htan s]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- **The per-ray pairing of `eq:transport` with `X` at a sky point**:
`∫|w|² - ∫|w - 𝔴_*|² + Ξ + lin = ∫_0^∞ div_S Z_s ds`. -/
theorem pairing_skyRay (Cv : V3) :
    RoundRay.Cflat (skyRay a ha b hsub u hupos ω) Cv (gradS u ω.1 ω.2) -
      RoundRay.Cm (skyRay a ha b hsub u hupos ω) Cv (gradS u ω.1 ω.2) (b (nVec ω.1 ω.2)) +
      (skyRay a ha b hsub u hupos ω).Xi + (skyRay a ha b hsub u hupos ω).lin =
    ∫ s in Ioi (0:ℝ), divZ a b u s ω.1 ω.2 := by
  have hN := skyRay_isRound ha hsub hupos ω
  have hbb : b (nVec ω.1 ω.2) ⬝ᵥ b (nVec ω.1 ω.2) = (skyRay a ha b hsub u hupos ω).d ^ 2 := by
    rw [skyRay_d, Real.sq_sqrt (show 0 ≤ sqS b ω.1 ω.2 from dot_self_nonneg' _)]; rfl
  have h1 := hN.Cflat_sub_Cm Cv (gradS u ω.1 ω.2) (b (nVec ω.1 ω.2)) hbb
  rw [gradS_dot htan] at h1
  have ik := hN.integrableOn_k
  have il := integrableOn_lin_skyRay ha hsub hupos ω htan
  have e := integral_add (ik.mul_const (fderiv ℝ u (nVec ω.1 ω.2) (b (nVec ω.1 ω.2)))) il
  rw [MeasureTheory.integral_mul_const] at e
  have e2 : ∫ s in Ioi (0:ℝ), divZ a b u s ω.1 ω.2 = ∫ s in Ioi (0:ℝ),
      (k (skyRay a ha b hsub u hupos ω).a ((skyRay a ha b hsub u hupos ω).R s) *
        fderiv ℝ u (nVec ω.1 ω.2) (b (nVec ω.1 ω.2)) + (s + u (nVec ω.1 ω.2)) *
        (kap a (sqS b ω.1 ω.2) s * divS b ω.1 ω.2 +
          2 * kap' a (sqS b ω.1 ω.2) s * βS b ω.1 ω.2)) := rfl
  rw [e2, e, lin_skyRay ha hsub hupos ω htan]
  linarith

end Pairing


/-! ## 8. Domination of `div_S Z_s` on `(0, ∞) × S²` -/

lemma integrableOn_inv_sq {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) :
    IntegrableOn (fun s => C / (s + a) ^ 2) (Ioi 0) := by
  refine RoundRay.integrableOn_of_le_inv_sq (C := C) ha ?_ fun s hs => ?_
  · refine continuousOn_const.div (by fun_prop) fun s hs => ?_
    have : (0:ℝ) ≤ s := hs
    positivity
  · have : 0 < s + a := by linarith
    rw [abs_of_nonneg (by positivity)]

/-- The scalar decay estimate behind the domination of `div_S Z_s`. -/
lemma divZ_bound_aux {a c K t σ kp kq M₁ M₂ M₃ m : ℝ} (ha : 0 < a) (hc : 0 < c) (ht : a ≤ t)
    (hkp0 : 0 ≤ kp) (hkp : kp ≤ a / (c * t) ^ 3) (hkq0 : 0 ≤ kq) (hkq : kq ≤ K / (c * t) ^ 4)
    (hσ : σ ≤ m * t) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hK : 0 ≤ K)
    (hm : 0 ≤ m) :
    kp * M₁ + σ * (kp * M₂ + 2 * kq * M₃) ≤
      (a * M₁ / (c ^ 3 * a) + m * a * M₂ / c ^ 3 + 2 * m * K * M₃ / (c ^ 4 * a)) / t ^ 2 := by
  have ht0 : 0 < t := lt_of_lt_of_le ha ht
  have hX0 : 0 ≤ kp * M₂ + 2 * kq * M₃ :=
    add_nonneg (mul_nonneg hkp0 hM₂) (mul_nonneg (mul_nonneg zero_le_two hkq0) hM₃)
  have hXY : kp * M₂ + 2 * kq * M₃ ≤ a / (c * t) ^ 3 * M₂ + 2 * (K / (c * t) ^ 4) * M₃ :=
    add_le_add (mul_le_mul_of_nonneg_right hkp hM₂)
      (mul_le_mul_of_nonneg_right (by linarith) hM₃)
  calc kp * M₁ + σ * (kp * M₂ + 2 * kq * M₃)
      ≤ a / (c * t) ^ 3 * M₁ + (m * t) * (a / (c * t) ^ 3 * M₂ + 2 * (K / (c * t) ^ 4) * M₃) :=
        add_le_add (mul_le_mul_of_nonneg_right hkp hM₁)
          (mul_le_mul hσ hXY hX0 (mul_nonneg hm ht0.le))
    _ = (a * M₁ / (c ^ 3 * t) + m * a * M₂ / c ^ 3 + 2 * m * K * M₃ / (c ^ 4 * t)) / t ^ 2 := by
        field_simp
        ring
    _ ≤ _ := by
        have h1 : a * M₁ / (c ^ 3 * t) ≤ a * M₁ / (c ^ 3 * a) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left ht (by positivity))
        have h2 : 2 * m * K * M₃ / (c ^ 4 * t) ≤ 2 * m * K * M₃ / (c ^ 4 * a) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left ht (by positivity))
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

section Domination

variable {a : ℝ} (ha : 0 < a) {b : V3 → V3} (hb : ContDiff ℝ 1 b)
  (hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2) {u : V3 → ℝ} (hu : ContDiff ℝ 1 u)
include ha hb hsub hu

omit ha hsub hu in
lemma continuous_βS : Continuous fun p : ℝ × ℝ => βS b p.1 p.2 :=
  (continuous_fderiv_frame hb (hb.continuous.comp continuous_nVec)).dotProduct
    (hb.continuous.comp continuous_nVec)

/-- `(s, ω) ↦ div_S Z_{max(s,0)}(ω)` is continuous. -/
lemma continuous_divZc :
    Continuous (Function.uncurry fun s (ω : ℝ × ℝ) => divZ a b u (max s 0) ω.1 ω.2) := by
  have hY : ∀ θ φ, sqS b θ φ ∈ YD a := fun θ φ =>
    YD_of_sub ha (dot_self_nonneg' _) (hsub θ φ)
  have hsq : Continuous fun q : ℝ × (ℝ × ℝ) => (sqS b q.2.1 q.2.2, q.1) :=
    ((continuous_sqS1 hb).comp continuous_snd).prodMk continuous_fst
  have hk : Continuous fun q : ℝ × (ℝ × ℝ) => kapC a (sqS b q.2.1 q.2.2) q.1 := by
    have hm : ∀ q : ℝ × (ℝ × ℝ), (sqS b q.2.1 q.2.2, q.1) ∈ YD a ×ˢ (univ : Set ℝ) :=
      fun q => Set.mk_mem_prod (hY _ _) (mem_univ _)
    simpa only [Function.comp_def] using (continuousOn_kapC ha).comp_continuous hsq hm
  have hk' : Continuous fun q : ℝ × (ℝ × ℝ) => kap'C a (sqS b q.2.1 q.2.2) q.1 := by
    have hm : ∀ q : ℝ × (ℝ × ℝ), (sqS b q.2.1 q.2.2, q.1) ∈ YD a ×ˢ (univ : Set ℝ) :=
      fun q => Set.mk_mem_prod (hY _ _) (mem_univ _)
    simpa only [Function.comp_def] using (continuousOn_kap'C ha).comp_continuous hsq hm
  have hDu : Continuous fun q : ℝ × (ℝ × ℝ) =>
      fderiv ℝ u (nVec q.2.1 q.2.2) (b (nVec q.2.1 q.2.2)) :=
    (continuous_fderivU_frame hu (hb.continuous.comp continuous_nVec)).comp continuous_snd
  have hdiv : Continuous fun q : ℝ × (ℝ × ℝ) => divS b q.2.1 q.2.2 :=
    (continuous_divS hb).comp continuous_snd
  have hβ : Continuous fun q : ℝ × (ℝ × ℝ) => βS b q.2.1 q.2.2 :=
    (continuous_βS hb).comp continuous_snd
  have hun : Continuous fun q : ℝ × (ℝ × ℝ) => u (nVec q.2.1 q.2.2) :=
    (hu.continuous.comp continuous_nVec).comp continuous_snd
  have e : (Function.uncurry fun s (ω : ℝ × ℝ) => divZ a b u (max s 0) ω.1 ω.2) =
      fun q : ℝ × (ℝ × ℝ) => kapC a (sqS b q.2.1 q.2.2) q.1 *
        fderiv ℝ u (nVec q.2.1 q.2.2) (b (nVec q.2.1 q.2.2)) +
        (max q.1 0 + u (nVec q.2.1 q.2.2)) * (kapC a (sqS b q.2.1 q.2.2) q.1 *
          divS b q.2.1 q.2.2 + 2 * kap'C a (sqS b q.2.1 q.2.2) q.1 * βS b q.2.1 q.2.2) := by
    funext ⟨s, ω⟩
    simp only [Function.uncurry_apply_pair, divZ, kapC, kap'C]
  rw [e]
  exact (hk.mul hDu).add (((continuous_fst.max continuous_const).add hun).mul
    ((hk.mul hdiv).add ((continuous_const.mul hk').mul hβ)))

/-- **Domination**: `|div_S Z_s| ≤ C/(s + a)²` on `[0, ∞) × skyDomain`. -/
lemma exists_divZ_bound (hupos : ∀ θ φ, 0 < u (nVec θ φ)) :
    ∃ C, 0 ≤ C ∧ ∀ s, 0 ≤ s → ∀ ω ∈ skyDomain, |divZ a b u s ω.1 ω.2| ≤ C / (s + a) ^ 2 := by
  obtain ⟨Y, hYlt, hYle⟩ := exists_upper_sky (continuous_sqS1 hb) (fun ω => hsub ω.1 ω.2)
  obtain ⟨U, hU0, hU⟩ := exists_bound_sky (hu.continuous.comp continuous_nVec)
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_sky (continuous_fderivU_frame hu (hb.continuous.comp continuous_nVec))
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_bound_sky (continuous_divS hb)
  obtain ⟨M₃, hM₃0, hM₃⟩ := exists_bound_sky (continuous_βS hb)
  have hΔ := ΔY_pos ha hYlt
  have hc : 0 < Real.sqrt (Δc a (Real.sqrt Y)) / 2 := by positivity
  have hm : 0 ≤ 1 + U / a := by have := div_nonneg hU0 ha.le; linarith
  have hK : 0 ≤ 3 * a / (2 * (Real.sqrt (Δc a (Real.sqrt Y)) ^ 3 * a)) := by positivity
  refine ⟨a * M₁ / ((Real.sqrt (Δc a (Real.sqrt Y)) / 2) ^ 3 * a) +
    (1 + U / a) * a * M₂ / (Real.sqrt (Δc a (Real.sqrt Y)) / 2) ^ 3 +
    2 * (1 + U / a) * (3 * a / (2 * (Real.sqrt (Δc a (Real.sqrt Y)) ^ 3 * a))) * M₃ /
      ((Real.sqrt (Δc a (Real.sqrt Y)) / 2) ^ 4 * a), by positivity, fun s hs ω hω => ?_⟩
  have hy0 : 0 ≤ sqS b ω.1 ω.2 := dot_self_nonneg' _
  have hyY : sqS b ω.1 ω.2 ≤ Y := hYle ω hω
  have hkp := kap_le ha hy0 hyY hYlt hs
  have hkp0 := kap_nonneg ha hy0 (lt_of_le_of_lt hyY hYlt) hs
  obtain ⟨hkq0, hkq⟩ := kap'_bounds ha hy0 hyY hYlt hs
  have hup := hupos ω.1 ω.2
  have hσ0 : 0 ≤ s + u (nVec ω.1 ω.2) := by linarith
  have hσ : s + u (nVec ω.1 ω.2) ≤ (1 + U / a) * (s + a) := by
    have hu' : u (nVec ω.1 ω.2) ≤ U := le_trans (le_abs_self _) (hU ω hω)
    have h1 : U ≤ U / a * (s + a) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith
    have e : (1 + U / a) * (s + a) = (s + a) + U / a * (s + a) := by ring
    linarith
  have h1 : |kap a (sqS b ω.1 ω.2) s * fderiv ℝ u (nVec ω.1 ω.2) (b (nVec ω.1 ω.2))| ≤
      kap a (sqS b ω.1 ω.2) s * M₁ := by
    rw [abs_mul, abs_of_nonneg hkp0]
    exact mul_le_mul_of_nonneg_left (hM₁ ω hω) hkp0
  have h2 : |kap a (sqS b ω.1 ω.2) s * divS b ω.1 ω.2 +
      2 * kap' a (sqS b ω.1 ω.2) s * βS b ω.1 ω.2| ≤
      kap a (sqS b ω.1 ω.2) s * M₂ + 2 * kap' a (sqS b ω.1 ω.2) s * M₃ := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hkp0, abs_of_nonneg hkq0, abs_two]
    exact add_le_add (mul_le_mul_of_nonneg_left (hM₂ ω hω) hkp0)
      (mul_le_mul_of_nonneg_left (hM₃ ω hω) (mul_nonneg zero_le_two hkq0))
  have h3 : |(s + u (nVec ω.1 ω.2)) * (kap a (sqS b ω.1 ω.2) s * divS b ω.1 ω.2 +
      2 * kap' a (sqS b ω.1 ω.2) s * βS b ω.1 ω.2)| ≤ (s + u (nVec ω.1 ω.2)) *
      (kap a (sqS b ω.1 ω.2) s * M₂ + 2 * kap' a (sqS b ω.1 ω.2) s * M₃) := by
    rw [abs_mul, abs_of_nonneg hσ0]
    exact mul_le_mul_of_nonneg_left h2 hσ0
  calc |divZ a b u s ω.1 ω.2| ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h3
    _ ≤ _ := divZ_bound_aux ha hc (by linarith) hkp0 hkp hkq0 hkq hσ hM₁0 hM₂0 hM₃0 hK hm

/-- **The sky half of `eq:transport`**: `ω ↦ ∫_0^∞ div_S Z_s(ω) ds` is sky-integrable with sky
mean zero (Fubini on `(0, ∞) × S²` and Stokes for every `Z_s`). -/
theorem sky_pairing_zero (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
    (hupos : ∀ θ φ, 0 < u (nVec θ φ)) :
    Integrable (fun ω : ℝ × ℝ => ∫ s in Ioi (0:ℝ), divZ a b u s ω.1 ω.2) skyProb ∧
      ∫ ω, (∫ s in Ioi (0:ℝ), divZ a b u s ω.1 ω.2) ∂skyProb = 0 := by
  have hY : ∀ θ φ, sqS b θ φ ∈ YD a := fun θ φ =>
    YD_of_sub ha (dot_self_nonneg' _) (hsub θ φ)
  obtain ⟨C, hC0, hC⟩ := exists_divZ_bound ha hb hsub hu hupos
  have hsw := sky_radial_swap (F := fun s (ω : ℝ × ℝ) => divZ a b u (max s 0) ω.1 ω.2)
    (continuous_divZc ha hb hsub hu) (integrableOn_inv_sq ha hC0) fun s hs ω hω => by
      simp only [max_eq_left (le_of_lt hs)]
      exact hC s hs.le ω hω
  have he : ∀ ω : ℝ × ℝ, ∫ s in Ioi (0:ℝ), divZ a b u (max s 0) ω.1 ω.2 =
      ∫ s in Ioi (0:ℝ), divZ a b u s ω.1 ω.2 := fun ω =>
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by
      simp only [max_eq_left (le_of_lt hs)]
  refine ⟨hsw.1.congr (Eventually.of_forall he), ?_⟩
  have h2 := hsw.2
  simp only [he] at h2
  rw [h2, setIntegral_congr_fun measurableSet_Ioi fun s _ =>
    integral_divZ_skyProb ha hb hu hY htan (le_max_right s 0)]
  simp

end Domination


/-! ## 9. Solved cones of round generators -/

/-- **A cone of round generators fitted to `(a, b, ζ)`**: a `C²` subcritical tangent comparison
field `b`, terminal radii given by a `C¹` ambient function `u` positive on the sphere, continuous
currents `C(ω)` and transverse expansions `p₀ ≥ 0`, the solved round ray `skyRay` at every sky
point (comparison ray of squared impact `|b|²`, adapted frame), and the two fitting equations
`eq:fit`. -/
structure RoundSkyCone where
  a : ℝ
  ha : 0 < a
  b : V3 → V3
  hb : ContDiff ℝ 2 b
  htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0
  hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2
  u : V3 → ℝ
  hu : ContDiff ℝ 1 u
  hupos : ∀ θ φ, 0 < u (nVec θ φ)
  Cv : ℝ × ℝ → V3
  hCv : Continuous Cv
  p0 : ℝ × ℝ → ℝ
  hp0 : ∀ ω, 0 ≤ p0 ω
  hp0c : ContinuousOn p0 skyDomain
  ζ : ℂ
  /-- `eq:fit`, first equation -/
  fit_mean : ∫ ω, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb =
    ∫ ω, u (nVec ω.1 ω.2) ∂skyProb
  /-- `eq:fit`, second equation `M⁺ = ζ` -/
  fit_plus : ∀ ω, (skyRay a ha b hsub u hupos ω).ζr = ζ

namespace RoundSkyCone

variable (C : RoundSkyCone)

/-- The solved rays of the cone. -/
abbrev ray : ℝ × ℝ → NonzeroImpactRay := skyRay C.a C.ha C.b C.hsub C.u C.hupos

/-- The flat current energy `∫|w|²`, `w = (C + (u - s)∇u)/(s + u)²`. -/
def Cflat (ω : ℝ × ℝ) : ℝ := RoundRay.Cflat (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2)

/-- The current square `𝒞 = ∫|w - 𝔴_*|²`. -/
def Cm (ω : ℝ × ℝ) : ℝ :=
  RoundRay.Cm (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) (C.b (nVec ω.1 ω.2))

/-- `|w|²` at the clamped radial parameter `max(s, 0)`. -/
def wv2c (s : ℝ) (ω : ℝ × ℝ) : ℝ :=
  RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) (max s 0) ⬝ᵥ
    RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) (max s 0)

lemma hb1 : ContDiff ℝ 1 C.b := C.hb.of_le (by norm_num)

lemma cont_un : Continuous fun ω : ℝ × ℝ => C.u (nVec ω.1 ω.2) :=
  C.hu.continuous.comp continuous_nVec

lemma cont_u : ContinuousOn (fun ω => (C.ray ω).X.u) skyDomain :=
  C.cont_un.continuousOn

lemma continuous_wv2c : Continuous (Function.uncurry C.wv2c) := by
  have hun := C.cont_un
  have hg := continuous_gradS C.hu
  have hσ : Continuous fun q : ℝ × (ℝ × ℝ) => max q.1 0 + C.u (nVec q.2.1 q.2.2) :=
    (continuous_fst.max continuous_const).add (hun.comp continuous_snd)
  have hσ0 : ∀ q : ℝ × (ℝ × ℝ), (max q.1 0 + C.u (nVec q.2.1 q.2.2)) ^ 2 ≠ 0 := fun q => by
    have := C.hupos q.2.1 q.2.2
    have := le_max_right q.1 0
    exact pow_ne_zero 2 (by linarith)
  have hw : Continuous fun q : ℝ × (ℝ × ℝ) =>
      ((max q.1 0 + C.u (nVec q.2.1 q.2.2)) ^ 2)⁻¹ • (C.Cv q.2 +
        (C.u (nVec q.2.1 q.2.2) - max q.1 0) • gradS C.u q.2.1 q.2.2) :=
    ((hσ.pow 2).inv₀ hσ0).smul ((C.hCv.comp continuous_snd).add
      (((hun.comp continuous_snd).sub (continuous_fst.max continuous_const)).smul
        (hg.comp continuous_snd)))
  have e : Function.uncurry C.wv2c = fun q : ℝ × (ℝ × ℝ) =>
      (((max q.1 0 + C.u (nVec q.2.1 q.2.2)) ^ 2)⁻¹ • (C.Cv q.2 +
        (C.u (nVec q.2.1 q.2.2) - max q.1 0) • gradS C.u q.2.1 q.2.2)) ⬝ᵥ
      (((max q.1 0 + C.u (nVec q.2.1 q.2.2)) ^ 2)⁻¹ • (C.Cv q.2 +
        (C.u (nVec q.2.1 q.2.2) - max q.1 0) • gradS C.u q.2.1 q.2.2)) := by
    funext ⟨s, ω⟩
    simp only [Function.uncurry_apply_pair, wv2c, RoundRay.wv, skyRay_u]
  rw [e]
  exact hw.dotProduct hw

/-- The flat current energy is sky-integrable. -/
lemma int_Cflat : Integrable C.Cflat skyProb := by
  have hun := C.cont_un
  have hg := continuous_gradS C.hu
  obtain ⟨m, hm, hmle⟩ := exists_lower_sky hun fun ω => C.hupos ω.1 ω.2
  have hune : ∀ ω : ℝ × ℝ, C.u (nVec ω.1 ω.2) ≠ 0 := fun ω => (C.hupos ω.1 ω.2).ne'
  have hNf : Continuous fun ω : ℝ × ℝ => |C.Cv ω ⬝ᵥ C.Cv ω| / C.u (nVec ω.1 ω.2) ^ 2 +
      2 * |C.Cv ω ⬝ᵥ gradS C.u ω.1 ω.2| / C.u (nVec ω.1 ω.2) +
      |gradS C.u ω.1 ω.2 ⬝ᵥ gradS C.u ω.1 ω.2| :=
    ((((C.hCv.dotProduct C.hCv).abs.div (hun.pow 2) fun ω => pow_ne_zero 2 (hune ω))).add
      ((continuous_const.mul (C.hCv.dotProduct hg).abs).div hun hune)).add
        (hg.dotProduct hg).abs
  obtain ⟨B, hB0, hB⟩ := exists_bound_sky hNf
  have hbd : ∀ s, 0 < s → ∀ ω ∈ skyDomain, |C.wv2c s ω| ≤ B / (s + m) ^ 2 := by
    intro s hs ω hω
    have hN := skyRay_isRound C.ha C.hsub C.hupos ω
    have h1 := hN.wv2_le (C.Cv ω) (gradS C.u ω.1 ω.2) hs.le
    rw [skyRay_u] at h1
    have hum : m ≤ C.u (nVec ω.1 ω.2) := hmle ω hω
    have hup := C.hupos ω.1 ω.2
    simp only [wv2c, max_eq_left hs.le]
    calc _ ≤ _ := h1
      _ ≤ B / (s + C.u (nVec ω.1 ω.2)) ^ 2 :=
        div_le_div_of_nonneg_right (le_trans (le_abs_self _) (hB ω hω)) (sq_nonneg _)
      _ ≤ B / (s + m) ^ 2 :=
        div_le_div_of_nonneg_left hB0 (by positivity)
          (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have hsw := sky_radial_swap C.continuous_wv2c (integrableOn_inv_sq hm hB0) hbd
  refine hsw.1.congr (Eventually.of_forall fun ω => ?_)
  show ∫ s in Ioi (0:ℝ), C.wv2c s ω = ∫ s in Ioi (0:ℝ),
    RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s ⬝ᵥ
      RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by
    simp only [wv2c, max_eq_left (le_of_lt hs)]

/-- The per-ray pairing at every sky point. -/
lemma pairing (ω : ℝ × ℝ) : C.Cflat ω - C.Cm ω + (C.ray ω).Xi + (C.ray ω).lin =
    ∫ s in Ioi (0:ℝ), divZ C.a C.b C.u s ω.1 ω.2 :=
  pairing_skyRay C.ha C.hsub C.hupos ω C.htan (C.Cv ω)

lemma sky : Integrable (fun ω : ℝ × ℝ => ∫ s in Ioi (0:ℝ), divZ C.a C.b C.u s ω.1 ω.2)
      skyProb ∧ ∫ ω, (∫ s in Ioi (0:ℝ), divZ C.a C.b C.u s ω.1 ω.2) ∂skyProb = 0 :=
  sky_pairing_zero C.ha C.hb1 C.hsub C.hu C.htan C.hupos

lemma int_Cmix : Integrable (fun ω => C.Cm ω - (C.ray ω).Xi - (C.ray ω).lin) skyProb :=
  (C.int_Cflat.sub C.sky.1).congr (Eventually.of_forall fun ω => by
    have := C.pairing ω
    simp only [Pi.sub_apply]
    linarith)

/-- **`eq:transport` paired with `X`, derived** for round generators: the angular pairing
`⟨∫|w|²⟩ = ⟨𝒞 - Ξ - lin⟩`. -/
theorem transport : ∫ ω, C.Cflat ω ∂skyProb =
    ∫ ω, (C.Cm ω - (C.ray ω).Xi - (C.ray ω).lin) ∂skyProb := by
  have e : ∫ ω, (C.Cm ω - (C.ray ω).Xi - (C.ray ω).lin) ∂skyProb =
      ∫ ω, (C.Cflat ω - ∫ s in Ioi (0:ℝ), divZ C.a C.b C.u s ω.1 ω.2) ∂skyProb :=
    integral_congr_ae (Eventually.of_forall fun ω => by
      have := C.pairing ω
      simp only
      linarith)
  rw [e, integral_sub C.int_Cflat C.sky.1, C.sky.2, sub_zero]

lemma int_ri : Integrable (fun ω => (C.ray ω).X.r 0 ^ 2) skyProb :=
  (integrable_skyProb (C.cont_un.pow 2).continuousOn).congr
    (Eventually.of_forall fun ω => by simp only [skyRay_r0, Pi.pow_apply])

lemma int_p0 : Integrable (fun ω => (C.ray ω).X.r 0 ^ 2 * C.p0 ω) skyProb :=
  (integrable_skyProb (((C.cont_un.pow 2).continuousOn).mul C.hp0c)).congr
    (Eventually.of_forall fun ω => by simp only [skyRay_r0, Pi.pow_apply, Pi.mul_apply])

/-- **A solved nonzero-impact cone of round generators**, with `hplus`, `hdet` (the adapted frame),
`transport` (sky Stokes and Fubini), the sky integrability fields and `int_integrand` derived;
the fitting equations `eq:fit` are the only remaining hypotheses. -/
def toSolved : NonzeroImpactFull.SolvedNonzeroImpactCone where
  a := C.a
  ha := C.ha
  b := C.b
  hb := C.hb
  htan := C.htan
  hsub := C.hsub
  ζ := C.ζ
  ray := C.ray
  hra := fun _ => rfl
  hrd := fun _ => rfl
  hplus := fun ω => AdaptedFrame.plus_Hadapt C.b ω.1 ω.2
  hdet := fun ω => AdaptedFrame.det_Hadapt C.b ω.1 ω.2
  fit_mean := C.fit_mean
  fit_plus := C.fit_plus
  hu := C.cont_u
  p0 := C.p0
  hp0 := C.hp0
  Cm := C.Cm
  hCm := fun _ => RoundRay.Cm_nonneg _ _ _ _
  Cflat := C.Cflat
  transport := C.transport
  int_p0 := C.int_p0
  int_ri := C.int_ri
  int_Cflat := C.int_Cflat
  int_Cmix := C.int_Cmix
  int_integrand := int_integrand_of C.ha C.hb C.hsub (fun _ => rfl) (fun _ => rfl)
    (fun ω => AdaptedFrame.plus_Hadapt C.b ω.1 ω.2)
    (fun ω => AdaptedFrame.det_Hadapt C.b ω.1 ω.2) C.fit_plus C.cont_u C.int_p0 C.int_ri
    C.int_Cmix

/-- **`2𝓔_* ≥ a∘` for a fitted cone of round generators.** -/
theorem energy_ge : C.toSolved.toFitted.aC ≤ C.toSolved.toFitted.Estar2 :=
  C.toSolved.energy_ge

/-- **Rigidity for a fitted cone of round generators.** -/
theorem rigidity (heq : C.toSolved.toFitted.Estar2 = C.toSolved.toFitted.aC) :
    C.a = C.toSolved.toFitted.aC ∧ C.ζ = 0 :=
  C.toSolved.rigidity heq

end RoundSkyCone

end

end NullPenrose.SkyTransport
