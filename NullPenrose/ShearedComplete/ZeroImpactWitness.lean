module

public import NullPenrose.GeneralCoframeReduction
public import NullPenrose.ChargedPenrose

/-!
# A sheared zero-impact witness with non-constant delay

`GeneralCoframeReduction.exists_shearCone_strict` is vacuum with constant `u` and `𝔴 = 0`. Here
every sky direction `ω = (θ, φ)` carries its own sheared and focusing coframe, the delay
`u = 1 + cos θ / 8` is genuinely non-constant on `𝕊²`, the connection `𝔴` does not vanish, and
both fitting equations of `eq:fit` hold with `a = 1`.

With `t = cos θ`, `m = (1 - s)₊`, `c = 3(1 + t)/8` the coframe is
`E = diag(α - m/4, α + m/4)` (so `β = -m/4`) with

`α = s + u - c (m² - m³/6)`, `α' = 1 + c(2m - m²/2)`, `α'' = -c(1 + s)` on `(0, 1)`,

`C¹` across the break `T = 1`, where the shear `β' = 1/4` jumps to `0`. The focusing density is
`j = c(1 + s) α/(α² - β²) ≥ 0` (`eq:twist`). The moment identity `moment_alpha` gives
`∫_0^1 H₀ α'' = -c/3`, hence `𝒯⁺ = 1 + (u - 1 - c/3)/2 = 15/16` in every direction, so
`M⁺ = ζ = -1/16` is constant although `u` is not. The first equation `⟨c(1, 0)⟩ = ⟨u⟩` is
`⟨cos θ⟩ = 0`. The connection is `𝔴 = sin θ/(8(s + 1)²) e₁` (the size of the sky gradient of `u`
along the comparison), and `r_i² = ((11 - 3t)/16)² - 1/16 ≤ 45/64`, so
`a∘ < 1 = ⟨u⟩ ≤ 2𝓔_*`.
-/

@[expose] public section

namespace NullPenrose.ShearedComplete

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.GeneralCoframeReduction NullPenrose.SphereCalculus NullPenrose.Schwarzschild
open NullPenrose.CoframeTransport (Sky)
open NullPenrose.GeneralCoframeReduction.ShearRay (H0 continuousOn_H0)
open NullPenrose.ChargedPenrose (hasDerivAt_hinge_pow)
open NullPenrose.FiniteInequality (integral_Ioi_shift_inv_pow)

namespace ZeroImpact

/-- The hinge `m = (1 - s)₊`. -/
def hm (s : ℝ) : ℝ := max (1 - s) 0

/-- The delay `u = 1 + t/8` (with `t = cos θ`). -/
def zu (t : ℝ) : ℝ := 1 + t / 8

/-- The focusing amplitude `c = 3(1 + t)/8 = 3(u - 7/8)`. -/
def zc (t : ℝ) : ℝ := 3 * (1 + t) / 8

/-- The conformal part `α = s + u - c(m² - m³/6)`. -/
def zα (t s : ℝ) : ℝ := s + zu t - zc t * (hm s ^ 2 - hm s ^ 3 / 6)

/-- `α' = 1 + c(2m - m²/2)`. -/
def zα₁ (t s : ℝ) : ℝ := 1 + zc t * (2 * hm s - hm s ^ 2 / 2)

/-- `α'' = -c(1 + s)` on `(0, 1)`. -/
def zα₂ (t s : ℝ) : ℝ := -(zc t * (1 + s))

/-- The shear `β = -m/4`. -/
def zβ (s : ℝ) : ℝ := -(hm s / 4)

/-- `det E = α² - β²`. -/
def zρ (t s : ℝ) : ℝ := zα t s ^ 2 - zβ s ^ 2

/-- The focusing density `j = c(1 + s)α/(α² - β²)` on `[0, 1]`, zero elsewhere. -/
def zj (t s : ℝ) : ℝ := if s ∈ Icc (0:ℝ) 1 then zc t * (1 + s) * zα t s / zρ t s else 0

lemma hm_nonneg (s : ℝ) : 0 ≤ hm s := le_max_right _ _

lemma hm_le_one {s : ℝ} (hs : 0 ≤ s) : hm s ≤ 1 := max_le (by linarith) zero_le_one

lemma one_sub_hm_le (s : ℝ) : 1 - hm s ≤ s := by
  have := le_max_left (1 - s) 0
  unfold hm; linarith

lemma hm_of_ge {s : ℝ} (hs : 1 ≤ s) : hm s = 0 := max_eq_right (by linarith)

lemma hm_of_le {s : ℝ} (hs : s ≤ 1) : hm s = 1 - s := max_eq_left (by linarith)

lemma continuous_hm : Continuous hm := (continuous_const.sub continuous_id).max continuous_const

lemma continuous_zα (t : ℝ) : Continuous (zα t) := by
  unfold zα; have := continuous_hm; fun_prop

lemma continuous_zα₁ (t : ℝ) : Continuous (zα₁ t) := by
  unfold zα₁; have := continuous_hm; fun_prop

lemma continuous_zβ : Continuous zβ := by
  unfold zβ; have := continuous_hm; fun_prop

lemma continuous_zρ (t : ℝ) : Continuous (zρ t) := by
  unfold zρ; have := continuous_zα t; have := continuous_zβ; fun_prop

lemma zα_tail (t : ℝ) {s : ℝ} (hs : 1 ≤ s) : zα t s = s + zu t := by
  simp [zα, hm_of_ge hs]

lemma zβ_tail {s : ℝ} (hs : 1 ≤ s) : zβ s = 0 := by simp [zβ, hm_of_ge hs]

lemma hasDerivAt_hm_sq (s : ℝ) : HasDerivAt (fun y => hm y ^ 2) (-2 * hm s) s := by
  convert hasDerivAt_hinge_pow 0 s using 1
  · simp [hm]
  · simp [hm]

lemma hasDerivAt_hm_cube (s : ℝ) : HasDerivAt (fun y => hm y ^ 3) (-3 * hm s ^ 2) s := by
  convert hasDerivAt_hinge_pow 1 s using 1
  · norm_num [hm]
  · norm_num [hm]

lemma hasDerivAt_zα (t s : ℝ) : HasDerivAt (zα t) (zα₁ t s) s := by
  have h := ((hasDerivAt_id s).add_const (zu t)).sub
    (((hasDerivAt_hm_sq s).sub ((hasDerivAt_hm_cube s).div_const 6)).const_mul (zc t))
  refine (h.congr_deriv ?_ : HasDerivAt (zα t) _ s)
  simp only [zα₁]; ring

lemma hasDerivAt_zα₁ (t : ℝ) {s : ℝ} (hs : s < 1) : HasDerivAt (zα₁ t) (zα₂ t s) s := by
  have hev : zα₁ t =ᶠ[𝓝 s] fun y => 1 + zc t * (2 * (1 - y) - (1 - y) * (1 - y) / 2) := by
    filter_upwards [Iio_mem_nhds hs] with y (hy : y < 1)
    simp only [zα₁, hm_of_le hy.le]; ring
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have h := (((h1.const_mul 2).sub ((h1.mul h1).div_const 2)).const_mul (zc t)).const_add 1
  refine (h.congr_deriv ?_).congr_of_eventuallyEq hev
  simp only [zα₂]; ring

lemma hasDerivAt_zβ {s : ℝ} (hs : s < 1) : HasDerivAt zβ (1 / 4) s := by
  have hev : zβ =ᶠ[𝓝 s] fun y => -((1 - y) / 4) := by
    filter_upwards [Iio_mem_nhds hs] with y (hy : y < 1)
    simp only [zβ, hm_of_le hy.le]
  have h := (((hasDerivAt_id s).const_sub 1).div_const 4).neg
  refine (h.congr_deriv ?_).congr_of_eventuallyEq hev
  ring

lemma zc_nonneg {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) : 0 ≤ zc t := by unfold zc; linarith [ht.1]

lemma zc_le {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) : zc t ≤ 3 / 4 := by unfold zc; linarith [ht.2]

/-- `α ≥ m/4 + 1/4`, so `E = diag(α - m/4, α + m/4)` is non-degenerate. -/
lemma zα_ge {t s : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) (hs : 0 ≤ s) : hm s / 4 + 1 / 4 ≤ zα t s := by
  have h0 := hm_nonneg s
  have h1 := hm_le_one hs
  have h2 := one_sub_hm_le s
  have hc0 := zc_nonneg ht
  have hc1 := zc_le ht
  have hq : 0 ≤ 5 + 5 * hm s - hm s ^ 2 := by nlinarith
  have key : 0 ≤ zc t * ((1 - hm s) * (5 + 5 * hm s - hm s ^ 2)) :=
    mul_nonneg hc0 (mul_nonneg (by linarith) hq)
  have hu : zu t = 7 / 8 + zc t / 3 := by unfold zu zc; ring
  unfold zα; rw [hu]; nlinarith

lemma zα_pos {t s : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) (hs : 0 ≤ s) : 0 < zα t s := by
  linarith [zα_ge ht hs, hm_nonneg s]

lemma zρ_pos {t s : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) (hs : 0 ≤ s) : 0 < zρ t s := by
  have h := zα_ge ht hs
  have h0 := hm_nonneg s
  unfold zρ zβ; nlinarith

lemma zα₁_ge {t s : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) (hs : 0 ≤ s) : 1 ≤ zα₁ t s := by
  have h0 := hm_nonneg s
  have h1 := hm_le_one hs
  have : 0 ≤ zc t * (2 * hm s - hm s ^ 2 / 2) := mul_nonneg (zc_nonneg ht) (by nlinarith)
  unfold zα₁; linarith

lemma zj_eq {t s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    zj t s = zc t * (1 + s) * zα t s / zρ t s := ite_eq_left hs

lemma zj_nonneg {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) (s : ℝ) : 0 ≤ zj t s := by
  unfold zj
  split_ifs with hs
  · have := zc_nonneg ht
    have := zα_pos ht hs.1
    have := zρ_pos ht hs.1
    have : 0 < 1 + s := by linarith [hs.1]
    positivity
  · exact le_rfl

/-- The witness ray in the direction with `cos θ = t`. -/
def zRay (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) : ShearRay where
  T := 1
  hT := one_pos
  u := zu t
  hTu := by unfold zu; linarith [ht.1]
  α := fun s => (zα t s : ℂ)
  α₁ := fun s => (zα₁ t s : ℂ)
  α₂ := fun s => (zα₂ t s : ℂ)
  β := fun s => (zβ s : ℂ)
  β₁ := fun s => if s ≤ 1 then ((1 / 4 : ℝ) : ℂ) else 0
  β₂ := fun _ => 0
  j := zj t
  hα := fun s _ => (hasDerivAt_zα t s).ofReal_comp
  hα₁c := (Complex.continuous_ofReal.comp (continuous_zα₁ t)).continuousOn
  hα₂ := fun s hs => (hasDerivAt_zα₁ t hs.2).ofReal_comp
  hβ := fun s hs => by
    simp only [ite_eq_left hs.2.le]
    exact (hasDerivAt_zβ hs.2).ofReal_comp
  hβc := (Complex.continuous_ofReal.comp continuous_zβ).continuousOn
  hβ₁c := continuousOn_const.congr fun _ hs => ite_eq_left hs.2
  hβ₂ := fun s hs => by
    refine (hasDerivAt_const s ((1 / 4 : ℝ) : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs.2] with y (hy : y < 1)
    exact ite_eq_left hy.le
  hαtail := fun s hs => by simp only [zα_tail t hs]
  hβtail := fun s hs => by simp only [zβ_tail hs, Complex.ofReal_zero]
  hβ₁tail := fun _ hs => ite_eq_right (not_le.2 hs)
  hdet := fun s hs => by
    simp only [Complex.normSq_ofReal]
    have := zρ_pos ht hs
    unfold zρ at this; nlinarith
  hcof := fun s _ => by
    split_ifs <;> simp only [Complex.conj_ofReal, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, mul_zero,
      zero_mul, add_zero, sub_self]
  htwist := fun s hs => by
    have hρ := zρ_pos ht hs.1.le
    have h : zα t s * zα₂ t s = -(zj t s * (zα t s * zα t s - zβ s * zβ s)) := by
      rw [zj_eq (Ioo_subset_Icc_self hs)]
      unfold zρ at hρ ⊢
      unfold zα₂
      field_simp
    simp only [Complex.conj_ofReal, Complex.normSq_ofReal, mul_zero, sub_zero]
    exact_mod_cast h
  hjc := by
    refine ContinuousOn.congr (f := fun s => zc t * (1 + s) * zα t s / zρ t s) ?_
      fun s hs => zj_eq hs
    refine ContinuousOn.div (by have := continuous_zα t; fun_prop)
      (continuous_zρ t).continuousOn fun s hs => (zρ_pos ht hs.1).ne'
  hj0 := zj_nonneg ht
  hjtail := fun _ hs => ite_eq_right fun h => by linarith [h.2]

variable {t : ℝ} {ht : -1 ≤ t ∧ t ≤ 1}

lemma zRay_u : (zRay t ht).u = zu t := rfl

lemma zRay_T : (zRay t ht).T = 1 := rfl

lemma zRay_ρ (s : ℝ) : (zRay t ht).ρ s = zρ t s := by
  simp only [ShearRay.ρ, zRay, Complex.normSq_ofReal, zρ]; ring

lemma zρ_zero : zρ t 0 = ((11 - 3 * t) / 16) ^ 2 - 1 / 16 := by
  simp only [zρ, zα, zβ, hm, zu, zc]; norm_num; ring

/-- `∫_0^1 H₀ α'' = -c/3`, hence `𝒯⁺ = 15/16` in every direction. -/
lemma zRay_Tα : (zRay t ht).Tα 1 = ((15 / 16 : ℝ) : ℂ) := by
  have hint : IntervalIntegrable (fun s => (H0 1 s : ℂ) * (zRay t ht).α₂ s) volume 0
      (zRay t ht).T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (zRay t ht).hT.le]
    refine ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_H0 one_pos)).mono
      Icc_subset_Ici_self).mul ?_
    exact (Complex.continuous_ofReal.comp (by unfold zα₂; fun_prop)).continuousOn
  have h := (zRay t ht).moment_alpha one_pos hint
  have hL : ∫ s in (0:ℝ)..(zRay t ht).T, (H0 1 s : ℂ) * (zRay t ht).α₂ s =
      (((-(zc t / 3)) : ℝ) : ℂ) := by
    rw [zRay_T]
    have hc : ∫ s in (0:ℝ)..1, (H0 1 s : ℂ) * (zRay t ht).α₂ s =
        ∫ s in (0:ℝ)..1, ((-(zc t) * s ^ 2 : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hs1 : s + 1 ≠ 0 := by linarith [hs.1]
      show (H0 1 s : ℂ) * (zα₂ t s : ℂ) = _
      rw [← Complex.ofReal_mul]
      congr 1
      simp only [H0, zα₂]
      field_simp
      ring
    rw [hc, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [hL] at h
  have hu : (zRay t ht).u = zu t := rfl
  rw [hu] at h
  have h2 : (zRay t ht).Tα 1 = 1 + ((((zu t - 1 - zc t / 3) / 2) : ℝ) : ℂ) := by
    push_cast at h ⊢
    linear_combination (-(1 / 2 : ℂ)) * h
  rw [h2]
  simp only [zu, zc]
  push_cast; ring

/-- `μ' ≠ 0` up to and including the break: the shear `σ² > 0` on `[0, 1]`. -/
lemma zRay_μ₁_ne {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : (zRay t ht).μ₁ s ≠ 0 := by
  have hα := zα_pos ht hs.1
  have h1 := zα₁_ge ht hs.1
  have h0 := hm_nonneg s
  have he : (zRay t ht).μ₁ s =
      (((zα t s / 4 + hm s / 4 * zα₁ t s) / zα t s ^ 2 : ℝ) : ℂ) := by
    simp only [ShearRay.μ₁, zRay, ite_eq_left hs.2]
    push_cast
    simp only [zβ]
    push_cast; ring
  rw [he, Complex.ofReal_ne_zero]
  have : 0 < zα t s / 4 + hm s / 4 * zα₁ t s := by positivity
  positivity

end ZeroImpact

open ZeroImpact

/-- The connection `𝔴 = sin θ/(8(s + 1)²) e₁`. -/
def zw (ω : Sky) (s : ℝ) : PerRayDerivations.V2 :=
  (sin ω.1 / (8 * (s + 1) ^ 2)) • EuclideanSpace.single 0 1

lemma zw_norm_sq (ω : Sky) (s : ℝ) : ‖zw ω s‖ ^ 2 = sin ω.1 ^ 2 / 64 * (1 / (s + 1) ^ 4) := by
  rw [zw, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  rcases eq_or_ne (s + 1) 0 with h | h
  · simp [h]
  · field_simp; ring

lemma integral_zw (ω : Sky) (X : ShearRay) :
    ∫ s in Ioi (0:ℝ), (‖zw ω s‖ ^ 2 + X.ρ s * 0) = sin ω.1 ^ 2 / 192 := by
  have h : ∫ s in Ioi (0:ℝ), 1 / (s + 1) ^ 4 = 1 / 3 := by
    have h0 := (integral_Ioi_shift_inv_pow 2 (T := 0) (u := 1) (by norm_num)).2
    norm_num at h0 ⊢
    exact h0
  simp only [mul_zero, add_zero, zw_norm_sq]
  rw [MeasureTheory.integral_const_mul, h]
  ring

lemma integral_zu : ∫ ω : Sky, zu (cos ω.1) ∂skyProb = 1 := by
  have hc : ContinuousOn (fun ω : Sky => zu (cos ω.1)) skyDomain := by
    unfold zu; fun_prop
  rw [integral_skyProb hc]
  have hF : ∀ θ ∈ uIcc (0:ℝ) π,
      HasDerivAt (fun θ => -cos θ + sin θ ^ 2 / 16) (sin θ * zu (cos θ)) θ := fun θ _ => by
    have h := ((hasDerivAt_cos θ).neg).add (((hasDerivAt_sin θ).pow 2).div_const 16)
    convert h using 1
    simp only [zu]; norm_num; ring
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (by unfold zu; exact (by fun_prop : Continuous fun θ => sin θ * (1 + cos θ / 8)).intervalIntegrable _ _)]
  simp only [cos_pi, sin_pi, cos_zero, sin_zero]
  field_simp
  norm_num

/-- **The non-constant-delay sheared zero-impact cone.** -/
def zCone : ShearCone where
  a := 1
  ha := one_pos
  ζ := ((-1 / 16 : ℝ) : ℂ)
  ray := fun ω => zRay (cos ω.1) ⟨neg_one_le_cos _, cos_le_one _⟩
  p0 := fun _ => 0
  w := zw
  e := fun _ _ => 0
  Jm := fun _ _ => 0
  he := fun _ _ => le_rfl
  hcone := fun _ _ => by simp
  fit_mean := by
    rw [intercept_zero]
    simp only [zRay_u, integral_zu, integral_const, smul_eq_mul, mul_one]
    simp
  fit_plus := fun ω => by
    rw [zRay_Tα]; push_cast; ring
  int_u := integrable_skyProb (by simp only [zRay_u]; unfold zu; fun_prop)
  int_ri := integrable_skyProb (by
    simp only [zRay_ρ, zρ_zero]; fun_prop)
  int_p0 := by simp only [mul_zero]; exact integrable_zero _ _ _
  int_radial := fun ω => by
    have h := ((integral_Ioi_shift_inv_pow 2 (T := 0) (u := 1)
      (by norm_num)).1).const_mul (sin ω.1 ^ 2 / 64)
    refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
    rw [zw_norm_sq, mul_zero, add_zero]
  int_Cm := integrable_skyProb (by simp only [integral_zw]; fun_prop)

lemma zCone_ri_sq_le (ω : Sky) : zCone.ri ω ^ 2 ≤ 45 / 64 := by
  rw [zCone.ri_sq]
  show (zRay (cos ω.1) ⟨neg_one_le_cos _, cos_le_one _⟩).ρ 0 ≤ _
  rw [zRay_ρ, zρ_zero]
  have h1 := neg_one_le_cos ω.1
  have h2 := cos_le_one ω.1
  nlinarith

lemma zCone_aC_lt : zCone.aC < 1 := by
  have hle : ∫ ω, zCone.ri ω ^ 2 ∂skyProb ≤ 45 / 64 := by
    calc ∫ ω, zCone.ri ω ^ 2 ∂skyProb ≤ ∫ _ω, (45 / 64 : ℝ) ∂skyProb :=
          integral_mono zCone.int_ri2 (integrable_const _) zCone_ri_sq_le
      _ = 45 / 64 := by simp
  rw [ShearCone.aC, Real.sqrt_lt' one_pos]
  linarith

lemma zCone_Estar2_ge : 1 ≤ zCone.Estar2 := by
  have hm := zCone.mean_u
  have hint : Integrable (fun ω => (zCone.ray ω).u + zCone.ri ω ^ 2 * zCone.p0 ω + zCone.Cm ω)
      skyProb := (zCone.int_u.add zCone.int_p0').add zCone.int_Cm
  have h := integral_mono zCone.int_u hint fun ω => by
    have := zCone.Cm_nonneg ω
    show (zCone.ray ω).u ≤ (zCone.ray ω).u + zCone.ri ω ^ 2 * 0 + zCone.Cm ω
    linarith
  rw [hm] at h
  exact h

/-- **A sheared zero-impact witness with non-constant delay and non-zero connection.** There is a
general sheared cone (so `ShearCone.thm_squares` applies) whose delay `u` is non-constant on
`𝕊²`, whose connection `𝔴` is non-zero, whose shear `σ² > 0` on `[0, T]` jumps to `0` past the
break, which focuses (`j > 0` somewhere), which solves both fitting equations
(`⟨c⟩ = ⟨u⟩ = a = 1`, `M⁺ = ζ = -1/16` in every direction), and with `a∘ < 1 ≤ 2𝓔_*`. -/
theorem exists_shearCone_nonconstant : ∃ C : ShearCone,
    (∃ ω ω', (C.ray ω).u ≠ (C.ray ω').u) ∧
    (∃ ω s, C.w ω s ≠ 0) ∧
    (∀ ω, ∀ s ∈ Icc 0 (C.ray ω).T, 0 < (C.ray ω).σ2 s) ∧
    (∀ ω s, (C.ray ω).T < s → (C.ray ω).σ2 s = 0) ∧
    (∃ ω s, 0 < (C.ray ω).j s) ∧
    C.a = 1 ∧ C.ζ = ((-1 / 16 : ℝ) : ℂ) ∧ (∀ ω, (C.ray ω).Tα C.a - 1 = C.ζ) ∧
    ∫ ω, (C.ray ω).u ∂skyProb = C.a ∧
    C.aC < C.Estar2 := by
  refine ⟨zCone, ⟨(0, 0), (π, 0), ?_⟩, ⟨(π / 2, 0), 0, ?_⟩, fun ω s hs => ?_, fun ω s hs => ?_,
    ⟨(0, 0), 0, ?_⟩, rfl, rfl, zCone.fit_plus, zCone.mean_u,
    lt_of_lt_of_le zCone_aC_lt zCone_Estar2_ge⟩
  · show zu (cos 0) ≠ zu (cos π)
    simp only [cos_zero, cos_pi, zu]; norm_num
  · intro h
    have h2 : ‖zw (π / 2, 0) 0‖ ^ 2 = 0 := by
      rw [show zw (π / 2, 0) 0 = 0 from h, norm_zero]; ring
    rw [zw_norm_sq, sin_pi_div_two] at h2
    norm_num at h2
  · unfold ShearRay.σ2
    exact div_pos (Complex.normSq_pos.2
      (zRay_μ₁_ne (ht := ⟨neg_one_le_cos ω.1, cos_le_one ω.1⟩) hs)) (pow_pos ((zCone.ray ω).ϖ_pos hs.1) 2)
  · unfold ShearRay.σ2; rw [(zCone.ray ω).μ₁_tail hs]; simp
  · show 0 < zj (cos 0) 0
    rw [zj_eq ⟨le_rfl, zero_le_one⟩, cos_zero]
    have := zα_pos (t := 1) ⟨by norm_num, le_rfl⟩ le_rfl
    have := zρ_pos (t := 1) ⟨by norm_num, le_rfl⟩ le_rfl
    have : 0 < zc 1 := by norm_num [zc]
    positivity

end

end NullPenrose.ShearedComplete
