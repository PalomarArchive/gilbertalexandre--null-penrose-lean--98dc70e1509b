module

public import NullPenrose.SphereCalculus

/-!
# The divergence identity of `prop:green` for concrete comparison rays

Proposition `prop:green` asserts that the sky mean of `c - a - div b + L det H` vanishes for every
smooth subcritical impact one-form `b`. Here this is proved for every ambient `C²` field `b`
tangent to the unit sphere with `|b| < d_c(a) = 3√3 a/2`, with `c = intercept a |b|` and
`L = Lker a |b|` the Schwarzschild comparison kernels of `Schwarzschild.lean`.

The manuscript rescales `b` to `W = √(2(a - c)/d²) b`. To avoid square roots we instead use the
weighted Bochner identity of `SphereCalculus.lean` with the weight
`χ_a(y) = ∫_a^∞ (2f/R²) h(fy/R²) dR`, `h(q) = 1/(√(1-q)(1 + √(1-q)))`, for which
* `y χ_a(y) = 2 ∫_a^∞ (D⁻¹ - 1) dR = 2(a - c)` at `y = d²` (`chiK_mul`), and
* `χ_a + y χ_a' = ∫_a^∞ f/(R² D³) dR = L` (`chiK_add`), since `h + q h' = (1-q)^{-3/2}/2`.
The derivative `χ_a'` is obtained by dominated differentiation under the improper integral, with
the explicit bound `√(1 - q) ≥ √(1 - q_max) > 0` below the photon-sphere threshold.
-/

@[expose] public section

namespace NullPenrose.SkyDivergence

noncomputable section

open Real MeasureTheory Set Filter Topology Metric
open NullPenrose.Schwarzschild NullPenrose.SphereCalculus

/-! ## The scalar profile `h` -/

/-- `h(q) = 1/(√(1-q)(1+√(1-q)))`. -/
def hq (q : ℝ) : ℝ := (Real.sqrt (1 - q) * (1 + Real.sqrt (1 - q)))⁻¹

/-- `h'(q) = 1/(2(1-q)^{3/2}) - 1/(2√(1-q)(1+√(1-q))²)`. -/
def hq' (q : ℝ) : ℝ :=
  (2 * Real.sqrt (1 - q) ^ 3)⁻¹ - (2 * Real.sqrt (1 - q) * (1 + Real.sqrt (1 - q)) ^ 2)⁻¹

lemma sqrt_one_sub_pos {q : ℝ} (hq1 : q < 1) : 0 < Real.sqrt (1 - q) :=
  Real.sqrt_pos.2 (by linarith)

lemma hasDerivAt_hq {q : ℝ} (hq1 : q < 1) : HasDerivAt hq (hq' q) q := by
  have hs := sqrt_one_sub_pos hq1
  have h1 : HasDerivAt (fun q => Real.sqrt (1 - q)) (-1 / (2 * Real.sqrt (1 - q))) q := by
    have := ((hasDerivAt_id q).const_sub 1).sqrt (by simp; linarith)
    simpa using this
  have hne : Real.sqrt (1 - q) * (1 + Real.sqrt (1 - q)) ≠ 0 := by positivity
  have h2 := (h1.fun_mul ((hasDerivAt_const q (1:ℝ)).fun_add h1)).fun_inv hne
  unfold hq
  convert h2 using 1
  unfold hq'
  field_simp
  ring

lemma continuousAt_hq' {q : ℝ} (hq1 : q < 1) : ContinuousAt hq' q := by
  have hs := sqrt_one_sub_pos hq1
  have hc : ContinuousAt (fun q => Real.sqrt (1 - q)) q := by fun_prop
  unfold hq'
  have hs1 : (1:ℝ) + Real.sqrt (1 - q) ≠ 0 := by positivity
  exact ((continuousAt_const.mul (hc.pow 3)).inv₀ (mul_pos two_pos (pow_pos hs 3)).ne').sub
    ((continuousAt_const.mul hc |>.mul ((continuousAt_const.add hc).pow 2)).inv₀
      (mul_ne_zero (mul_pos two_pos hs).ne' (pow_ne_zero 2 hs1)))

/-- `q h(q) = (1-q)^{-1/2} - 1`. -/
lemma q_mul_hq {q : ℝ} (hq1 : q < 1) : q * hq q = (Real.sqrt (1 - q))⁻¹ - 1 := by
  have hs := sqrt_one_sub_pos hq1
  have hs2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  unfold hq
  set s := Real.sqrt (1 - q)
  have hq' : q = 1 - s ^ 2 := by linarith
  rw [hq']
  field_simp
  ring

/-- `h(q) + q h'(q) = 1/(2(1-q)^{3/2})`. -/
lemma hq_add {q : ℝ} (hq1 : q < 1) : hq q + q * hq' q = (2 * Real.sqrt (1 - q) ^ 3)⁻¹ := by
  have hs := sqrt_one_sub_pos hq1
  have hs2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  unfold hq NullPenrose.SkyDivergence.hq'
  set s := Real.sqrt (1 - q)
  have hq' : q = 1 - s ^ 2 := by linarith
  rw [hq']
  field_simp
  ring

/-- Bounds below the threshold: if `q ≤ q_m < 1` and `s_m = √(1 - q_m)`, then `0 ≤ h ≤ 1/s_m`
and `|h'| ≤ 1/(2 s_m³) + 1/(2 s_m)`. -/
lemma hq_bounds {q qm : ℝ} (hqm : qm < 1) (hqq : q ≤ qm) :
    0 ≤ hq q ∧ hq q ≤ (Real.sqrt (1 - qm))⁻¹ ∧
      |hq' q| ≤ (2 * Real.sqrt (1 - qm) ^ 3)⁻¹ + (2 * Real.sqrt (1 - qm))⁻¹ := by
  have hsm := sqrt_one_sub_pos hqm
  have hs := sqrt_one_sub_pos (lt_of_le_of_lt hqq hqm)
  have hle : Real.sqrt (1 - qm) ≤ Real.sqrt (1 - q) := Real.sqrt_le_sqrt (by linarith)
  set s := Real.sqrt (1 - q)
  set m := Real.sqrt (1 - qm)
  refine ⟨by unfold hq; positivity, ?_, ?_⟩
  · unfold hq
    rw [inv_le_inv₀ (by positivity) hsm]
    nlinarith
  · unfold hq'
    have hA : 0 ≤ (2 * s ^ 3)⁻¹ := by positivity
    have hB : 0 ≤ (2 * s * (1 + s) ^ 2)⁻¹ := by positivity
    have hA' : (2 * s ^ 3)⁻¹ ≤ (2 * m ^ 3)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ hsm.le hle 3
      linarith
    have hB' : (2 * s * (1 + s) ^ 2)⁻¹ ≤ (2 * m)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      have : 1 ≤ (1 + s) ^ 2 := by nlinarith
      nlinarith
    rw [abs_le]
    constructor <;> linarith

/-! ## The weight `χ_a` -/

/-- The integrand of `χ_a(y)`. -/
def chiF (a y R : ℝ) : ℝ := 2 * f a R / R ^ 2 * hq (f a R * y / R ^ 2)

/-- The integrand of `χ_a'(y)`. -/
def chiF' (a y R : ℝ) : ℝ := 2 * f a R ^ 2 / R ^ 4 * hq' (f a R * y / R ^ 2)

/-- `χ_a(y) = ∫_a^∞ (2f/R²) h(fy/R²) dR`. -/
def chiK (a y : ℝ) : ℝ := ∫ R in Ioi a, chiF a y R

/-- `χ_a'(y) = ∫_a^∞ (2f²/R⁴) h'(fy/R²) dR`. -/
def chiK' (a y : ℝ) : ℝ := ∫ R in Ioi a, chiF' a y R

lemma dc_sq_pos {a : ℝ} (ha : 0 < a) : 0 < dc a ^ 2 := by have := dc_pos ha; positivity

/-- Below the threshold: `f y/R² ≤ max(Y, 0)/d_c²` for `y ≤ Y`, `R ≥ a`. -/
lemma q_le {a R y Y : ℝ} (ha : 0 < a) (hR : a ≤ R) (hy : y ≤ Y) :
    f a R * y / R ^ 2 ≤ max Y 0 / dc a ^ 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have hf := f_nonneg ha hR
  have hps := photon_sphere ha hR
  have hdc : 4 / (27 * a ^ 2) = 1 / dc a ^ 2 := by rw [dc_sq]; field_simp
  rw [hdc] at hps
  have hfr : 0 ≤ f a R / R ^ 2 := by positivity
  have hY : y ≤ max Y 0 := le_trans hy (le_max_left _ _)
  have h0 : 0 ≤ max Y 0 := le_max_right _ _
  calc f a R * y / R ^ 2 = f a R / R ^ 2 * y := by ring
    _ ≤ f a R / R ^ 2 * max Y 0 := mul_le_mul_of_nonneg_left hY hfr
    _ ≤ 1 / dc a ^ 2 * max Y 0 := mul_le_mul_of_nonneg_right hps h0
    _ = max Y 0 / dc a ^ 2 := by ring

lemma qmax_lt {a Y : ℝ} (ha : 0 < a) (hY : Y < dc a ^ 2) : max Y 0 / dc a ^ 2 < 1 := by
  have := dc_sq_pos ha
  rw [div_lt_one this]
  exact max_lt hY this

lemma f_le_one' {a R : ℝ} (ha : 0 < a) (hR : a ≤ R) : f a R ≤ 1 := (f_lt_one ha hR).le

/-- Pointwise bound for the `χ_a` integrand. -/
lemma chiF_bound {a y R Y : ℝ} (ha : 0 < a) (hR : a ≤ R) (hy : y ≤ Y) (hY : Y < dc a ^ 2) :
    ‖chiF a y R‖ ≤ 2 * (Real.sqrt (1 - max Y 0 / dc a ^ 2))⁻¹ * (1 / R ^ (0 + 2)) := by
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  obtain ⟨h0, h1, -⟩ := hq_bounds (qmax_lt ha hY) (q_le ha hR hy)
  have hf := f_nonneg ha hR
  have hf1 := f_le_one' ha hR
  have hc0 : 0 ≤ 2 * f a R / R ^ 2 := div_nonneg (mul_nonneg zero_le_two hf) (by positivity)
  unfold chiF
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc0 h0)]
  have : 2 * f a R / R ^ 2 ≤ 2 / R ^ 2 := by gcongr; linarith
  calc 2 * f a R / R ^ 2 * hq (f a R * y / R ^ 2)
      ≤ 2 / R ^ 2 * (Real.sqrt (1 - max Y 0 / dc a ^ 2))⁻¹ :=
        mul_le_mul this h1 h0 (by positivity)
    _ = 2 * (Real.sqrt (1 - max Y 0 / dc a ^ 2))⁻¹ * (1 / R ^ (0 + 2)) := by ring

/-- Pointwise bound for the `χ_a'` integrand. -/
lemma chiF'_bound {a y R Y : ℝ} (ha : 0 < a) (hR : a ≤ R) (hy : y ≤ Y) (hY : Y < dc a ^ 2) :
    ‖chiF' a y R‖ ≤ 2 * ((2 * Real.sqrt (1 - max Y 0 / dc a ^ 2) ^ 3)⁻¹ +
      (2 * Real.sqrt (1 - max Y 0 / dc a ^ 2))⁻¹) * (1 / R ^ (2 + 2)) := by
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  obtain ⟨-, -, h2⟩ := hq_bounds (qmax_lt ha hY) (q_le ha hR hy)
  have hf := f_nonneg ha hR
  have hf1 := f_le_one' ha hR
  have hc0 : 0 ≤ 2 * f a R ^ 2 / R ^ 4 := by positivity
  unfold chiF'
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
  have hf2 : f a R ^ 2 ≤ 1 := by nlinarith
  have : 2 * f a R ^ 2 / R ^ 4 ≤ 2 / R ^ 4 := by gcongr; linarith
  calc 2 * f a R ^ 2 / R ^ 4 * |hq' (f a R * y / R ^ 2)|
      ≤ 2 / R ^ 4 * ((2 * Real.sqrt (1 - max Y 0 / dc a ^ 2) ^ 3)⁻¹ +
          (2 * Real.sqrt (1 - max Y 0 / dc a ^ 2))⁻¹) :=
        mul_le_mul this h2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma measurable_chiF (a y : ℝ) : Measurable fun R => chiF a y R := by
  unfold chiF hq f; fun_prop

lemma measurable_chiF' (a y : ℝ) : Measurable fun R => chiF' a y R := by
  unfold chiF' hq' f; fun_prop

lemma integrable_chiF {a y : ℝ} (ha : 0 < a) (hy : y < dc a ^ 2) :
    IntegrableOn (fun R => chiF a y R) (Ioi a) := by
  have hb := ((integral_Ioi_inv_pow 0 ha).1).const_mul
    (2 * (Real.sqrt (1 - max y 0 / dc a ^ 2))⁻¹)
  refine hb.mono' (measurable_chiF a y).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun R hR => chiF_bound ha (le_of_lt hR) le_rfl hy

lemma integrable_chiF' {a y : ℝ} (ha : 0 < a) (hy : y < dc a ^ 2) :
    IntegrableOn (fun R => chiF' a y R) (Ioi a) := by
  have hb := ((integral_Ioi_inv_pow 2 ha).1).const_mul
    (2 * ((2 * Real.sqrt (1 - max y 0 / dc a ^ 2) ^ 3)⁻¹ +
      (2 * Real.sqrt (1 - max y 0 / dc a ^ 2))⁻¹))
  refine hb.mono' (measurable_chiF' a y).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun R hR => chiF'_bound ha (le_of_lt hR) le_rfl hy

lemma hasDerivAt_chiF {a y R : ℝ} (ha : 0 < a) (hR : a ≤ R) (hy : y < dc a ^ 2) :
    HasDerivAt (fun y => chiF a y R) (chiF' a y R) y := by
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have hq1 : f a R * y / R ^ 2 < 1 := lt_of_le_of_lt (q_le ha hR le_rfl) (qmax_lt ha hy)
  have hlin : HasDerivAt (fun y => f a R * y / R ^ 2) (f a R / R ^ 2) y := by
    have := ((hasDerivAt_id y).const_mul (f a R)).div_const (R ^ 2)
    simpa using this
  have h3' := (hasDerivAt_hq hq1).comp y hlin
  have h3 : HasDerivAt (fun y => hq (f a R * y / R ^ 2))
      (hq' (f a R * y / R ^ 2) * (f a R / R ^ 2)) y := h3'
  have := h3.const_mul (2 * f a R / R ^ 2)
  unfold chiF chiF'
  convert this using 1
  ring

/-- **`χ_a` is differentiable below the photon-sphere threshold**, with derivative `χ_a'`. -/
theorem hasDerivAt_chiK {a y₀ : ℝ} (ha : 0 < a) (hy : y₀ < dc a ^ 2) :
    HasDerivAt (chiK a) (chiK' a y₀) y₀ := by
  set Y := (y₀ + dc a ^ 2) / 2 with hYdef
  have hY : Y < dc a ^ 2 := by rw [hYdef]; linarith
  have hyY : y₀ < Y := by rw [hYdef]; linarith
  set m := Real.sqrt (1 - max Y 0 / dc a ^ 2)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi a))
    (F := fun y R => chiF a y R) (F' := fun y R => chiF' a y R) (x₀ := y₀)
    (bound := fun R => 2 * ((2 * m ^ 3)⁻¹ + (2 * m)⁻¹) * (1 / R ^ (2 + 2)))
    (Iio_mem_nhds hyY)
    (Eventually.of_forall fun y => (measurable_chiF a y).aestronglyMeasurable)
    (integrable_chiF ha hy) (measurable_chiF' a y₀).aestronglyMeasurable ?_
    (((integral_Ioi_inv_pow 2 ha).1).const_mul _) ?_
  · exact key.2
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun R hR y hyb =>
      chiF'_bound ha (le_of_lt hR) (le_of_lt hyb) hY
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun R hR y hyb =>
      hasDerivAt_chiF ha (le_of_lt hR) (lt_trans hyb hY)

/-- **`χ_a'` is continuous below the threshold.** -/
theorem continuousOn_chiK' {a : ℝ} (ha : 0 < a) : ContinuousOn (chiK' a) (Iio (dc a ^ 2)) := by
  intro y₀ hy₀
  have hy : y₀ < dc a ^ 2 := hy₀
  refine ContinuousAt.continuousWithinAt ?_
  set Y := (y₀ + dc a ^ 2) / 2 with hYdef
  have hY : Y < dc a ^ 2 := by rw [hYdef]; linarith
  have hyY : y₀ < Y := by rw [hYdef]; linarith
  set m := Real.sqrt (1 - max Y 0 / dc a ^ 2)
  apply continuousAt_of_dominated (μ := volume.restrict (Ioi a))
    (bound := fun R => 2 * ((2 * m ^ 3)⁻¹ + (2 * m)⁻¹) * (1 / R ^ (2 + 2)))
  · exact Eventually.of_forall fun y => (measurable_chiF' a y).aestronglyMeasurable
  · filter_upwards [Iio_mem_nhds hyY] with y hyb
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun R hR => chiF'_bound ha (le_of_lt hR) (le_of_lt hyb) hY
  · exact ((integral_Ioi_inv_pow 2 ha).1).const_mul _
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun R hR => ?_
    have hR' : a ≤ R := le_of_lt hR
    have hq1 : f a R * y₀ / R ^ 2 < 1 := lt_of_le_of_lt (q_le ha hR' le_rfl) (qmax_lt ha hy)
    have hc : ContinuousAt (fun y => hq' (f a R * y / R ^ 2)) y₀ :=
      (continuousAt_hq' hq1).comp (f := fun y => f a R * y / R ^ 2) (by fun_prop)
    unfold chiF'
    exact continuousAt_const.mul hc

/-! ## The two identities -/

lemma D_sqrt {a y R : ℝ} (hy : 0 ≤ y) :
    D a (Real.sqrt y) R = Real.sqrt (1 - f a R * y / R ^ 2) := by
  unfold D Q; rw [Real.sq_sqrt hy]

/-- `y χ_a(y) = 2(a - c(a, √y))`. -/
theorem chiK_mul {a y : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) :
    y * chiK a y = 2 * (a - intercept a (Real.sqrt y)) := by
  have hpt : ∀ R ∈ Ioi a, y * chiF a y R = 2 * (1 / D a (Real.sqrt y) R - 1) := fun R hR => by
    have hR' : a ≤ R := le_of_lt hR
    have hR0 : 0 < R := lt_trans ha hR
    have hq1 : f a R * y / R ^ 2 < 1 := lt_of_le_of_lt (q_le ha hR' le_rfl) (qmax_lt ha hy)
    rw [D_sqrt hy0, one_div, ← q_mul_hq hq1]
    unfold chiF
    field_simp
  unfold chiK intercept
  rw [← MeasureTheory.integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hpt,
    MeasureTheory.integral_const_mul]
  ring

/-- `χ_a(y) + y χ_a'(y) = L(a, √y)`. -/
theorem chiK_add {a y : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) :
    chiK a y + y * chiK' a y = Lker a (Real.sqrt y) := by
  have hpt : ∀ R ∈ Ioi a, chiF a y R + y * chiF' a y R = lDens a (Real.sqrt y) R := fun R hR => by
    have hR' : a ≤ R := le_of_lt hR
    have hR0 : 0 < R := lt_trans ha hR
    have hq1 : f a R * y / R ^ 2 < 1 := lt_of_le_of_lt (q_le ha hR' le_rfl) (qmax_lt ha hy)
    have hadd := hq_add hq1
    have hs := sqrt_one_sub_pos hq1
    unfold chiF chiF' lDens
    rw [D_sqrt hy0]
    have e : 2 * f a R / R ^ 2 * hq (f a R * y / R ^ 2) +
        y * (2 * f a R ^ 2 / R ^ 4 * hq' (f a R * y / R ^ 2)) =
        2 * f a R / R ^ 2 * (hq (f a R * y / R ^ 2) +
          f a R * y / R ^ 2 * hq' (f a R * y / R ^ 2)) := by
      field_simp
    rw [e, hadd]
    field_simp
  unfold chiK chiK' Lker
  rw [← MeasureTheory.integral_const_mul, ← integral_add (integrable_chiF ha hy)
    ((integrable_chiF' ha hy).const_mul y)]
  exact setIntegral_congr_fun measurableSet_Ioi hpt

/-! ## The sky-mean divergence identity -/

/-- The intercept along the sky as a function of `|b|²`: `c(a, √y) = a - y χ_a(y)/2`. -/
lemma intercept_eq_chi {a y : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) :
    intercept a (Real.sqrt y) = a - y * chiK a y / 2 := by
  have := chiK_mul ha hy0 hy
  linarith

lemma continuousOn_chiK {a : ℝ} (ha : 0 < a) : ContinuousOn (chiK a) (Iio (dc a ^ 2)) :=
  fun _y hy => (hasDerivAt_chiK ha hy).continuousAt.continuousWithinAt

section Sky

variable {a : ℝ} (ha : 0 < a) {b : V3 → V3} (hb : ContDiff ℝ 2 b)
  (hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2)
include ha hb hsub

/-- The comparison intercept `c(a, |b|)` is continuous on the sky. -/
theorem continuous_intercept_sky :
    Continuous fun p : ℝ × ℝ => intercept a (Real.sqrt (sqS b p.1 p.2)) := by
  have hc : Continuous fun p : ℝ × ℝ => chiK a (sqS b p.1 p.2) :=
    (continuousOn_chiK ha).comp_continuous (continuous_sqS hb) fun p => hsub p.1 p.2
  have e : (fun p : ℝ × ℝ => intercept a (Real.sqrt (sqS b p.1 p.2))) =
      fun p => a - sqS b p.1 p.2 * chiK a (sqS b p.1 p.2) / 2 := funext fun p =>
    intercept_eq_chi ha (dot_self_nonneg' _) (hsub p.1 p.2)
  rw [e]
  exact continuous_const.sub (((continuous_sqS hb).mul hc).div_const 2)

omit hb in
/-- Pointwise, the divergence terms are half the weighted Bochner integrand minus `div b`. -/
lemma div_eq_bochner (p : ℝ × ℝ) :
    intercept a (Real.sqrt (sqS b p.1 p.2)) - a - divS b p.1 p.2 +
      Lker a (Real.sqrt (sqS b p.1 p.2)) * detS b p.1 p.2 =
      (2 * (chiK a (sqS b p.1 p.2) + sqS b p.1 p.2 * chiK' a (sqS b p.1 p.2)) *
          detS b p.1 p.2 - sqS b p.1 p.2 * chiK a (sqS b p.1 p.2)) / 2 - divS b p.1 p.2 := by
  have h0 : 0 ≤ sqS b p.1 p.2 := dot_self_nonneg' _
  have h1 := chiK_mul ha h0 (hsub p.1 p.2)
  have h2 := chiK_add ha h0 (hsub p.1 p.2)
  rw [h2]
  linarith

/-- The divergence terms `c - a - div b + L det ∇b` are continuous on the sky. -/
theorem continuous_div_sky :
    Continuous fun p : ℝ × ℝ => intercept a (Real.sqrt (sqS b p.1 p.2)) - a - divS b p.1 p.2 +
      Lker a (Real.sqrt (sqS b p.1 p.2)) * detS b p.1 p.2 := by
  have hχ : ∀ y ∈ Iio (dc a ^ 2), HasDerivAt (chiK a) (chiK' a y) y := fun y hy =>
    hasDerivAt_chiK ha hy
  have hB := continuous_bochner_integrand hb hχ (continuousOn_chiK' ha) hsub
  have hd : Continuous fun p : ℝ × ℝ => divS b p.1 p.2 :=
    continuous_divS (contDiff_one_of_two hb)
  rw [funext (div_eq_bochner ha hsub)]
  exact (hB.div_const 2).sub hd

/-- **The divergence identity of `prop:green`.** For every ambient `C²` field `b` tangent to the
unit sphere and strictly subcritical for the comparison scale `a > 0` (`|b| < d_c(a)`), with
`c = c(a, |b|)` and `L = L(a, |b|)` the Schwarzschild intercept and kernel,
`⟨c - a - div b + L det ∇b⟩ = 0` on the normalized sky. -/
theorem sky_divergence_zero (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) :
    ∫ p, (intercept a (Real.sqrt (sqS b p.1 p.2)) - a - divS b p.1 p.2 +
      Lker a (Real.sqrt (sqS b p.1 p.2)) * detS b p.1 p.2) ∂skyProb = 0 := by
  have hχ : ∀ y ∈ Iio (dc a ^ 2), HasDerivAt (chiK a) (chiK' a y) y := fun y hy =>
    hasDerivAt_chiK ha hy
  have hBc := continuous_bochner_integrand hb hχ (continuousOn_chiK' ha) hsub
  have hBi := bochner_skyProb_weighted hb htan hχ (continuousOn_chiK' ha) hsub
  have hdc : Continuous fun p : ℝ × ℝ => divS b p.1 p.2 :=
    continuous_divS (contDiff_one_of_two hb)
  have hdi : ∫ p, divS b p.1 p.2 ∂skyProb = 0 :=
    integral_divS_skyProb (contDiff_one_of_two hb) htan
  simp_rw [div_eq_bochner ha hsub]
  rw [integral_sub ((integrable_skyProb hBc.continuousOn).div_const 2)
    (integrable_skyProb hdc.continuousOn), integral_div, hBi, hdi]
  simp

end Sky

end

end NullPenrose.SkyDivergence
