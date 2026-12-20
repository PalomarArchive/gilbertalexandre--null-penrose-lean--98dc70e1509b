module

public import NullPenrose.SkyTransport

/-!
# A solved cone of round generators at nonzero impact

`SkyTransport.RoundSkyCone.toSolved` derives every field of a `SolvedNonzeroImpactCone` for round
generators except the two fitting equations `eq:fit`. Here they are solved at a genuinely nonzero
impact field.

* **The kernels in the squared impact** (`eq:impactder`). The intercept `c(y) = a - y χ_a(y)/2`
  (`cK`) and the delay `L(y) = ∫_a^∞ f/(R² D_y³) dR` (`LY`) are `C¹` in `y = d²` on the whole
  admissible range, including negative `y` (`contDiffOn_cK`, `contDiffOn_LY`), with
  `∂_y c = -L/2` (`hasDerivAt_cK`) and `∂_y L = ∫_a^∞ 3f²/(2R⁴D_y⁵) dR` (`hasDerivAt_LY`), by
  dominated differentiation under the improper integral.
* **The moments of a round generator.** For `E = (s + u) Id`, `𝒥E = (s + u) Λ_b` is symmetric and
  trace free, so the moment identity `eq:moment` (`BreakPath.moment`) gives
  `𝒯⁺ = 1 + L(u - c)` (`plus_Tm_round`); equivalently the kernel moments are
  `∫_0^∞ (k_a + K_a)(s + u) ds = 2 + 2L(u - c)` (`moments_round`), i.e. `∫(k + K) = 2L` and
  `∫(k + K)s = 2 - 2cL`. Hence `M⁺ = L(H⁺ + u - c)` (`ζr_round`): the second fitting equation
  `M⁺ = ζ` is solved by `u = c - div b/2 + Re ζ/L` when `curl b = 0`, `Im ζ = 0`, and the first
  one `⟨c⟩ = ⟨u⟩` then forces `Re ζ = 0` (`⟨div b⟩ = 0`, `⟨1/L⟩ > 0`).
* **The witness** (`exists_solved_nonzero_impact_cone_b_ne_zero`). At `a = 1` the gradient field
  `b_ε(x) = ε(e₃ - x₃x)` (`ε = 1/4`), curl free with `div b = -2εx₃` and `|b|² = ε²(1 - x₃²)` on
  the sphere, and `u = c(|b|²) + εx₃`, extended off the sphere through the bounded smooth function
  `2x₃/(1 + |x|²)`, solve both fitting equations with `ζ = 0`; `u ≥ 1 - 2ε² - ε > 0`.
-/

@[expose] public section

namespace NullPenrose.NonzeroImpactWitness

noncomputable section

open Real MeasureTheory Set Filter Topology Metric
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.RayFamily NullPenrose.SkyTransport
open NullPenrose.SkyDivergence (chiK chiK' hasDerivAt_chiK continuousOn_chiK' chiK_add
  intercept_eq_chi)
open NullPenrose.GeneralCoframeReduction (Lamb ofPM)

/-! ## 1. The intercept and the delay as `C¹` functions of the squared impact -/

/-- The intercept in the squared impact, `c(y) = a - y χ_a(y)/2`. -/
def cK (a y : ℝ) : ℝ := a - y * chiK a y / 2

/-- The delay `L = χ_a + y χ_a'` in the squared impact. -/
def LK (a y : ℝ) : ℝ := chiK a y + y * chiK' a y

lemma cK_eq {a y : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) :
    cK a y = intercept a (Real.sqrt y) :=
  (intercept_eq_chi ha hy0 hy).symm

lemma LK_eq {a y : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) :
    LK a y = Lker a (Real.sqrt y) :=
  chiK_add ha hy0 hy

/-- **The impact derivative of the intercept** (`eq:impactder`): `∂_y c = -L/2`. -/
theorem hasDerivAt_cK {a y : ℝ} (ha : 0 < a) (hy : y < dc a ^ 2) :
    HasDerivAt (cK a) (-(LK a y / 2)) y := by
  have h := (((hasDerivAt_id y).mul (hasDerivAt_chiK ha hy)).div_const 2).const_sub a
  refine h.congr_deriv ?_
  simp only [id, LK]
  ring

lemma continuousOn_LK {a : ℝ} (ha : 0 < a) : ContinuousOn (LK a) (Iio (dc a ^ 2)) :=
  (SkyDivergence.continuousOn_chiK ha).add (continuousOn_id.mul (continuousOn_chiK' ha))

/-- **The intercept is `C¹` in the squared impact** on `y < d_c(a)²`. -/
theorem contDiffOn_cK {a : ℝ} (ha : 0 < a) : ContDiffOn ℝ 1 (cK a) (Iio (dc a ^ 2)) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
  refine ⟨fun y hy => (hasDerivAt_cK ha hy).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ((continuousOn_LK ha).div_const 2).neg.congr fun y hy => ?_
  exact (hasDerivAt_cK ha hy).deriv

/-! ### The delay as an improper integral, and its impact derivative -/

/-- The delay `L(y) = ∫_a^∞ f/(R² D_y³) dR`, for every admissible `y` (`RayFamily.YD`). -/
def LY (a y : ℝ) : ℝ := ∫ R in Ioi a, lDensY a y R

/-- The density `3f²/(2R⁴D_y⁵)` of `∂_y L`. -/
def l2Dens (a y R : ℝ) : ℝ := 3 * f a R ^ 2 / (2 * (R ^ 4 * DY a y R ^ 5))

/-- `∂_y L(y) = ∫_a^∞ 3f²/(2R⁴D_y⁵) dR`. -/
def L1Y (a y : ℝ) : ℝ := ∫ R in Ioi a, l2Dens a y R

lemma LY_eq {a y : ℝ} (hy0 : 0 ≤ y) : LY a y = Lker a (Real.sqrt y) := by
  simp only [LY, Lker, lDens_eq, Real.sq_sqrt hy0]

lemma integrableOn_inv_pow {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) (C : ℝ) :
    IntegrableOn (fun R : ℝ => C / R ^ n) (Ioi a) := by
  have h := (integrableOn_Ioi_rpow_of_lt (show (-(n : ℝ)) < -1 by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith) ha).const_mul C
  refine IntegrableOn.congr_fun h (fun R (hR : a < R) => ?_) measurableSet_Ioi
  have hR0 : 0 < R := lt_trans ha hR
  rw [Real.rpow_neg hR0.le, Real.rpow_natCast, div_eq_mul_inv]

/-- `∂_y (f/(R² D_y³)) = 3f²/(2R⁴D_y⁵)`. -/
lemma hasDerivAt_lDensY_y {a y R : ℝ} (hR : R ≠ 0) (hQ : 0 < QY a y R) :
    HasDerivAt (fun y => lDensY a y R) (l2Dens a y R) y := by
  have hQd : HasDerivAt (fun y => QY a y R) (-(f a R / R ^ 2)) y := by
    have := ((hasDerivAt_id y).const_mul (f a R / R ^ 2)).const_sub 1
    unfold QY
    convert this using 1
    · funext y; simp only [id]; ring
    · ring
  have hs : HasDerivAt (fun y => Real.sqrt (QY a y R))
      (-(f a R / R ^ 2) / (2 * Real.sqrt (QY a y R))) y := hQd.sqrt hQ.ne'
  have hD : 0 < Real.sqrt (QY a y R) := Real.sqrt_pos.2 hQ
  have h3 := (hs.pow 3).const_mul (R ^ 2)
  have hne : R ^ 2 * Real.sqrt (QY a y R) ^ 3 ≠ 0 := by positivity
  have h := (hasDerivAt_const y (f a R)).div h3 hne
  show HasDerivAt (fun y => f a R / (R ^ 2 * Real.sqrt (QY a y R) ^ 3)) _ y
  refine h.congr_deriv ?_
  simp only [l2Dens, DY, Pi.pow_apply]
  generalize Real.sqrt (QY a y R) = t at hD ⊢
  push_cast
  field_simp
  ring

/-- `Ioi a ⊆ Ici (a/2)`. -/
lemma Ioi_subset_half {a : ℝ} (ha : 0 < a) : Ioi a ⊆ Ici (a / 2) := fun R (hR : a < R) =>
  show a / 2 ≤ R by linarith

section Delay

variable {a : ℝ} (ha : 0 < a)
include ha

/-- A ball around an admissible `y₀` on which the floor `q_low` exceeds `q_low(y₀)/2`. -/
lemma exists_ball_qlow {y₀ : ℝ} (hy : y₀ ∈ YD a) :
    ∃ ε > 0, ∀ y ∈ ball y₀ ε, y ∈ YD a ∧ qlow a y₀ / 2 < qlow a y :=
  Metric.eventually_nhds_iff_ball.1 (eventually_qlow ha hy)

lemma continuousOn_lDensY_Ioi {y : ℝ} (hy : y ∈ YD a) : ContinuousOn (lDensY a y) (Ioi a) :=
  (continuousOn_lDensY ha hy).mono (Ioi_subset_half ha)

lemma continuousOn_l2Dens {y : ℝ} (hy : y ∈ YD a) : ContinuousOn (l2Dens a y) (Ici (a / 2)) :=
  fun R hR => by
    have hR0 : R ≠ 0 := (lt_of_lt_of_le (half_pos ha) hR).ne'
    have hD := DY_pos ha hy hR
    have hDc : ContinuousAt (fun R => DY a y R) R :=
      ContinuousAt.comp_of_eq (g := fun q : ℝ × ℝ => DY a q.1 q.2) (f := fun R : ℝ => (y, R))
        (continuousAt_DY_joint hR0) (continuousAt_const.prodMk continuousAt_id) rfl
    have hc : ContinuousAt (fun R => 3 * f a R ^ 2 / (2 * (R ^ 4 * DY a y R ^ 5))) R :=
      (continuousAt_const.mul ((continuousAt_f a hR0).pow 2)).div
        (continuousAt_const.mul ((continuousAt_id.pow 4).mul (hDc.pow 5)))
        (by positivity)
    exact hc.continuousWithinAt

/-- `|f/(R²D_y³)| ≤ 1/(R² δ^{3/2})` once `D_y² ≥ δ`. -/
lemma abs_lDensY_le {y R δ : ℝ} (hδ : 0 < δ) (hR : a ≤ R) (hQ : δ ≤ QY a y R) :
    |lDensY a y R| ≤ (1 / Real.sqrt δ ^ 3) / R ^ 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have hsq : Real.sqrt δ ≤ DY a y R := Real.sqrt_le_sqrt hQ
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hf := abs_f_le_one ha (show a / 2 ≤ R by linarith)
  have h3 : Real.sqrt δ ^ 3 ≤ DY a y R ^ 3 := pow_le_pow_left₀ hsδ.le hsq 3
  have hD : 0 < DY a y R := lt_of_lt_of_le hsδ hsq
  rw [lDensY, abs_div, abs_of_pos (by positivity : 0 < R ^ 2 * DY a y R ^ 3)]
  calc |f a R| / (R ^ 2 * DY a y R ^ 3) ≤ 1 / (R ^ 2 * Real.sqrt δ ^ 3) := by gcongr
    _ = (1 / Real.sqrt δ ^ 3) / R ^ 2 := by field_simp

/-- `|3f²/(2R⁴D_y⁵)| ≤ (3/(2δ^{5/2}))/R⁴` once `D_y² ≥ δ`. -/
lemma abs_l2Dens_le {y R δ : ℝ} (hδ : 0 < δ) (hR : a ≤ R) (hQ : δ ≤ QY a y R) :
    |l2Dens a y R| ≤ (3 / (2 * Real.sqrt δ ^ 5)) / R ^ 4 := by
  have hR0 : 0 < R := lt_of_lt_of_le ha hR
  have hsq : Real.sqrt δ ≤ DY a y R := Real.sqrt_le_sqrt hQ
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hf := abs_f_le_one ha (show a / 2 ≤ R by linarith)
  have hf2 : f a R ^ 2 ≤ 1 := by
    have := sq_abs (f a R); nlinarith [abs_nonneg (f a R)]
  have h5 : Real.sqrt δ ^ 5 ≤ DY a y R ^ 5 := pow_le_pow_left₀ hsδ.le hsq 5
  have hD : 0 < DY a y R := lt_of_lt_of_le hsδ hsq
  rw [l2Dens, abs_of_nonneg (by positivity)]
  calc 3 * f a R ^ 2 / (2 * (R ^ 4 * DY a y R ^ 5)) ≤ 3 * 1 / (2 * (R ^ 4 * Real.sqrt δ ^ 5)) := by
        gcongr
    _ = (3 / (2 * Real.sqrt δ ^ 5)) / R ^ 4 := by field_simp

lemma integrableOn_lDensY {y : ℝ} (hy : y ∈ YD a) : IntegrableOn (lDensY a y) (Ioi a) := by
  have hδ := qlow_pos ha hy
  refine Integrable.mono' (integrableOn_inv_pow ha le_rfl (1 / Real.sqrt (qlow a y) ^ 3))
    ((continuousOn_lDensY_Ioi ha hy).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun R (hR : a < R) => ?_)
  rw [Real.norm_eq_abs]
  exact abs_lDensY_le ha hδ hR.le (QY_ge_qlow ha (by linarith))

/-- **The impact derivative of the delay**: `∂_y L = ∫_a^∞ 3f²/(2R⁴D_y⁵) dR`. -/
theorem hasDerivAt_LY {y₀ : ℝ} (hy : y₀ ∈ YD a) : HasDerivAt (LY a) (L1Y a y₀) y₀ := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_qlow ha hy
  set δ := qlow a y₀ / 2 with hδdef
  have hδ : 0 < δ := half_pos (qlow_pos ha hy)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi a))
    (F := fun y R => lDensY a y R) (F' := fun y R => l2Dens a y R) (x₀ := y₀)
    (bound := fun R => (3 / (2 * Real.sqrt δ ^ 5)) / R ^ 4) (ball_mem_nhds y₀ hε) ?_
    (integrableOn_lDensY ha hy)
    (((continuousOn_l2Dens ha hy).mono (Ioi_subset_half ha)).aestronglyMeasurable
      measurableSet_Ioi) ?_ (integrableOn_inv_pow ha (by norm_num) _) ?_
  · exact key.2
  · filter_upwards [ball_mem_nhds y₀ hε] with y hy'
    exact (continuousOn_lDensY_Ioi ha (hball y hy').1).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun R (hR : a < R) y hy' =>
      ?_)
    rw [Real.norm_eq_abs]
    exact abs_l2Dens_le ha hδ hR.le (le_trans (hball y hy').2.le (QY_ge_qlow ha (by linarith)))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun R (hR : a < R) y hy' =>
      ?_)
    exact hasDerivAt_lDensY_y (lt_trans ha hR).ne' (QY_pos ha (hball y hy').1 (by linarith))

/-- **The impact derivative of the delay is continuous.** -/
theorem continuousOn_L1Y : ContinuousOn (L1Y a) (YD a) := by
  intro y₀ hy
  obtain ⟨ε, hε, hball⟩ := exists_ball_qlow ha hy
  set δ := qlow a y₀ / 2 with hδdef
  have hδ : 0 < δ := half_pos (qlow_pos ha hy)
  refine (continuousAt_of_dominated (μ := volume.restrict (Ioi a))
    (F := fun y R => l2Dens a y R) (bound := fun R => (3 / (2 * Real.sqrt δ ^ 5)) / R ^ 4)
    ?_ ?_ (integrableOn_inv_pow ha (by norm_num) _) ?_).continuousWithinAt
  · filter_upwards [ball_mem_nhds y₀ hε] with y hy'
    exact ((continuousOn_l2Dens ha (hball y hy').1).mono (Ioi_subset_half ha)).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ball_mem_nhds y₀ hε] with y hy'
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun R (hR : a < R) => ?_)
    rw [Real.norm_eq_abs]
    exact abs_l2Dens_le ha hδ hR.le (le_trans (hball y hy').2.le (QY_ge_qlow ha (by linarith)))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun R (hR : a < R) => ?_)
    have hR' : a / 2 ≤ R := by linarith
    have hR0 : R ≠ 0 := (lt_trans ha hR).ne'
    have hDc : ContinuousAt (fun y => DY a y R) y₀ :=
      ContinuousAt.comp_of_eq (g := fun q : ℝ × ℝ => DY a q.1 q.2) (f := fun y : ℝ => (y, R))
        (continuousAt_DY_joint hR0) (continuousAt_id.prodMk continuousAt_const) rfl
    show ContinuousAt (fun y => 3 * f a R ^ 2 / (2 * (R ^ 4 * DY a y R ^ 5))) y₀
    exact continuousAt_const.div (continuousAt_const.mul (continuousAt_const.mul (hDc.pow 5)))
      (by have := DY_pos ha hy hR'; positivity)

/-- **The delay is `C¹` in the squared impact** on the whole admissible range. -/
theorem contDiffOn_LY : ContDiffOn ℝ 1 (LY a) (YD a) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen (isOpen_YD a)]
  refine ⟨fun y hy => (hasDerivAt_LY ha hy).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_L1Y ha).congr fun y hy => (hasDerivAt_LY ha hy).deriv

end Delay

/-! ## 2. The moments of a round generator -/

lemma plus_eq_zero_of {A : M2} (h0 : A 0 0 = -A 1 1) (h1 : A 0 1 = 0) (h2 : A 1 0 = 0) :
    plus A = 0 := by
  apply Complex.ext <;> simp [plus, h0, h1, h2]

lemma plus_zero' : plus (0 : M2) = 0 := plus_eq_zero_of (by simp) (by simp) (by simp)

lemma plus_mInt_zero {F : ℝ → M2} (h0 : ∀ s, F s 0 0 = -F s 1 1) (h1 : ∀ s, F s 0 1 = 0)
    (h2 : ∀ s, F s 1 0 = 0) (t₀ t₁ : ℝ) : plus (mInt F t₀ t₁) = 0 :=
  plus_eq_zero_of (by simp only [mInt, Matrix.of_apply, h0, intervalIntegral.integral_neg])
    (by simp only [mInt, Matrix.of_apply, h1, intervalIntegral.integral_zero])
    (by simp only [mInt, Matrix.of_apply, h2, intervalIntegral.integral_zero])

lemma plus_mIoi_zero {F : ℝ → M2} (h0 : ∀ s, F s 0 0 = -F s 1 1) (h1 : ∀ s, F s 0 1 = 0)
    (h2 : ∀ s, F s 1 0 = 0) (t : ℝ) : plus (mIoi F t) = 0 :=
  plus_eq_zero_of (by simp only [mIoi, Matrix.of_apply, h0, integral_neg])
    (by simp only [mIoi, Matrix.of_apply, h1, integral_zero])
    (by simp only [mIoi, Matrix.of_apply, h2, integral_zero])

/-- `Λ_b = (3a/2R⁵)(d² Id - 2 b b)` at `b = d e¹` is diagonal and trace free. -/
lemma Lamb_adapted_entries (a R d : ℝ) :
    Lamb a R ![d, 0] 0 0 = -Lamb a R ![d, 0] 1 1 ∧ Lamb a R ![d, 0] 0 1 = 0 ∧
      Lamb a R ![d, 0] 1 0 = 0 := by
  simp only [Lamb_apply]
  refine ⟨?_, ?_, ?_⟩
  · simp; ring
  · simp
  · simp

/-- A smul of `Λ_b` by a scalar function has the trace-free diagonal shape. -/
lemma plus_shape {c : ℝ → ℝ} {a d : ℝ} {R : ℝ → ℝ} :
    (∀ s, (c s • Lamb a (R s) ![d, 0]) 0 0 = -(c s • Lamb a (R s) ![d, 0]) 1 1) ∧
      (∀ s, (c s • Lamb a (R s) ![d, 0]) 0 1 = 0) ∧
      (∀ s, (c s • Lamb a (R s) ![d, 0]) 1 0 = 0) := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩ <;>
    simp only [Matrix.smul_apply, smul_eq_mul, (Lamb_adapted_entries a (R s) d).1,
      (Lamb_adapted_entries a (R s) d).2.1, (Lamb_adapted_entries a (R s) d).2.2] <;> ring

section Round

variable {N : NonzeroImpactRay} (hN : RoundRay.IsRound N) (h2 : ∀ s, N.X.α₂ s = 0)
  (h3 : ∀ s, N.X.β₂ s = 0)
include hN

lemma E_round (s : ℝ) : N.path.E s = (s + N.X.u) • (1 : M2) := by
  show ofPM (N.X.α s) (N.X.β s) = _
  rw [hN.hα, hN.hβ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM]

lemma E₁_round (s : ℝ) : N.path.E₁ s = 1 := by
  show ofPM (N.X.α₁ s) (N.X.β₁ s) = 1
  rw [hN.hα₁, hN.hβ₁]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM]

include h2 h3

omit hN in
lemma E₂_round (s : ℝ) : N.path.E₂ s = 0 := by
  show ofPM (N.X.α₂ s) (N.X.β₂ s) = 0
  rw [h2, h3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM]

/-- **The complex-linear moment of a round generator**: `𝒯⁺ = 1 + L(u - c)`, from the moment
identity `eq:moment`, whose left side `∫ H₀ 𝒥E` is trace free for `E = (s + u) Id`. -/
theorem plus_Tm_round :
    plus N.Tm = 1 + (N.L : ℂ) * ((N.X.u - intercept N.a N.d : ℝ) : ℂ) := by
  have hm := congrArg plus (N.path.moment N.hr N.hR0 N.hbv)
  have hL : (N.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 N.L_pos.ne'
  have hF : ∀ s, H0 N.a N.d N.R s • (N.path.E₂ s + Lamb N.a (N.R s) N.bv * N.path.E s) =
      (H0 N.a N.d N.R s * (s + N.X.u)) • Lamb N.a (N.R s) N.bv := fun s => by
    rw [E₂_round h2 h3, E_round hN, zero_add, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hG : ∀ s, H0 N.a N.d N.R s • (Lamb N.a (N.R s) N.bv * N.path.E s) =
      (H0 N.a N.d N.R s * (s + N.X.u)) • Lamb N.a (N.R s) N.bv := fun s => by
    rw [E_round hN, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  simp only [hF, hG] at hm
  rw [show N.bv = ![N.d, 0] from rfl] at hm
  obtain ⟨p0, p1, p2⟩ := plus_shape (c := fun s => H0 N.a N.d N.R s * (s + N.X.u)) (a := N.a)
    (d := N.d) (R := N.R)
  rw [plus_add, plus_add, plus_mInt_zero p0 p1 p2, plus_mIoi_zero p0 p1 p2, E₁_round hN,
    sub_self, smul_zero, plus_zero', zero_add, zero_add] at hm
  have hA : N.path.A = N.X.u • (1 : M2) := rfl
  rw [hA, plus_sub, plus_add, plus_smul, plus_smul, plus_sub, plus_one, plus_smul,
    plus_one] at hm
  show plus (Tmom N.a N.d N.R ![N.d, 0] N.path) = _
  have hLd : (N.L : ℂ) = (Lker N.a N.d : ℂ) := rfl
  rw [hLd] at hL ⊢
  push_cast at hm ⊢
  field_simp at hm
  linear_combination -hm

/-- **`M⁺ = L(H⁺ + u - c)` for round generators.** -/
theorem ζr_round : N.ζr = (N.L : ℂ) * (plus N.H + ((N.X.u - intercept N.a N.d : ℝ) : ℂ)) := by
  rw [NonzeroImpactRay.ζr, NonzeroImpactRay.M, plus_sub, plus_add, plus_smul, plus_one,
    plus_Tm_round hN h2 h3]
  ring

/-- **The kernel moments of a round generator**:
`∫_0^∞ k_a(s + u) + ∫_0^∞ K_a(s + u) = 2 + 2L(u - c)`. -/
theorem moments_round : (∫ s in Ioi (0:ℝ), k N.a (N.R s) * (s + N.X.u)) +
    ∫ s in Ioi (0:ℝ), Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * (s + N.X.u) =
      2 + 2 * N.L * (N.X.u - intercept N.a N.d) := by
  have h := congrArg Complex.re (plus_Tm_round hN h2 h3)
  rw [← hN.Tm00, ← hN.Tm11]
  simp only [plus, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.ofReal_re] at h
  linarith

end Round

/-! ### The kernel moments `B = ∫(k + K)` and `A = ∫(k + K)s` of the canonical rays -/

/-- `k_a + K_a` along the canonical ray of squared impact `y`. -/
def kK (a y s : ℝ) : ℝ := k a (rayY a y s) +
  Green.Kray a (Real.sqrt y) (rayY a y) (lr a (Real.sqrt y) (rayY a y)) s

/-- `B(y) = ∫_0^∞ (k_a + K_a)`. -/
def Bmom (a y : ℝ) : ℝ := ∫ s in Ioi (0:ℝ), kK a y s

/-- `A(y) = ∫_0^∞ (k_a + K_a) s`. -/
def Amom (a y : ℝ) : ℝ := ∫ s in Ioi (0:ℝ), kK a y s * s

section Moments

variable {a y : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2)
include ha hy0 hy

/-- The round ray of terminal radius `u` along the canonical ray of squared impact `y`. -/
abbrev rr (u : ℝ) (hu : 0 < u) : NonzeroImpactRay := RoundRay.roundRay a y u ha hy0 hy hu 0

lemma integrableOn_kσ_y (u : ℝ) (hu : 0 < u) :
    IntegrableOn (fun s => k a (rayY a y s) * (s + u)) (Ioi 0) :=
  (RoundRay.isRound_roundRay ha hy0 hy hu (0 : M2)).integrableOn_kσ

lemma integrableOn_Kσ_y (u : ℝ) (hu : 0 < u) :
    IntegrableOn (fun s => Green.Kray a (Real.sqrt y) (rayY a y)
      (lr a (Real.sqrt y) (rayY a y)) s * (s + u)) (Ioi 0) :=
  (RoundRay.isRound_roundRay ha hy0 hy hu (0 : M2)).integrableOn_Kσ

lemma integrableOn_kK_σ (u : ℝ) (hu : 0 < u) :
    IntegrableOn (fun s => kK a y s * (s + u)) (Ioi 0) :=
  ((integrableOn_kσ_y ha hy0 hy u hu).add (integrableOn_Kσ_y ha hy0 hy u hu)).congr_fun
    (fun s _ => by simp only [Pi.add_apply, kK]; ring) measurableSet_Ioi

lemma sigma_round (u : ℝ) (hu : 0 < u) :
    ∫ s in Ioi (0:ℝ), kK a y s * (s + u) =
      2 + 2 * Lker a (Real.sqrt y) * (u - intercept a (Real.sqrt y)) := by
  have hN := RoundRay.isRound_roundRay ha hy0 hy hu (0 : M2)
  have h : (∫ s in Ioi (0:ℝ), k a (rayY a y s) * (s + u)) +
      (∫ s in Ioi (0:ℝ), Green.Kray a (Real.sqrt y) (rayY a y)
        (lr a (Real.sqrt y) (rayY a y)) s * (s + u)) =
      2 + 2 * Lker a (Real.sqrt y) * (u - intercept a (Real.sqrt y)) :=
    moments_round hN (fun _ => rfl) (fun _ => rfl)
  rw [← integral_add (integrableOn_kσ_y ha hy0 hy u hu) (integrableOn_Kσ_y ha hy0 hy u hu)] at h
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp only [kK]; ring

/-- **`B = 2L`**: `∫_0^∞ (k_a + K_a) ds = 2L`. -/
theorem Bmom_eq : Bmom a y = 2 * Lker a (Real.sqrt y) := by
  have i1 := integrableOn_kK_σ ha hy0 hy 1 one_pos
  have i2 := integrableOn_kK_σ ha hy0 hy 2 two_pos
  have e := integral_sub i2 i1
  rw [sigma_round ha hy0 hy 2 two_pos, sigma_round ha hy0 hy 1 one_pos] at e
  unfold Bmom
  rw [show (fun s => kK a y s) = fun s => kK a y s * (s + 2) - kK a y s * (s + 1) by
    funext s; ring]
  rw [e]; ring

/-- **`A = 2 - 2cL`**: `∫_0^∞ (k_a + K_a) s ds = 2 - 2cL`. -/
theorem Amom_eq : Amom a y = 2 - 2 * intercept a (Real.sqrt y) * Lker a (Real.sqrt y) := by
  have i1 := integrableOn_kK_σ ha hy0 hy 1 one_pos
  have i2 := integrableOn_kK_σ ha hy0 hy 2 two_pos
  have e := integral_sub (i1.const_mul 2) i2
  rw [MeasureTheory.integral_const_mul, sigma_round ha hy0 hy 2 two_pos,
    sigma_round ha hy0 hy 1 one_pos] at e
  unfold Amom
  rw [show (fun s => kK a y s * s) = fun s => 2 * (kK a y s * (s + 1)) - kK a y s * (s + 2) by
    funext s; ring]
  rw [e]; ring

end Moments

/-- **The kernel moments are `C¹` in the squared impact**: `B = 2L` and `A = 2 - 2cL` extend to
`C¹` functions on `0 ≤ y < d_c²` (`contDiffOn_LY`, `contDiffOn_cK`). -/
theorem contDiffOn_moments {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (fun y => 2 * LY a y) (YD a) ∧
      ContDiffOn ℝ 1 (fun y => 2 - 2 * cK a y * LY a y) (YD a) ∧
      ∀ y, 0 ≤ y → y < dc a ^ 2 →
        Bmom a y = 2 * LY a y ∧ Amom a y = 2 - 2 * cK a y * LY a y := by
  have hc : ContDiffOn ℝ 1 (cK a) (YD a) :=
    (contDiffOn_cK ha).mono fun y hy => (show y < dc a ^ 2 from hy.2)
  refine ⟨contDiffOn_const.mul (contDiffOn_LY ha),
    contDiffOn_const.sub ((contDiffOn_const.mul hc).mul (contDiffOn_LY ha)),
    fun y hy0 hy => ⟨?_, ?_⟩⟩
  · rw [Bmom_eq ha hy0 hy, LY_eq hy0]
  · rw [Amom_eq ha hy0 hy, LY_eq hy0, cK_eq ha hy0 hy]

/-! ## 3. The second fitting equation on the sky -/

/-- **`M⁺` of the round ray at a sky point**:
`M⁺ = L(|b|) (div b/2 + u - c(|b|) + i curl b/2)`. -/
theorem skyRay_ζr {a : ℝ} (ha : 0 < a) {b : V3 → V3} (hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2)
    {u : V3 → ℝ} (hupos : ∀ θ φ, 0 < u (nVec θ φ)) (ω : ℝ × ℝ) :
    (skyRay a ha b hsub u hupos ω).ζr = (Lker a (Real.sqrt (sqS b ω.1 ω.2)) : ℂ) *
      (((divS b ω.1 ω.2 / 2 + (u (nVec ω.1 ω.2) - intercept a (Real.sqrt (sqS b ω.1 ω.2))) : ℝ)
        : ℂ) + ((curlS b ω.1 ω.2 / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [ζr_round (skyRay_isRound ha hsub hupos ω) (fun _ => rfl) (fun _ => rfl), skyRay_H,
    AdaptedFrame.plus_Hadapt, plus_Hframe]
  simp only [NonzeroImpactRay.L, skyRay_a, skyRay_d, skyRay_u]
  push_cast
  ring

/-! ## 4. The witness at `b_ε(x) = ε(e₃ - x₃ x)` -/

/-- `e₃`. -/
def e3 : V3 := ![0, 0, 1]

/-- **The impact field** `b_ε(x) = ε(e₃ - x₃x)`: on the unit sphere, the tangential gradient of
the height `εx₃`. -/
def bε (ε : ℝ) (x : V3) : V3 := ε • (e3 - x 2 • x)

lemma contDiff_bε (ε : ℝ) : ContDiff ℝ 2 (bε ε) := by
  have h2 : ContDiff ℝ 2 (fun x : V3 => x 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff
  unfold bε
  exact (contDiff_const.sub (h2.smul contDiff_id)).const_smul ε

lemma e3_dot (x : V3) : e3 ⬝ᵥ x = x 2 := by rw [dot3]; simp [e3]
lemma dot_e3 (x : V3) : x ⬝ᵥ e3 = x 2 := by rw [dot3]; simp [e3]
lemma e3_two : e3 2 = 1 := rfl

lemma nVec_two (θ φ : ℝ) : nVec θ φ 2 = cos θ := by simp [nVec]

lemma bε_dot (ε : ℝ) (x : V3) : bε ε x ⬝ᵥ x = ε * (x 2 - x 2 * (x ⬝ᵥ x)) := by
  simp only [bε, smul_dotProduct, sub_dotProduct, e3_dot, smul_eq_mul]

lemma htan_bε (ε : ℝ) : ∀ x : V3, x ⬝ᵥ x = 1 → bε ε x ⬝ᵥ x = 0 := fun x hx => by
  rw [bε_dot, hx]; ring

lemma bε_sq (ε : ℝ) {x : V3} (hx : x ⬝ᵥ x = 1) : bε ε x ⬝ᵥ bε ε x = ε ^ 2 * (1 - x 2 ^ 2) := by
  simp only [bε, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, e3_dot,
    dot_e3, e3_two, hx, smul_eq_mul]
  ring

lemma sqS_bε (ε θ φ : ℝ) : sqS (bε ε) θ φ = ε ^ 2 * (1 - cos θ ^ 2) := by
  rw [sqS, bε_sq ε (nVec_dot_self θ φ), nVec_two]

lemma hasDerivAt_bε_line (ε : ℝ) (x v : V3) :
    HasDerivAt (fun t : ℝ => bε ε (x + t • v)) (ε • -(x 2 • v + v 2 • x)) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hc : HasDerivAt (fun t : ℝ => (x + t • v) 2) (v 2) 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).mul_const (v 2)).const_add (x 2)
    simp only [id, one_mul] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp
  have hp := hc.smul hγ
  have h := ((hasDerivAt_const (0:ℝ) e3).sub hp).const_smul ε
  simp only [zero_smul, add_zero, zero_sub] at h
  exact h

lemma fderiv_bε (ε : ℝ) (x v : V3) : fderiv ℝ (bε ε) x v = ε • -(x 2 • v + v 2 • x) := by
  have hγ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have h1 := ((contDiff_bε ε).differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hγ (by simp)
  exact h1.unique (hasDerivAt_bε_line ε x v)

/-- `div_S b_ε = -2ε x₃`. -/
lemma divS_bε (ε θ φ : ℝ) : divS (bε ε) θ φ = -(2 * ε * cos θ) := by
  simp only [divS, fderiv_bε, smul_dotProduct, neg_dotProduct, add_dotProduct, smul_eq_mul,
    nVec_dot_eθ, nVec_dot_eφ, eθ_dot_self, eφ_dot_self, nVec_two]
  ring

/-- `curl_S b_ε = 0`. -/
lemma curlS_bε (ε θ φ : ℝ) : curlS (bε ε) θ φ = 0 := by
  simp only [curlS, fderiv_bε, smul_dotProduct, neg_dotProduct, add_dotProduct, smul_eq_mul,
    nVec_dot_eθ, nVec_dot_eφ, eθ_dot_eφ, dotProduct_comm (eφ θ φ) (eθ θ φ)]
  ring

/-- The bounded smooth extension `2x₃/(1 + |x|²)` of the height `x₃` off the unit sphere. -/
def hx (x : V3) : ℝ := 2 * x 2 / (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))

lemma contDiff_hx : ContDiff ℝ 1 hx := by
  unfold hx
  exact ContDiff.div (by fun_prop) (by fun_prop) fun x => by positivity

lemma hx_nVec (θ φ : ℝ) : hx (nVec θ φ) = cos θ := by
  have h := nVec_dot_self θ φ
  rw [dot3] at h
  unfold hx
  rw [show nVec θ φ 0 ^ 2 + nVec θ φ 1 ^ 2 + nVec θ φ 2 ^ 2 = 1 by linarith, nVec_two]
  ring

lemma hx_sq_le (x : V3) : hx x ^ 2 ≤ 1 := by
  unfold hx
  have hS : 0 < 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by positivity
  rw [div_pow, div_le_one (by positivity)]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (1 - x 2 ^ 2), sq_nonneg (x 2),
    mul_nonneg (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
      (add_nonneg (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))) (sq_nonneg (x 2)))]

/-- The squared impact `ε²(1 - h²)` of the extension. -/
def Yb (ε : ℝ) (x : V3) : ℝ := ε ^ 2 * (1 - hx x ^ 2)

/-- **The terminal radius** `u = c(|b|²) + εx₃ = c(|b|²) - div b/2` on the sphere, extended through
`h`. -/
def uε (ε : ℝ) (x : V3) : ℝ := cK 1 (Yb ε x) + ε * hx x

lemma Yb_nonneg (ε : ℝ) (x : V3) : 0 ≤ Yb ε x := by
  unfold Yb; have := hx_sq_le x; nlinarith [sq_nonneg ε]

lemma Yb_le (ε : ℝ) (x : V3) : Yb ε x ≤ ε ^ 2 := by
  unfold Yb; nlinarith [sq_nonneg ε, sq_nonneg (hx x), mul_nonneg (sq_nonneg ε) (sq_nonneg (hx x))]

lemma dc_one_sq : dc 1 ^ 2 = 27 / 4 := by rw [dc_sq]; norm_num

lemma Yb_lt {ε : ℝ} (hε : ε ^ 2 < 27 / 4) (x : V3) : Yb ε x < dc 1 ^ 2 := by
  rw [dc_one_sq]; exact lt_of_le_of_lt (Yb_le ε x) hε

lemma contDiff_uε {ε : ℝ} (hε : ε ^ 2 < 27 / 4) : ContDiff ℝ 1 (uε ε) := by
  have hY : ContDiff ℝ 1 (Yb ε) := by
    unfold Yb; exact contDiff_const.mul (contDiff_const.sub (contDiff_hx.pow 2))
  have h := (contDiffOn_cK one_pos).comp_contDiff hY fun x => (Yb_lt hε x : Yb ε x ∈ Iio _)
  exact h.add (contDiff_const.mul contDiff_hx)

lemma Yb_nVec (ε θ φ : ℝ) : Yb ε (nVec θ φ) = sqS (bε ε) θ φ := by
  rw [Yb, hx_nVec, sqS_bε]

lemma sqS_bε_lt {ε : ℝ} (hε : ε ^ 2 < 27 / 4) (θ φ : ℝ) : sqS (bε ε) θ φ < dc 1 ^ 2 := by
  rw [← Yb_nVec]; exact Yb_lt hε _

/-- On the sphere `u = c(|b|²) - div b/2`. -/
lemma uε_nVec {ε : ℝ} (hε : ε ^ 2 < 27 / 4) (θ φ : ℝ) :
    uε ε (nVec θ φ) = intercept 1 (Real.sqrt (sqS (bε ε) θ φ)) - divS (bε ε) θ φ / 2 := by
  rw [uε, Yb_nVec, cK_eq one_pos (show 0 ≤ sqS (bε ε) θ φ from dot_self_nonneg' _)
    (sqS_bε_lt hε θ φ), hx_nVec, divS_bε]
  ring

/-- `u ≥ 1 - 2ε² - ε` on the sphere (`a - c ≤ 2d²/a` for `d ≤ a`). -/
lemma uε_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (θ φ : ℝ) : 0 < uε ε (nVec θ φ) := by
  have hε' : ε ^ 2 < 27 / 4 := by nlinarith
  have hy0 : 0 ≤ sqS (bε ε) θ φ := dot_self_nonneg' _
  have hyle : sqS (bε ε) θ φ ≤ ε ^ 2 := by
    rw [← Yb_nVec]; exact Yb_le ε _
  have hr := RoundRay.isRay_round one_pos hy0 (sqS_bε_lt hε' θ φ)
  have hd1 : Real.sqrt (sqS (bε ε) θ φ) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have h := hr.subcrit.delay_quadratic hd1
  rw [Real.sq_sqrt hy0] at h
  rw [uε_nVec hε', divS_bε]
  have hc : -1 ≤ cos θ := neg_one_le_cos θ
  nlinarith

/-- **The witness cone**: `a = 1`, `b = b_{1/4}`, `u = c(|b|²) - div b/2`, unit current, `p₀ = 0`,
`ζ = 0`. Both fitting equations `eq:fit` are solved. -/
def witnessCone : RoundSkyCone where
  a := 1
  ha := one_pos
  b := bε (1 / 4)
  hb := contDiff_bε _
  htan := htan_bε _
  hsub := sqS_bε_lt (by norm_num)
  u := uε (1 / 4)
  hu := contDiff_uε (by norm_num)
  hupos := uε_pos (by norm_num) le_rfl
  Cv := fun _ => e3
  hCv := continuous_const
  p0 := fun _ => 0
  hp0 := fun _ => le_rfl
  hp0c := continuousOn_const
  ζ := 0
  fit_mean := by
    have hb1 : ContDiff ℝ 1 (bε (1 / 4)) := (contDiff_bε _).of_le (by norm_num)
    have hc := SkyDivergence.continuous_intercept_sky one_pos (contDiff_bε (1 / 4)) (sqS_bε_lt (by norm_num))
    have i1 := integrable_skyProb hc.continuousOn
    have i2 := (integrable_skyProb (continuous_divS hb1).continuousOn).div_const 2
    have e : ∫ ω, uε (1 / 4) (nVec ω.1 ω.2) ∂skyProb =
        ∫ ω, (intercept 1 (Real.sqrt (sqS (bε (1 / 4)) ω.1 ω.2)) -
          divS (bε (1 / 4)) ω.1 ω.2 / 2) ∂skyProb :=
      integral_congr_ae (Eventually.of_forall fun ω => uε_nVec (by norm_num) ω.1 ω.2)
    rw [e, integral_sub i1 i2, MeasureTheory.integral_div,
      integral_divS_skyProb hb1 (htan_bε _), zero_div, sub_zero]
  fit_plus := fun ω => by
    rw [skyRay_ζr, uε_nVec (by norm_num), curlS_bε]
    simp

/-- **A solved nonzero-impact cone of round generators with `b ≠ 0`.** Both fitting equations
`eq:fit` hold at the genuinely nonzero, curl-free impact field `b(x) = (e₃ - x₃x)/4`
(`b(e₁) = e₃/4 ≠ 0`), every field of `SolvedNonzeroImpactCone` is derived
(`RoundSkyCone.toSolved`), and hence `2𝓔_* ≥ a∘`. -/
theorem exists_solved_nonzero_impact_cone_b_ne_zero : ∃ C : RoundSkyCone,
    (∃ x : V3, x ⬝ᵥ x = 1 ∧ C.b x ≠ 0) ∧ C.ζ = 0 ∧ C.a = 1 ∧
      C.toSolved.toFitted.aC ≤ C.toSolved.toFitted.Estar2 := by
  refine ⟨witnessCone, ⟨![1, 0, 0], by rw [dot3]; simp, fun h => ?_⟩, rfl, rfl,
    witnessCone.energy_ge⟩
  have := congrFun h 2
  simp [witnessCone, bε, e3] at this

end

end NullPenrose.NonzeroImpactWitness
