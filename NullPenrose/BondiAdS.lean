module

public import NullPenrose.ChargedPenrose

/-!
# Sections 7–8: the Bondi and anti-de Sitter limits (`thm:bondi`, `thm:equal`, `thm:ads`)

* **Integrable matter (`eq:integrable`, l. 1299).** If `r² ‖e‖_{L¹}` is integrable on `[R₀, ∞)`
  then `r_k³ ‖e‖_{L¹}(r_k) → 0` along some `r_k → ∞` (`exists_seq_cube_tendsto_zero`).
* **The one-dimensional estimates of the proof of `thm:bondi`.** The Hardy bound
  `∫ H² ≤ 4∫ r²G²` for `H = ∫_r^∞ G` (`hardy_tail`), the majorant bound
  `(3/2)∫ v² ≤ ∫ r v G`, hence `∫ v² ≤ (4/9)∫ r²G²`, for `v' + 2v/r = G` (`majorant_bound`), the
  integrating-factor bound for `eq:lum3`, `z' + κz = F`, `κ ≥ 0`:
  `|z(r)| ≤ |z(r₀)| + ∫|F|` (`lum3_bound`), and the `o(1)` bookkeeping of the uniformization error
  `𝖧(‖z‖ + r(𝖧 + 𝖶 + 𝖶²)) → 0` (`uniformization_error_tendsto`).
* **Radial reduction of `eq:lum1`–`eq:lum3`** on a Reissner–Nordström sheet (`lum_radial_RN`).
* **Limit passage.** The finite charged inequality passes to the limit along any filter
  (`limit_passage`); with the subsequence lemma this gives the charged Bondi bound
  (`BondiEnd.charged_bound`, `thm:bondi` with `thm:charge`), and along `z ↓ 0` the
  anti-de Sitter bound (`AdSEnd.charged_bound`, `thm:ads`). Both records are inhabited.
* **`thm:equal`: the tilted Schwarzschild / Reissner–Nordström rows (`eq:Schrows`).**
  `E₁ = g(e¹ - I_d H₁)` solves `E₁'' = λE₁` (`row1_jacobi`) and
  `E₂ = R(cos I e² - (sin I/d) H₂)` solves `E₂'' + (λ + 2C₀²)E₂ = 0` (`row2_jacobi`), given the
  scalar ray relations, which hold on Reissner–Nordström rays (`rn_row2_coefficient`,
  `rn_g_jacobi`).
-/

@[expose] public section

namespace NullPenrose.BondiAdS

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.FiniteInequality NullPenrose.ChargedPenrose

/-! ## The integrable-matter subsequence (`eq:integrable`) -/

/-- **Integrable matter has a good subsequence.** If `e ≥ 0` on `[R₀, ∞)` and `r² e(r)` is
integrable there, then `r_k³ e(r_k) → 0` along some sequence `r_k → ∞` with `r_k ≥ R₀`.
Otherwise `r² e ≥ ε/r` on some `[R₁, ∞)`, whose integral over `[R₁, R₁ e^{B/ε + 1}]` exceeds the
total `B = ∫ r² e`. -/
theorem exists_seq_cube_tendsto_zero {eL1 : ℝ → ℝ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hnn : ∀ r, R₀ ≤ r → 0 ≤ eL1 r) (hint : IntegrableOn (fun r => r ^ 2 * eL1 r) (Ici R₀)) :
    ∃ r : ℕ → ℝ, (∀ k, R₀ ≤ r k) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun k => r k ^ 3 * eL1 (r k)) atTop (𝓝 0) := by
  have key : ∀ M ε : ℝ, 0 < ε → ∃ x, max R₀ M ≤ x ∧ x ^ 3 * eL1 x < ε := by
    intro M ε hε
    by_contra hcon
    push Not at hcon
    set R₁ := max R₀ M
    have hR₁ : 0 < R₁ := lt_of_lt_of_le hR₀ (le_max_left _ _)
    set B := ∫ r in Ici R₀, r ^ 2 * eL1 r
    have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ici fun r hr => by
      have := hnn r hr; positivity
    set R₂ := R₁ * Real.exp (B / ε + 1) with hR₂def
    have hexp : 1 ≤ Real.exp (B / ε + 1) := Real.one_le_exp (by positivity)
    have hR₂ : R₁ ≤ R₂ := le_mul_of_one_le_right hR₁.le hexp
    have hR₂0 : 0 < R₂ := lt_of_lt_of_le hR₁ hR₂
    have hsub : Ioc R₁ R₂ ⊆ Ici R₀ := fun x hx => le_trans (le_max_left _ _) hx.1.le
    have hii : IntervalIntegrable (fun r => r ^ 2 * eL1 r) volume R₁ R₂ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR₂).2 (hint.mono_set hsub)
    have hc : ContinuousOn (fun r : ℝ => ε * (1 / r)) (Icc R₁ R₂) := fun x hx =>
      (continuousAt_const.mul (continuousAt_const.div continuousAt_id
        (lt_of_lt_of_le hR₁ hx.1).ne')).continuousWithinAt
    have hlow : ∫ r in R₁..R₂, ε * (1 / r) ≤ ∫ r in R₁..R₂, r ^ 2 * eL1 r :=
      intervalIntegral.integral_mono_on hR₂ (hc.intervalIntegrable_of_Icc hR₂) hii
        fun r hr => by
          have hr0 : 0 < r := lt_of_lt_of_le hR₁ hr.1
          have h := div_le_div_of_nonneg_right (hcon r hr.1) hr0.le
          calc ε * (1 / r) = ε / r := by ring
            _ ≤ r ^ 3 * eL1 r / r := h
            _ = r ^ 2 * eL1 r := by field_simp
    have hval : ∫ r in R₁..R₂, ε * (1 / r) = B + ε := by
      rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hR₁ hR₂0]
      have h1 : R₂ / R₁ = Real.exp (B / ε + 1) := by rw [hR₂def]; field_simp
      have h2 : ε * (B / ε) = B := by field_simp
      rw [h1, Real.log_exp, mul_add, h2, mul_one]
    have hup : ∫ r in R₁..R₂, r ^ 2 * eL1 r ≤ B := by
      rw [intervalIntegral.integral_of_le hR₂]
      exact setIntegral_mono_set hint
        (ae_restrict_of_forall_mem measurableSet_Ici fun r hr => by
          have := hnn r hr; positivity)
        (Eventually.of_forall fun x (hx : x ∈ Ioc R₁ R₂) => (hsub hx : x ∈ Ici R₀))
    linarith
  choose x hx using fun k : ℕ => key (k : ℝ) (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨x, fun k => le_trans (le_max_left _ _) (hx k).1, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun k => le_trans (le_max_right _ _) (hx k).1)
      tendsto_natCast_atTop_atTop
  · refine squeeze_zero (fun k => ?_) (fun k => (hx k).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 := le_trans (le_max_left _ _) (hx k).1
    have := hnn _ h0
    have : 0 ≤ x k := le_trans hR₀.le h0
    positivity

/-! ## The one-dimensional estimates in the proof of `thm:bondi` -/

/-- **Hardy's inequality for the tail `𝖧 ≤ ∫_r^∞ 𝖦`**, on a finite interval: if `H' = -G` on
`[r₀, R]` with `H(R) = 0` and `r₀ ≥ 0`, then `∫ H² ≤ 4∫ r²G²`. -/
theorem hardy_tail {H G : ℝ → ℝ} {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ ≤ R)
    (hH : ∀ r ∈ Icc r₀ R, HasDerivAt H (-G r) r) (hG : ContinuousOn G (Icc r₀ R))
    (hHR : H R = 0) :
    ∫ r in r₀..R, H r ^ 2 ≤ 4 * ∫ r in r₀..R, r ^ 2 * G r ^ 2 := by
  have hHc : ContinuousOn H (Icc r₀ R) := fun r hr => (hH r hr).continuousAt.continuousWithinAt
  have hu : uIcc r₀ R = Icc r₀ R := uIcc_of_le hR
  have iA : IntervalIntegrable (fun r => H r ^ 2) volume r₀ R :=
    (hHc.pow 2).intervalIntegrable_of_Icc hR
  have iB : IntervalIntegrable (fun r => r ^ 2 * G r ^ 2) volume r₀ R :=
    ((continuousOn_id.pow 2).mul (hG.pow 2)).intervalIntegrable_of_Icc hR
  have iC : IntervalIntegrable (fun r => r * H r * G r) volume r₀ R :=
    ((continuousOn_id.mul hHc).mul hG).intervalIntegrable_of_Icc hR
  -- `(r H²)' = H² - 2 r H G`
  have hF : ∀ r ∈ uIcc r₀ R, HasDerivAt (fun r => r * H r ^ 2)
      (H r ^ 2 - 2 * (r * H r * G r)) r := fun r hr => by
    rw [hu] at hr
    have := (hasDerivAt_id' r).mul ((hH r hr).pow 2)
    convert this using 1; simp only [Pi.pow_apply]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (iA.sub (iC.const_mul 2))
  rw [intervalIntegral.integral_sub iA (iC.const_mul 2), intervalIntegral.integral_const_mul,
    hHR] at hFTC
  have hb : 0 ≤ r₀ * H r₀ ^ 2 := by positivity
  -- `2 r H G ≤ H²/2 + 2 r²G²`
  have hamgm : ∫ r in r₀..R, r * H r * G r ≤
      1 / 4 * (∫ r in r₀..R, H r ^ 2) + ∫ r in r₀..R, r ^ 2 * G r ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (iA.const_mul _) iB]
    exact intervalIntegral.integral_mono_on hR iC ((iA.const_mul _).add iB) fun r _ => by
      nlinarith [sq_nonneg (H r - 2 * r * G r)]
  nlinarith

/-- **The majorant of `𝖦`** (`v = r⁻²∫ t²𝖦`, l. 872): if `v' + 2v/r = G` on `[r₀, R]` with
`v(r₀) = 0` and `r₀ > 0`, then `(3/2)∫ v² ≤ ∫ r v G`, hence `∫ v² ≤ (4/9)∫ r²G²`. -/
theorem majorant_bound {v G : ℝ → ℝ} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (hv : ∀ r ∈ Icc r₀ R, HasDerivAt v (G r - 2 * v r / r) r) (hG : ContinuousOn G (Icc r₀ R))
    (hv0 : v r₀ = 0) :
    3 / 2 * ∫ r in r₀..R, v r ^ 2 ≤ ∫ r in r₀..R, r * v r * G r ∧
      ∫ r in r₀..R, v r ^ 2 ≤ 4 / 9 * ∫ r in r₀..R, r ^ 2 * G r ^ 2 := by
  have hvc : ContinuousOn v (Icc r₀ R) := fun r hr => (hv r hr).continuousAt.continuousWithinAt
  have hu : uIcc r₀ R = Icc r₀ R := uIcc_of_le hR
  have iA : IntervalIntegrable (fun r => v r ^ 2) volume r₀ R :=
    (hvc.pow 2).intervalIntegrable_of_Icc hR
  have iB : IntervalIntegrable (fun r => r ^ 2 * G r ^ 2) volume r₀ R :=
    ((continuousOn_id.pow 2).mul (hG.pow 2)).intervalIntegrable_of_Icc hR
  have iC : IntervalIntegrable (fun r => r * v r * G r) volume r₀ R :=
    ((continuousOn_id.mul hvc).mul hG).intervalIntegrable_of_Icc hR
  -- `(r v²/2)' = r v G - (3/2) v²`
  have hF : ∀ r ∈ uIcc r₀ R, HasDerivAt (fun r => r * v r ^ 2 / 2)
      (r * v r * G r - 3 / 2 * v r ^ 2) r := fun r hr => by
    rw [hu] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le hr₀ hr.1).ne'
    have := ((hasDerivAt_id' r).mul ((hv r hr).pow 2)).div_const 2
    convert this using 1; simp only [Pi.pow_apply]; field_simp; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (iC.sub (iA.const_mul _))
  rw [intervalIntegral.integral_sub iC (iA.const_mul _), intervalIntegral.integral_const_mul,
    hv0] at hFTC
  have hRv : 0 ≤ R * v R ^ 2 / 2 :=
    div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
  have h1 : 3 / 2 * ∫ r in r₀..R, v r ^ 2 ≤ ∫ r in r₀..R, r * v r * G r := by
    have : (0:ℝ) * (0:ℝ) ^ 2 / 2 = 0 := by ring
    simp only [mul_zero, zero_pow two_ne_zero, zero_div, sub_zero] at hFTC
    linarith
  refine ⟨h1, ?_⟩
  -- `r v G ≤ (3/4) v² + (1/3) r² G²`
  have hamgm : ∫ r in r₀..R, r * v r * G r ≤
      3 / 4 * (∫ r in r₀..R, v r ^ 2) + 1 / 3 * ∫ r in r₀..R, r ^ 2 * G r ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (iA.const_mul _) (iB.const_mul _)]
    exact intervalIntegral.integral_mono_on hR iC ((iA.const_mul _).add (iB.const_mul _))
      fun r _ => by nlinarith [sq_nonneg (3 * v r - 2 * r * G r)]
  linarith

/-- **The integrating factor for `eq:lum3`.** If `z' + κz = F` on `[r₀, r]` with `κ = K' ≥ 0`, then
`|z(r)| ≤ |z(r₀)| + ∫_{r₀}^r |F|`: this is the scalar form of
`‖z(r)‖ ≤ C(1 + ∫(𝖧 + 𝖶))`. -/
theorem lum3_bound {z F κ K : ℝ → ℝ} {r₀ r : ℝ} (hr : r₀ ≤ r)
    (hz : ∀ t ∈ Icc r₀ r, HasDerivAt z (F t - κ t * z t) t)
    (hK : ∀ t ∈ Icc r₀ r, HasDerivAt K (κ t) t) (hκ : ∀ t ∈ Icc r₀ r, 0 ≤ κ t)
    (hF : ContinuousOn F (Icc r₀ r)) (hκc : ContinuousOn κ (Icc r₀ r)) :
    |z r| ≤ |z r₀| + ∫ t in r₀..r, |F t| := by
  have hu : uIcc r₀ r = Icc r₀ r := uIcc_of_le hr
  have hKc : ContinuousOn K (Icc r₀ r) := fun t ht => (hK t ht).continuousAt.continuousWithinAt
  have hEc : ContinuousOn (fun t => Real.exp (K t)) (Icc r₀ r) := hKc.rexp
  -- `K` is monotone: `K t ≤ K r`
  have hmono : ∀ t ∈ Icc r₀ r, K t ≤ K r := fun t ht => by
    have hsub : Icc t r ⊆ Icc r₀ r := Icc_subset_Icc ht.1 le_rfl
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := K) (f' := κ)
      (fun x hx => hK x (hsub (by rwa [uIcc_of_le ht.2] at hx)))
      ((hκc.mono hsub).intervalIntegrable_of_Icc ht.2)
    have h0 : 0 ≤ ∫ x in t..r, κ x :=
      intervalIntegral.integral_nonneg ht.2 fun x hx => hκ x (hsub hx)
    linarith
  -- `(e^K z)' = e^K F`
  have hΦ : ∀ t ∈ uIcc r₀ r, HasDerivAt (fun t => Real.exp (K t) * z t)
      (Real.exp (K t) * F t) t := fun t ht => by
    rw [hu] at ht
    have := ((hK t ht).exp).mul (hz t ht)
    convert this using 1; ring
  have hint : IntervalIntegrable (fun t => Real.exp (K t) * F t) volume r₀ r :=
    (hEc.mul hF).intervalIntegrable_of_Icc hr
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ hint
  have hFa : IntervalIntegrable (fun t => |F t|) volume r₀ r :=
    hF.abs.intervalIntegrable_of_Icc hr
  have habs : |∫ t in r₀..r, Real.exp (K t) * F t| ≤ Real.exp (K r) * ∫ t in r₀..r, |F t| := by
    calc |∫ t in r₀..r, Real.exp (K t) * F t| ≤ ∫ t in r₀..r, |Real.exp (K t) * F t| :=
          intervalIntegral.abs_integral_le_integral_abs hr
      _ ≤ ∫ t in r₀..r, Real.exp (K r) * |F t| :=
          intervalIntegral.integral_mono_on hr hint.abs (hFa.const_mul _) fun t ht => by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hmono t ht)) (abs_nonneg _)
      _ = Real.exp (K r) * ∫ t in r₀..r, |F t| := intervalIntegral.integral_const_mul _ _
  have h0 : Real.exp (K r₀) ≤ Real.exp (K r) := Real.exp_le_exp.2 (hmono r₀ ⟨le_rfl, hr⟩)
  have hEr : 0 < Real.exp (K r) := Real.exp_pos _
  have key : Real.exp (K r) * |z r| ≤ Real.exp (K r) * (|z r₀| + ∫ t in r₀..r, |F t|) := by
    have e1 : Real.exp (K r) * |z r| = |Real.exp (K r) * z r| := by
      rw [abs_mul, abs_of_pos hEr]
    have e2 : |Real.exp (K r₀) * z r₀| = Real.exp (K r₀) * |z r₀| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h3 : |Real.exp (K r) * z r| ≤ |Real.exp (K r₀) * z r₀| +
        |∫ t in r₀..r, Real.exp (K t) * F t| := by
      rw [hFTC]
      calc |Real.exp (K r) * z r| =
            |Real.exp (K r₀) * z r₀ + (Real.exp (K r) * z r - Real.exp (K r₀) * z r₀)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h4 : Real.exp (K r₀) * |z r₀| ≤ Real.exp (K r) * |z r₀| :=
      mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
    rw [e1]; nlinarith
  exact le_of_mul_le_mul_left key hEr

/-- **The uniformization error is `o(1)` (l. 902).** If `√r 𝖧 → 0`, `‖z‖ = o(√r)` and
`√r 𝖶 → 0`, then `𝖧(‖z‖ + r(𝖧 + 𝖶 + 𝖶²)) → 0`. -/
theorem uniformization_error_tendsto {H z W : ℝ → ℝ}
    (hH : Tendsto (fun r => Real.sqrt r * H r) atTop (𝓝 0))
    (hz : Tendsto (fun r => z r / Real.sqrt r) atTop (𝓝 0))
    (hW : Tendsto (fun r => Real.sqrt r * W r) atTop (𝓝 0)) :
    Tendsto (fun r => H r * (z r + r * (H r + W r + W r ^ 2))) atTop (𝓝 0) := by
  have hd : Tendsto (fun r : ℝ => 1 / Real.sqrt r) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr fun r => ?_
    simp [one_div]
  have hlim := ((hH.mul hz).add (hH.pow 2)).add (hH.mul hW) |>.add
    (((hH.mul (hW.pow 2))).mul hd)
  simp only [mul_zero, zero_pow two_ne_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hs := Real.sq_sqrt hr.le
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have e1 : Real.sqrt r * H r * (z r / Real.sqrt r) = H r * z r := by field_simp
  have e2 : (Real.sqrt r * H r) ^ 2 = r * H r ^ 2 := by rw [mul_pow, hs]
  have e3 : Real.sqrt r * H r * (Real.sqrt r * W r) = r * H r * W r := by
    rw [show Real.sqrt r * H r * (Real.sqrt r * W r) = Real.sqrt r ^ 2 * H r * W r by ring, hs]
  have e4 : Real.sqrt r * H r * (Real.sqrt r * W r) ^ 2 * (1 / Real.sqrt r) =
      r * H r * W r ^ 2 := by
    rw [show Real.sqrt r * H r * (Real.sqrt r * W r) ^ 2 * (1 / Real.sqrt r) =
      Real.sqrt r ^ 2 * H r * W r ^ 2 by field_simp, hs]
  rw [e1, e2, e3, e4]; ring

/-- **Radial reduction of the luminosity-gauge system (`eq:lum1`–`eq:lum3`).** On round sections
(`h = γ`, `S = 0`, `w = 0`, `K_h = 1`) with `j = 0` one has `κ = 0`, and `eq:lum3` reduces to
`z' = r²e`. For a Reissner–Nordström sheet, `p = -(1 - 2m/r + Q²/r²)/r` gives
`z = r²p + r = 2m - Q²/r`, which solves it with the Coulomb energy `e = Q²/r⁴`; hence
`z/2 → m` while the charged correction of `eq:chobs` is `r³e/2 = Q²/(2r) → 0`. -/
theorem lum_radial_RN (m Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r ^ 2 * (-(1 - 2 * m / r + Q ^ 2 / r ^ 2) / r) + r = 2 * m - Q ^ 2 / r ∧
      HasDerivAt (fun r => 2 * m - Q ^ 2 / r) (r ^ 2 * (Q ^ 2 / r ^ 4)) r := by
  refine ⟨by field_simp; ring, ?_⟩
  have := ((hasDerivAt_inv hr).const_mul (Q ^ 2)).const_sub (2 * m)
  convert this using 1
  · funext y; ring
  · field_simp

/-! ## Passing the finite charged inequality to the limit -/

/-- **Limit passage.** If along a filter the observed four-momentum converges and the measured
area radius converges to `a∘ > 0`, the finite inequality `𝓔 ≥ √(|𝐃|² + m_{ν,Q}(a∘)²)` passes to
the limit (continuity of `m_{ν,Q}` in `a∘`). -/
theorem limit_passage {ι : Type*} {l : Filter ι} [l.NeBot] {En : ι → ℝ} {Dv : ι → E3}
    {aCk : ι → ℝ} {Elim aC ν Q : ℝ} {Dlim : E3} (haC : 0 < aC)
    (hE : Tendsto En l (𝓝 Elim)) (hD : Tendsto Dv l (𝓝 Dlim)) (haCk : Tendsto aCk l (𝓝 aC))
    (hfin : ∀ᶠ k in l, Real.sqrt (‖Dv k‖ ^ 2 + mCharged ν Q (aCk k) ^ 2) ≤ En k) :
    Real.sqrt (‖Dlim‖ ^ 2 + mCharged ν Q aC ^ 2) ≤ Elim := by
  have hm : Tendsto (fun k => mCharged ν Q (aCk k)) l (𝓝 (mCharged ν Q aC)) :=
    (continuousAt_mCharged haC).tendsto.comp haCk
  have hlhs : Tendsto (fun k => Real.sqrt (‖Dv k‖ ^ 2 + mCharged ν Q (aCk k) ^ 2)) l
      (𝓝 (Real.sqrt (‖Dlim‖ ^ 2 + mCharged ν Q aC ^ 2))) :=
    ((hD.norm.pow 2).add (hm.pow 2)).sqrt
  exact le_of_tendsto_of_tendsto hlhs hE hfin

/-- An asymptotically flat end in the luminosity foliation (`thm:bondi` with `thm:charge`):
the uncharged observation `(𝓔, 𝐃)(S_r)` converges (`eq:limit`), the charged correction of
`eq:chobs` is bounded by `C r³‖e‖_{L¹}` (from `P² + B_M² ≤ e` and the uniformization estimate),
`r²‖e‖_{L¹}` is integrable (part of `eq:integrable`), and the finite charged inequality holds on
every cut `S_r`. The Bondi problem has `ν = 0`. -/
structure BondiEnd where
  aC : ℝ
  Q : ℝ
  ν : ℝ
  Cc : ℝ
  R₀ : ℝ
  Elim : ℝ
  Dlim : E3
  En : ℝ → ℝ
  Ech : ℝ → ℝ
  Dv : ℝ → E3
  Dch : ℝ → E3
  aCr : ℝ → ℝ
  eL1 : ℝ → ℝ
  haC : 0 < aC
  hR₀ : 0 < R₀
  heL : ∀ r, R₀ ≤ r → 0 ≤ eL1 r
  int_e : IntegrableOn (fun r => r ^ 2 * eL1 r) (Ici R₀)
  limE : Tendsto En atTop (𝓝 Elim)
  limD : Tendsto Dv atTop (𝓝 Dlim)
  limaC : Tendsto aCr atTop (𝓝 aC)
  corrE : ∀ r, R₀ ≤ r → |Ech r - En r| ≤ Cc * (r ^ 3 * eL1 r)
  corrD : ∀ r, R₀ ≤ r → ‖Dch r - Dv r‖ ≤ Cc * (r ^ 3 * eL1 r)
  finite : ∀ r, R₀ ≤ r → Real.sqrt (‖Dch r‖ ^ 2 + mCharged ν Q (aCr r) ^ 2) ≤ Ech r

/-- **The charged Bondi bound (`thm:bondi` with `thm:charge`)**:
`E_B ≥ √(|𝐃_B|² + m_{ν,Q}(a∘)²)`, by passing to the limit along the subsequence on which
`r³‖e‖_{L¹} → 0`. -/
theorem BondiEnd.charged_bound (X : BondiEnd) :
    Real.sqrt (‖X.Dlim‖ ^ 2 + mCharged X.ν X.Q X.aC ^ 2) ≤ X.Elim := by
  obtain ⟨r, hr0, hr, hcube⟩ := exists_seq_cube_tendsto_zero X.hR₀ X.heL X.int_e
  have hc : Tendsto (fun k => X.Cc * (r k ^ 3 * X.eL1 (r k))) atTop (𝓝 0) := by
    simpa using hcube.const_mul X.Cc
  have hE : Tendsto (fun k => X.Ech (r k)) atTop (𝓝 X.Elim) := by
    have h1 : Tendsto (fun k => X.Ech (r k) - X.En (r k)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact X.corrE _ (hr0 k)) hc
    simpa using h1.add (X.limE.comp hr)
  have hD : Tendsto (fun k => X.Dch (r k)) atTop (𝓝 X.Dlim) := by
    have h1 : Tendsto (fun k => X.Dch (r k) - X.Dv (r k)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => X.corrD _ (hr0 k)) hc
    simpa using h1.add (X.limD.comp hr)
  exact limit_passage X.haC hE hD (X.limaC.comp hr) (Eventually.of_forall fun k => X.finite _ (hr0 k))

/-- **`BondiEnd` is inhabited by the radial Reissner–Nordström end** in the luminosity gauge
(`lum_radial_RN`): `𝓔(S_r) = m - Q²/(2r)`, `𝓔_ch(S_r) = m`, `‖e‖_{L¹} = Q²/r⁴`, with the
threshold mass `m = m_{0,Q}(a∘)`, for every `a∘ > 0` and `Q`. -/
theorem exists_bondiEnd_radialRN {aC Q : ℝ} (haC : 0 < aC) :
    ∃ X : BondiEnd, X.aC = aC ∧ X.Q = Q ∧ X.ν = 0 ∧ X.Elim = mCharged 0 Q aC ∧
      ∀ r, X.R₀ ≤ r → X.Ech r - X.En r = Q ^ 2 / (2 * r) := by
  set m := mCharged 0 Q aC
  have hm : 0 < m := mCharged_pos haC le_rfl
  have hint : IntegrableOn (fun r : ℝ => r ^ 2 * (Q ^ 2 / r ^ 4)) (Ici 1) := by
    have h := (NullPenrose.Schwarzschild.integral_Ioi_inv_pow 0 one_pos).1.const_mul (Q ^ 2)
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine IntegrableOn.congr_fun h (fun r (hr : 1 < r) => ?_) measurableSet_Ioi
    have : r ≠ 0 := by linarith
    field_simp
  refine ⟨{
      aC := aC, Q := Q, ν := 0, Cc := 1 / 2, R₀ := 1, Elim := m, Dlim := 0,
      En := fun r => m - Q ^ 2 / (2 * r), Ech := fun _ => m, Dv := fun _ => 0,
      Dch := fun _ => 0, aCr := fun _ => aC, eL1 := fun r => Q ^ 2 / r ^ 4,
      haC := haC, hR₀ := one_pos, heL := fun r _ => by positivity, int_e := hint,
      limE := by
        have : Tendsto (fun r : ℝ => Q ^ 2 / (2 * r)) atTop (𝓝 0) := by
          have := (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop
            (show (0:ℝ) < 2 by norm_num))).const_mul (Q ^ 2)
          simpa [Function.comp, div_eq_mul_inv] using this
        simpa using (tendsto_const_nhds (x := m)).sub this,
      limD := tendsto_const_nhds, limaC := tendsto_const_nhds,
      corrE := fun r hr => by
        have hr0 : 0 < r := by linarith
        rw [show m - (m - Q ^ 2 / (2 * r)) = Q ^ 2 / (2 * r) by ring,
          abs_of_nonneg (by positivity)]
        apply le_of_eq; field_simp,
      corrD := fun r hr => by
        simp only [sub_self, norm_zero]; have : 0 < r := by linarith
        positivity,
      finite := fun r _ => by
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add]
        rw [Real.sqrt_sq hm.le] }, rfl, rfl, rfl, rfl, fun r hr => by simp⟩

/-- A cut family `S_z` approaching a constant-time cut of the conformal boundary (`thm:ads`):
the observation converges as `z ↓ 0` (`eq:boundary`), the charged correction is `O(z)` (a Maxwell
field smooth in the compactification has `P, B_M = O(z²)` on the aligned cuts), and the finite
charged inequality holds on every cut. -/
structure AdSEnd where
  aC : ℝ
  Q : ℝ
  ν : ℝ
  Cc : ℝ
  Elim : ℝ
  Dlim : E3
  En : ℝ → ℝ
  Ech : ℝ → ℝ
  Dv : ℝ → E3
  Dch : ℝ → E3
  aCz : ℝ → ℝ
  haC : 0 < aC
  hν : 0 < ν
  limE : Tendsto En (𝓝[>] 0) (𝓝 Elim)
  limD : Tendsto Dv (𝓝[>] 0) (𝓝 Dlim)
  limaC : Tendsto aCz (𝓝[>] 0) (𝓝 aC)
  corrE : ∀ z, 0 < z → |Ech z - En z| ≤ Cc * z
  corrD : ∀ z, 0 < z → ‖Dch z - Dv z‖ ≤ Cc * z
  finite : ∀ z, 0 < z → Real.sqrt (‖Dch z‖ ^ 2 + mCharged ν Q (aCz z) ^ 2) ≤ Ech z

/-- **The charged anti-de Sitter bound (`thm:ads` with `thm:charge`)**: the limiting boundary
charge satisfies `𝓔 ≥ √(|𝐃|² + m_{ν,Q}(a∘)²)`. -/
theorem AdSEnd.charged_bound (X : AdSEnd) :
    Real.sqrt (‖X.Dlim‖ ^ 2 + mCharged X.ν X.Q X.aC ^ 2) ≤ X.Elim := by
  have hc : Tendsto (fun z : ℝ => X.Cc * z) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ => X.Cc * z) (𝓝 0) (𝓝 (X.Cc * 0)) :=
      (continuous_const.mul continuous_id).tendsto (0:ℝ)
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hE : Tendsto X.Ech (𝓝[>] 0) (𝓝 X.Elim) := by
    have h1 : Tendsto (fun z => X.Ech z - X.En z) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hc
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      rw [Real.norm_eq_abs]; exact X.corrE z hz
    simpa using h1.add X.limE
  have hD : Tendsto X.Dch (𝓝[>] 0) (𝓝 X.Dlim) := by
    have h1 : Tendsto (fun z => X.Dch z - X.Dv z) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hc
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      exact X.corrD z hz
    simpa using h1.add X.limD
  refine limit_passage X.haC hE hD X.limaC ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  exact X.finite z hz

/-- **`AdSEnd` is inhabited**: a cut family with charged correction exactly `z`, for every
`a∘ > 0`, `ν > 0` and `Q`. -/
theorem exists_adSEnd {aC ν Q : ℝ} (haC : 0 < aC) (hν : 0 < ν) :
    ∃ X : AdSEnd, X.aC = aC ∧ X.ν = ν ∧ X.Q = Q ∧ ∀ z, X.Ech z - X.En z = z := by
  set m := mCharged ν Q aC
  have hm : 0 < m := mCharged_pos haC hν.le
  refine ⟨{
      aC := aC, Q := Q, ν := ν, Cc := 1, Elim := m, Dlim := 0, En := fun _ => m,
      Ech := fun z => m + z, Dv := fun _ => 0, Dch := fun _ => 0, aCz := fun _ => aC,
      haC := haC, hν := hν, limE := tendsto_const_nhds, limD := tendsto_const_nhds,
      limaC := tendsto_const_nhds,
      corrE := fun z hz => by simp [abs_of_pos hz],
      corrD := fun z hz => by simp; exact hz.le,
      finite := fun z hz => by
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add]
        rw [Real.sqrt_sq hm.le]; linarith }, rfl, rfl, rfl,
    fun z => by simp⟩

/-! ## `thm:equal`: the rows of a tilted Schwarzschild / Reissner–Nordström sheet -/

section Rows

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **First row of `eq:Schrows`**: `E₁ = g(e¹ - I_d H₁)` with `g'' = λg` and `(I_d)' = -1/g²`
has `E₁' = g'(e¹ - I_d H₁) + g⁻¹H₁` and `E₁'' = λE₁`. -/
theorem row1_jacobi (e₁ H₁ : V) {g g' Id : ℝ → ℝ} {lam s : ℝ}
    (hg : HasDerivAt g (g' s) s) (hg' : HasDerivAt g' (lam * g s) s)
    (hId : HasDerivAt Id (-1 / g s ^ 2) s) (hg0 : g s ≠ 0) :
    HasDerivAt (fun t => g t • (e₁ - Id t • H₁)) (g' s • (e₁ - Id s • H₁) + (1 / g s) • H₁) s ∧
      HasDerivAt (fun t => g' t • (e₁ - Id t • H₁) + (1 / g t) • H₁)
        (lam • (g s • (e₁ - Id s • H₁))) s := by
  have hrow : HasDerivAt (fun t => e₁ - Id t • H₁) (-((-1 / g s ^ 2) • H₁)) s :=
    (hId.smul_const H₁).const_sub e₁
  constructor
  · have := hg.smul hrow
    convert this using 1
    match_scalars
    all_goals field_simp
    ring
  · have h1 := hg'.smul hrow
    have h2 := (hg.inv hg0).smul_const H₁
    have := h1.add h2
    convert this using 1
    · funext t; simp [one_div]
    · match_scalars
      all_goals field_simp
      ring

/-- **Second row of `eq:Schrows`**: `E₂ = R(cos I e² - (sin I/d) H₂)` with `I' = -d/R²` and
`R''/R - d²/R⁴ = -μ` has `E₂' = R'(cos I e² - (sin I/d)H₂) + R⁻¹(d sin I e² + cos I H₂)` and
`E₂'' = -μE₂`; on a Reissner–Nordström ray `μ = λ + 2C₀²` (`rn_row2_coefficient`). -/
theorem row2_jacobi (e₂ H₂ : V) {R R' I : ℝ → ℝ} {d μ s : ℝ} (hd : d ≠ 0)
    (hR : HasDerivAt R (R' s) s) (hR' : HasDerivAt R' (R s * (d ^ 2 / R s ^ 4 - μ)) s)
    (hI : HasDerivAt I (-d / R s ^ 2) s) (hR0 : R s ≠ 0) :
    HasDerivAt (fun t => R t • (Real.cos (I t) • e₂ - (Real.sin (I t) / d) • H₂))
        (R' s • (Real.cos (I s) • e₂ - (Real.sin (I s) / d) • H₂) +
          (1 / R s) • ((d * Real.sin (I s)) • e₂ + Real.cos (I s) • H₂)) s ∧
      HasDerivAt (fun t => R' t • (Real.cos (I t) • e₂ - (Real.sin (I t) / d) • H₂) +
          (1 / R t) • ((d * Real.sin (I t)) • e₂ + Real.cos (I t) • H₂))
        (-μ • (R s • (Real.cos (I s) • e₂ - (Real.sin (I s) / d) • H₂))) s := by
  have hc := hI.cos
  have hsn := hI.sin
  have hrow : HasDerivAt (fun t => Real.cos (I t) • e₂ - (Real.sin (I t) / d) • H₂)
      ((-Real.sin (I s) * (-d / R s ^ 2)) • e₂ -
        ((Real.cos (I s) * (-d / R s ^ 2)) / d) • H₂) s :=
    (hc.smul_const e₂).sub ((hsn.div_const d).smul_const H₂)
  constructor
  · have := hR.smul hrow
    convert this using 1
    match_scalars <;> field_simp <;> ring
  · have h1 := hR'.smul hrow
    have hrow2 : HasDerivAt (fun t => (d * Real.sin (I t)) • e₂ + Real.cos (I t) • H₂)
        ((d * (Real.cos (I s) * (-d / R s ^ 2))) • e₂ +
          (-Real.sin (I s) * (-d / R s ^ 2)) • H₂) s :=
      ((hsn.const_mul d).smul_const e₂).add (hc.smul_const H₂)
    have h2 := ((hR.inv hR0).congr_deriv rfl).smul hrow2
    have := h1.add h2
    convert this using 1
    · funext t; simp [one_div]
    · simp only [Pi.inv_apply]
      match_scalars <;> field_simp <;> ring

end Rows

/-- **The row coefficient on Reissner–Nordström rays.** With `R'' = D' = -(d²/2)(k/R - 2f/R³)`
(`k = f_R/R`), `R''/R - d²/R⁴ = -(λ + 2C₀²)`, so the second row solves
`E₂'' + (λ + 2C₀²)E₂ = 0` (`row2_jacobi`); at `q = 0` this is the Schwarzschild `F₂'' = -λF₂`. -/
theorem rn_row2_coefficient (a q d : ℝ) {R : ℝ} (hR : R ≠ 0) (ha : a ≠ 0) :
    (-(d ^ 2 / 2) * (kQ a q R / R - 2 * fQ a q R / R ^ 3)) / R - d ^ 2 / R ^ 4 =
      -(lamQ a q d R + 2 * C0 q d R ^ 2) := by
  unfold kQ fQR fQ lamQ C0 aQ; field_simp; ring

/-- **`eq:id1` on Reissner–Nordström rays**: `g = RD` has `g'' = 3DD' + R D'' = λg`, where
`D'' = (∂_R D')D`; the algebraic core is `3D' + R ∂_R D' = λR`. -/
theorem rn_g_jacobi (a q d : ℝ) {R : ℝ} (hR : R ≠ 0) :
    3 * (-(d ^ 2 / 2) * (kQ a q R / R - 2 * fQ a q R / R ^ 3)) +
        R * (-(d ^ 2 / 2) * ((-3 * aQ a q / R ^ 4 + 8 * q ^ 2 / R ^ 5) / R - kQ a q R / R ^ 2 -
          2 * fQR a q R / R ^ 3 + 6 * fQ a q R / R ^ 4)) =
      lamQ a q d R * R := by
  unfold kQ fQR fQ lamQ; field_simp; ring

/-- **Witness for the row theorems**: a straight ray in flat space (`g = R = t`, `g'' = 0`,
`I_d = 1/t`, `I = d/t`, `μ = d²/t⁴`) satisfies every hypothesis of `row1_jacobi` and
`row2_jacobi` at each `t > 0`. -/
theorem rows_witness {d t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => x) 1 t ∧ HasDerivAt (fun _ : ℝ => (1:ℝ)) (0 * t) t ∧
      HasDerivAt (fun x : ℝ => 1 / x) (-1 / t ^ 2) t ∧
      HasDerivAt (fun _ : ℝ => (1:ℝ)) (t * (d ^ 2 / t ^ 4 - d ^ 2 / t ^ 4)) t ∧
      HasDerivAt (fun x : ℝ => d / x) (-d / t ^ 2) t := by
  have ht0 : t ≠ 0 := ht.ne'
  refine ⟨hasDerivAt_id' t, ?_, ?_, ?_, ?_⟩
  · simpa using hasDerivAt_const t (1:ℝ)
  · have := (hasDerivAt_inv ht0).const_mul (1:ℝ)
    convert this using 1
    · funext x; simp [one_div]
    · field_simp
  · simpa using hasDerivAt_const t (1:ℝ)
  · have := (hasDerivAt_inv ht0).const_mul d
    convert this using 1
    · funext x; simp [div_eq_mul_inv]
    · field_simp

end

end NullPenrose.BondiAdS
