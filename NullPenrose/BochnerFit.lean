module

public import NullPenrose.Schwarzschild

/-!
# The a priori half of `thm:fit`

* The sphere Bochner maximum estimate `eq:boch`: universal bounds `d ≤ 3 M_E`,
  `|F| + |C| ≤ 3 M_E`, independent of `a` and `Δ_c`.
* Markov's inequality on half the sky, the quadratic intercept bound and the photon-sphere
  divergence `eq:crit3` combine into the **a priori confinement theorem**: every homotopy fixed
  point satisfies `ū ≤ a ≤ a_max(ū, M_E)` and `Δ_c ≥ Δ_min(ū, M_E, κ) > 0` on the whole sky.
* The round seed at `t = 0`: `d = 0` forces `a = ū`, `T⁺ = 1`, `ζ = 0` and `𝒮 = 0`.

The Bochner identity at a maximum of `|b|` on the sphere (a classical Weitzenböck computation
on `S²`, not in Mathlib) enters as the explicit hypothesis structure `BochnerMax`.
-/

@[expose] public section

namespace NullPenrose.BochnerFit

noncomputable section

open Real MeasureTheory Set Filter
open NullPenrose.Schwarzschild

/-! ## The Bochner maximum estimate -/

/-- Sphere input: the Bochner identity `½Δ|b|² = d² + F² + C² + d(n_xF - m_xC) + CF_ϑ - FC_ϑ`
evaluated at a maximum of `d = |b|` (where `½Δ|b|² ≤ 0`), together with the source-derivative
bounds `|n_xF| + |m_xC| + |F_ϑ| + |C_ϑ| ≤ M_E`. -/
structure BochnerMax (d F C nF mC Fθ Cθ ME : ℝ) : Prop where
  hd : 0 ≤ d
  boch : d ^ 2 + F ^ 2 + C ^ 2 + d * (nF - mC) + C * Fθ - F * Cθ ≤ 0
  hM : |nF| + |mC| + |Fθ| + |Cθ| ≤ ME

/-- `eq:boch` ⟹ `d + |F| + |C| ≤ 3 M_E`, a universal bound independent of `a` and `Δ_c`. -/
theorem bochner_max {d F C nF mC Fθ Cθ ME : ℝ} (h : BochnerMax d F C nF mC Fθ Cθ ME) :
    d + |F| + |C| ≤ 3 * ME := by
  obtain ⟨hd, hb, hM⟩ := h
  set X := d + |F| + |C| with hX
  have hX0 : 0 ≤ X := by positivity
  have hME : 0 ≤ ME := le_trans (by positivity) hM
  have h1 : -(d * (nF - mC)) ≤ d * (|nF| + |mC|) := by
    have : |d * (nF - mC)| ≤ d * (|nF| + |mC|) := by
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) hd
    linarith [neg_abs_le (d * (nF - mC))]
  have h2 : -(C * Fθ) ≤ |C| * |Fθ| := by
    rw [← abs_mul]; exact neg_le_abs _
  have h3 : F * Cθ ≤ |F| * |Cθ| := by
    rw [← abs_mul]; exact le_abs_self _
  have hF2 : F ^ 2 = |F| ^ 2 := (sq_abs F).symm
  have hC2 : C ^ 2 = |C| ^ 2 := (sq_abs C).symm
  have hsum : d ^ 2 + |F| ^ 2 + |C| ^ 2 ≤ X * ME := by
    have e1 : d * (|nF| + |mC|) ≤ X * (|nF| + |mC|) :=
      mul_le_mul_of_nonneg_right (by rw [hX]; linarith [abs_nonneg F, abs_nonneg C])
        (by positivity)
    have e2 : |C| * |Fθ| ≤ X * |Fθ| :=
      mul_le_mul_of_nonneg_right (by rw [hX]; linarith [abs_nonneg F]) (abs_nonneg _)
    have e3 : |F| * |Cθ| ≤ X * |Cθ| :=
      mul_le_mul_of_nonneg_right (by rw [hX]; linarith [abs_nonneg C]) (abs_nonneg _)
    have : X * (|nF| + |mC|) + X * |Fθ| + X * |Cθ| ≤ X * ME := by
      rw [← mul_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hX0
    nlinarith
  have hcs : X ^ 2 ≤ 3 * (d ^ 2 + |F| ^ 2 + |C| ^ 2) := by
    rw [hX]
    nlinarith [sq_nonneg (d - |F|), sq_nonneg (d - |C|), sq_nonneg (|F| - |C|)]
  have : X ^ 2 ≤ X * (3 * ME) := by nlinarith
  rcases hX0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_left (by nlinarith) hpos
  · rw [← hzero]; linarith

theorem bochner_d_le {d F C nF mC Fθ Cθ ME : ℝ} (h : BochnerMax d F C nF mC Fθ Cθ ME) :
    d ≤ 3 * ME := by
  have := bochner_max h; linarith [abs_nonneg F, abs_nonneg C]

theorem bochner_FC_le {d F C nF mC Fθ Cθ ME : ℝ} (h : BochnerMax d F C nF mC Fθ Cθ ME) :
    |F| + |C| ≤ 3 * ME := by
  have := bochner_max h; linarith [h.hd]

/-! ## Homotopy fixed points and the a priori confinement -/

/-- The data of a homotopy fixed point of `eq:map` with Bochner data at the maximum of the
impact. `κ` bounds the coframe moment `|𝒯⁺ - 1|/L - 1/L` (`eq:crit2` applied to
`|E_t - s Id| ≤ C_E`; it is of size `a + C_E`). -/
structure FitData (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) where
  a : ℝ
  ubar : ℝ
  ME : ℝ
  κ : ℝ
  d : Ω → ℝ
  ζ : ℂ
  Tplus : Ω → ℂ
  dmax : ℝ
  F : ℝ
  C : ℝ
  nF : ℝ
  mC : ℝ
  Fθ : ℝ
  Cθ : ℝ
  mkm : ℝ
  err : ℝ
  /-- every sky direction is strictly subcritical -/
  sub : ∀ ω, Subcrit a (d ω)
  hu : 0 < ubar
  hκ : 0 ≤ κ
  meas_c : Measurable fun ω => intercept a (d ω)
  int_c : Integrable (fun ω => intercept a (d ω)) P
  int_invL : Integrable (fun ω => 1 / Lker a (d ω)) P
  int_T : Integrable (fun ω => (Tplus ω - 1) / (Lker a (d ω) : ℂ)) P
  /-- `eq:fit`, first equation: `⟨c⟩ = ū` -/
  fit : ∫ ω, intercept a (d ω) ∂P = ubar
  /-- `eq:homotopy`: `P_* ζ = ⟨(𝒯⁺ - 1)/L⟩` with `P_* = ⟨1/L⟩` -/
  homotopy : ((∫ ω, 1 / Lker a (d ω) ∂P : ℝ) : ℂ) * ζ =
    ∫ ω, (Tplus ω - 1) / (Lker a (d ω) : ℂ) ∂P
  /-- coframe moment bound (`eq:crit2`) -/
  kernel_moment : ∀ ω, ‖(Tplus ω - 1) / (Lker a (d ω) : ℂ)‖ ≤ 1 / Lker a (d ω) + κ
  /-- the maximum of the impact over the sky -/
  hmax : ∀ ω, d ω ≤ dmax
  sub_max : Subcrit a dmax
  /-- the Bochner identity at the maximum -/
  bochner : BochnerMax dmax F C nF mC Fθ Cθ ME
  /-- the trace source at the maximum: `F = 2(1 + Re ζ)/L - ∫(k+K)s ds/L + O(C_E)` -/
  trace : F = 2 * (1 + ζ.re) / Lker a dmax - (momentK a dmax + mkm) + err
  hmk : 0 ≤ mkm
  herr : |err| ≤ ME

/-- The upper scale `a_max(ū, M_E)`. -/
def amax (ubar ME : ℝ) : ℝ := max (3 * ME) (ubar + 18 * ME ^ 2 / ubar)

/-- The bound on the fitting constant `ζ`. -/
def Zbound (ubar κ : ℝ) : ℝ := 1 + 2 * Real.exp 9 * κ / ubar

/-- The uniform subcritical gap `Δ_min(ū, M_E, κ)`. -/
def Δmin (ubar ME κ : ℝ) : ℝ :=
  min (1 / 1000) (Real.exp (-(3 * (1 + Zbound ubar κ) + 128 * ME / ubar)))

lemma Δmin_pos (ubar ME κ : ℝ) : 0 < Δmin ubar ME κ :=
  lt_min (by norm_num) (Real.exp_pos _)

/-! ## Half the sky and the lower bound on `P_* = ⟨1/L⟩`

These only use `⟨c⟩ = ū` and subcriticality, not the remaining fields of `FitData`. -/

/-- On a direction with delay ratio below two the impact is uniformly subcritical:
`Δ_c > e^{-6}`. -/
lemma good_Δ_of {a d : ℝ} (h : Subcrit a d) (hω : (a - intercept a d) / a < 2) :
    Real.exp (-6) < Δc a d := by
  have h1 := h.delay_ratio_log
  have hΔ := h.Δpos
  have hlog : Real.log (1 / Δc a d) < 6 := by linarith
  rw [one_div, Real.log_inv] at hlog
  have : -6 < Real.log (Δc a d) := by linarith
  calc Real.exp (-6) < Real.exp (Real.log (Δc a d)) := Real.exp_lt_exp.2 this
    _ = Δc a d := Real.exp_log hΔ

/-- On a direction with delay ratio below two, `1/L ≥ e^{-9} a`. -/
lemma good_invL_of {a d : ℝ} (h : Subcrit a d) (hω : (a - intercept a d) / a < 2) :
    Real.exp (-9) * a ≤ 1 / Lker a d := by
  have ha := h.ha
  have hΔ := good_Δ_of h hω
  have hL := h.Lker_le
  have hLp := h.Lker_pos
  have hs : Real.exp (-3) < Real.sqrt (Δc a d) := by
    rw [show Real.exp (-3) = Real.sqrt (Real.exp (-6)) by
      rw [show (-6:ℝ) = (-3) + (-3) by norm_num, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le]]
    exact Real.sqrt_lt_sqrt (Real.exp_pos _).le hΔ
  have hs3 : Real.exp (-9) < Real.sqrt (Δc a d) ^ 3 := by
    have : Real.exp (-9) = Real.exp (-3) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ hs (Real.exp_pos _).le (by norm_num)
  have hL' : Lker a d ≤ 1 / (Real.exp (-9) * a) :=
    le_trans hL (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hs3.le ha.le))
  rw [le_div_iff₀ hLp]
  rw [le_div_iff₀ (by positivity)] at hL'
  linarith

section SkyFit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a ubar : ℝ}
  {d : Ω → ℝ}

/-- The delay ratio `(a-c)/a` has sky mean `1 - ū/a`. -/
lemma delay_mean_of_fit (ha : 0 < a) (int_c : Integrable (fun ω => intercept a (d ω)) P)
    (fit : ∫ ω, intercept a (d ω) ∂P = ubar) :
    ∫ ω, (a - intercept a (d ω)) / a ∂P = 1 - ubar / a := by
  rw [integral_div, integral_sub (integrable_const _) int_c, fit]
  simp; field_simp

/-- Markov on the sky: the directions with delay ratio below two carry at least half the
mass. -/
theorem half_sky_of_fit (sub : ∀ ω, Subcrit a (d ω)) (hu : 0 < ubar)
    (meas_c : Measurable fun ω => intercept a (d ω))
    (int_c : Integrable (fun ω => intercept a (d ω)) P)
    (fit : ∫ ω, intercept a (d ω) ∂P = ubar) :
    1 / 2 ≤ P.real {ω | (a - intercept a (d ω)) / a < 2} := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have ha := (sub ω₀).ha
  set φ := fun ω => (a - intercept a (d ω)) / a
  have hφ0 : 0 ≤ᵐ[P] φ := Eventually.of_forall (fun ω => by
    have := (sub ω).intercept_le
    exact div_nonneg (by linarith) ha.le)
  have hφi : Integrable φ P := ((integrable_const _).sub int_c).div_const _
  have hmark := mul_meas_ge_le_integral_of_nonneg hφ0 hφi 2
  have hmean : ∫ ω, φ ω ∂P ≤ 1 := by
    rw [delay_mean_of_fit ha int_c fit]; have : 0 < ubar / a := by positivity
    linarith
  have hmeas : MeasurableSet {ω | 2 ≤ φ ω} :=
    measurableSet_le measurable_const ((meas_c.const_sub _).div_const _)
  have hcompl : {ω | φ ω < 2} = {ω | 2 ≤ φ ω}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub hmeas]
  linarith

/-- `P_* = ⟨1/L⟩ ≥ e^{-9} a / 2`, from `⟨c⟩ = ū` alone. -/
theorem pstar_ge_of_fit (sub : ∀ ω, Subcrit a (d ω)) (hu : 0 < ubar)
    (meas_c : Measurable fun ω => intercept a (d ω))
    (int_c : Integrable (fun ω => intercept a (d ω)) P)
    (int_invL : Integrable (fun ω => 1 / Lker a (d ω)) P)
    (fit : ∫ ω, intercept a (d ω) ∂P = ubar) :
    Real.exp (-9) * a / 2 ≤ ∫ ω, 1 / Lker a (d ω) ∂P := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have ha := (sub ω₀).ha
  set G := {ω | (a - intercept a (d ω)) / a < 2}
  have hGm : MeasurableSet G :=
    measurableSet_lt ((meas_c.const_sub _).div_const _) measurable_const
  have hhalf := half_sky_of_fit sub hu meas_c int_c fit
  have h1 : Real.exp (-9) * a * P.real G ≤ ∫ ω in G, 1 / Lker a (d ω) ∂P :=
    setIntegral_ge_of_const_le_real hGm (measure_ne_top _ _)
      (fun ω hω => good_invL_of (sub ω) hω) int_invL.integrableOn
  have h2 : ∫ ω in G, 1 / Lker a (d ω) ∂P ≤ ∫ ω, 1 / Lker a (d ω) ∂P :=
    setIntegral_le_integral int_invL (Eventually.of_forall (fun ω => by
      have := (sub ω).Lker_pos; positivity))
  have h3 : Real.exp (-9) * a / 2 ≤ Real.exp (-9) * a * P.real G := by
    have : 0 < Real.exp (-9) * a := by positivity
    nlinarith
  linarith

end SkyFit

namespace FitData

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (X : FitData Ω P)

omit [IsProbabilityMeasure P] in
lemma ha : 0 < X.a := (X.sub_max).ha

/-- `a ≥ ū`, since `c ≤ a` on every ray. -/
theorem ubar_le_a : X.ubar ≤ X.a := by
  rw [← X.fit]
  have : ∫ ω, intercept X.a (X.d ω) ∂P ≤ ∫ _ω, X.a ∂P :=
    integral_mono X.int_c (integrable_const _) (fun ω => (X.sub ω).intercept_le)
  simpa using this

/-- The delay ratio `(a-c)/a` has sky mean `1 - ū/a ≤ 1`. -/
lemma delay_mean : ∫ ω, (X.a - intercept X.a (X.d ω)) / X.a ∂P = 1 - X.ubar / X.a :=
  delay_mean_of_fit X.ha X.int_c X.fit

/-- Markov on the sky: the directions with delay ratio below two carry at least half the
mass. -/
theorem half_sky : 1 / 2 ≤ P.real {ω | (X.a - intercept X.a (X.d ω)) / X.a < 2} :=
  half_sky_of_fit X.sub X.hu X.meas_c X.int_c X.fit

omit [IsProbabilityMeasure P] in
/-- On the good half of the sky the impact is uniformly subcritical: `Δ_c > e^{-6}`. -/
lemma good_Δ {ω : Ω} (hω : (X.a - intercept X.a (X.d ω)) / X.a < 2) :
    Real.exp (-6) < Δc X.a (X.d ω) :=
  good_Δ_of (X.sub ω) hω

omit [IsProbabilityMeasure P] in
/-- On the good half of the sky `1/L ≥ e^{-9} a`. -/
lemma good_invL {ω : Ω} (hω : (X.a - intercept X.a (X.d ω)) / X.a < 2) :
    Real.exp (-9) * X.a ≤ 1 / Lker X.a (X.d ω) :=
  good_invL_of (X.sub ω) hω

/-- `P_* = ⟨1/L⟩ ≥ e^{-9} a / 2`. -/
theorem Pstar_ge : Real.exp (-9) * X.a / 2 ≤ ∫ ω, 1 / Lker X.a (X.d ω) ∂P :=
  pstar_ge_of_fit X.sub X.hu X.meas_c X.int_c X.int_invL X.fit

/-- `|ζ| ≤ 1 + κ/P_* ≤ 1 + 2e⁹κ/ū`. -/
theorem zeta_le : ‖X.ζ‖ ≤ Zbound X.ubar X.κ := by
  have ha := X.ha
  have hu := X.hu
  have hP := X.Pstar_ge
  set Ps := ∫ ω, 1 / Lker X.a (X.d ω) ∂P
  have hPs : 0 < Ps := lt_of_lt_of_le (by positivity) hP
  have hn : Ps * ‖X.ζ‖ ≤ Ps + X.κ := by
    have h1 : ‖((Ps : ℝ) : ℂ) * X.ζ‖ = Ps * ‖X.ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hPs.le]
    rw [← h1, X.homotopy]
    calc ‖∫ ω, (X.Tplus ω - 1) / (Lker X.a (X.d ω) : ℂ) ∂P‖
        ≤ ∫ ω, ‖(X.Tplus ω - 1) / (Lker X.a (X.d ω) : ℂ)‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (1 / Lker X.a (X.d ω) + X.κ) ∂P :=
          integral_mono X.int_T.norm (X.int_invL.add (integrable_const _)) X.kernel_moment
      _ = Ps + X.κ := by
          rw [integral_add X.int_invL (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
  have hz : ‖X.ζ‖ ≤ 1 + X.κ / Ps := by
    have : ‖X.ζ‖ ≤ (Ps + X.κ) / Ps := by rw [le_div_iff₀ hPs]; linarith
    calc ‖X.ζ‖ ≤ (Ps + X.κ) / Ps := this
      _ = 1 + X.κ / Ps := by field_simp
  have hk : X.κ / Ps ≤ 2 * Real.exp 9 * X.κ / X.ubar := by
    have hκ := X.hκ
    have hua := X.ubar_le_a
    rw [div_le_div_iff₀ hPs hu]
    have hexp : Real.exp 9 * Real.exp (-9) = 1 := by rw [← Real.exp_add]; simp
    have : X.ubar ≤ 2 * Real.exp 9 * Ps := by
      have : X.a ≤ 2 * Real.exp 9 * Ps := by
        have := mul_le_mul_of_nonneg_left hP (by positivity : (0:ℝ) ≤ 2 * Real.exp 9)
        nlinarith
      linarith
    nlinarith
  unfold Zbound; linarith

/-- The upper scale bound: `a ≤ a_max(ū, M_E)`. -/
theorem a_le_amax : X.a ≤ amax X.ubar X.ME := by
  have ha := X.ha
  have hu := X.hu
  have hd := bochner_d_le X.bochner
  have hME : 0 ≤ X.ME := le_trans X.bochner.hd hd |> fun h => by linarith
  unfold amax
  by_cases hda : X.dmax ≤ X.a
  · apply le_max_of_le_right
    have hpt : ∀ ω, X.a - intercept X.a (X.d ω) ≤ 18 * X.ME ^ 2 / X.a := fun ω => by
      have hdo := X.hmax ω
      have hd0 := (X.sub ω).hd0
      have h1 := (X.sub ω).delay_quadratic (le_trans hdo hda)
      have h2 : X.d ω ^ 2 ≤ (3 * X.ME) ^ 2 := pow_le_pow_left₀ hd0 (le_trans hdo hd) 2
      calc X.a - intercept X.a (X.d ω) ≤ 2 * X.d ω ^ 2 / X.a := h1
        _ ≤ 2 * (3 * X.ME) ^ 2 / X.a := by gcongr
        _ = 18 * X.ME ^ 2 / X.a := by ring
    have hint : ∫ ω, (X.a - intercept X.a (X.d ω)) ∂P ≤ ∫ _ω, 18 * X.ME ^ 2 / X.a ∂P :=
      integral_mono ((integrable_const _).sub X.int_c) (integrable_const _) hpt
    rw [integral_sub (integrable_const _) X.int_c, X.fit] at hint
    simp at hint
    have hua := X.ubar_le_a
    have : 18 * X.ME ^ 2 / X.a ≤ 18 * X.ME ^ 2 / X.ubar :=
      div_le_div_of_nonneg_left (by positivity) hu hua
    linarith
  · apply le_max_of_le_left
    push Not at hda
    linarith

/-- The subcritical gap at the maximum: `Δ_c(a, d_max) ≥ Δ_min`, via `eq:crit3`. -/
theorem Δ_max_ge : Δmin X.ubar X.ME X.κ ≤ Δc X.a X.dmax := by
  have ha := X.ha
  have hu := X.hu
  have hsub := X.sub_max
  have hΔp := hsub.Δpos
  by_contra hlt
  push Not at hlt
  have hthr : Δc X.a X.dmax ≤ 1 / 1000 := le_trans hlt.le (min_le_left _ _)
  have hmom := hsub.momentK_ge hthr
  have hL := hsub.Lker_ge_crit (by linarith)
  have hLp := hsub.Lker_pos
  have hF := (bochner_FC_le X.bochner)
  have hFabs : -(3 * X.ME) ≤ X.F := by linarith [neg_abs_le X.F, abs_nonneg X.C]
  have hz := X.zeta_le
  have hre : 1 + X.ζ.re ≤ 1 + Zbound X.ubar X.κ := by
    have := Complex.re_le_norm X.ζ; linarith
  have hZ0 : 0 ≤ 1 + Zbound X.ubar X.κ := by
    have := norm_nonneg X.ζ; linarith
  have hinvL : 1 / Lker X.a X.dmax ≤ 343 * X.a / 8000 := by
    rw [div_le_iff₀ hLp]
    have h1 : 1 ≤ 343 * X.a * Δc X.a X.dmax / 8 * Lker X.a X.dmax := by
      rw [div_le_iff₀ (by positivity)] at hL
      nlinarith
    nlinarith
  have herr := X.herr
  have hmk := X.hmk
  have htrace := X.trace
  -- the moment is bounded by the trace source
  have hbound : momentK X.a X.dmax ≤ 2 * (1 + Zbound X.ubar X.κ) * (343 * X.a / 8000) +
      4 * X.ME := by
    have h1 : 2 * (1 + X.ζ.re) / Lker X.a X.dmax ≤
        2 * (1 + Zbound X.ubar X.κ) * (343 * X.a / 8000) := by
      calc 2 * (1 + X.ζ.re) / Lker X.a X.dmax = 2 * (1 + X.ζ.re) * (1 / Lker X.a X.dmax) := by
            ring
        _ ≤ 2 * (1 + Zbound X.ubar X.κ) * (1 / Lker X.a X.dmax) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 2 * (1 + Zbound X.ubar X.κ) * (343 * X.a / 8000) :=
            mul_le_mul_of_nonneg_left hinvL (by linarith)
    have : X.err ≤ X.ME := le_trans (le_abs_self _) herr
    linarith
  have hlog : Real.log (1 / Δc X.a X.dmax) ≤ 3 * (1 + Zbound X.ubar X.κ) + 128 * X.ME / X.ubar := by
    have h1 : X.a / 32 * Real.log (1 / Δc X.a X.dmax) ≤
        2 * (1 + Zbound X.ubar X.κ) * (343 * X.a / 8000) + 4 * X.ME := le_trans hmom hbound
    have hME : 0 ≤ X.ME := le_trans (abs_nonneg _) herr
    have h2 : Real.log (1 / Δc X.a X.dmax) ≤
        (2 * (1 + Zbound X.ubar X.κ) * (343 * X.a / 8000) + 4 * X.ME) / (X.a / 32) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : (2 * (1 + Zbound X.ubar X.κ) * (343 * X.a / 8000) + 4 * X.ME) / (X.a / 32) =
        2744 / 1000 * (1 + Zbound X.ubar X.κ) + 128 * X.ME / X.a := by
      field_simp; ring
    have h4 : 128 * X.ME / X.a ≤ 128 * X.ME / X.ubar :=
      div_le_div_of_nonneg_left (by positivity) hu X.ubar_le_a
    nlinarith
  have hexp : Real.exp (-(3 * (1 + Zbound X.ubar X.κ) + 128 * X.ME / X.ubar)) ≤
      Δc X.a X.dmax := by
    rw [one_div, Real.log_inv] at hlog
    calc Real.exp (-(3 * (1 + Zbound X.ubar X.κ) + 128 * X.ME / X.ubar))
        ≤ Real.exp (Real.log (Δc X.a X.dmax)) := Real.exp_le_exp.2 (by linarith)
      _ = Δc X.a X.dmax := Real.exp_log hΔp
  have : Δmin X.ubar X.ME X.κ ≤ Δc X.a X.dmax := le_trans (min_le_right _ _) hexp
  linarith

/-- **The a priori confinement theorem (a priori half of `thm:fit`).**  Every homotopy fixed
point is confined to `ū ≤ a ≤ a_max(ū, M_E)` and has a uniform subcritical gap
`Δ_c(a, d(ω)) ≥ Δ_min(ū, M_E, κ) > 0` in every sky direction; moreover
`d ≤ 3M_E` and `|ζ| ≤ 1 + 2e⁹κ/ū`. -/
theorem bochner_apriori_confinement :
    X.ubar ≤ X.a ∧ X.a ≤ amax X.ubar X.ME ∧ ‖X.ζ‖ ≤ Zbound X.ubar X.κ ∧
      (∀ ω, X.d ω ≤ 3 * X.ME) ∧ ∀ ω, Δmin X.ubar X.ME X.κ ≤ Δc X.a (X.d ω) := by
  refine ⟨X.ubar_le_a, X.a_le_amax, X.zeta_le,
    fun ω => le_trans (X.hmax ω) (bochner_d_le X.bochner), fun ω => ?_⟩
  have h := X.Δ_max_ge
  have ha := X.ha
  have hd0 := (X.sub ω).hd0
  have hsq : X.d ω ^ 2 ≤ X.dmax ^ 2 := pow_le_pow_left₀ hd0 (X.hmax ω) 2
  have : Δc X.a X.dmax ≤ Δc X.a (X.d ω) := by
    unfold Δc
    have : 0 < dc X.a ^ 2 := by have := dc_pos ha; positivity
    have : X.d ω ^ 2 / dc X.a ^ 2 ≤ X.dmax ^ 2 / dc X.a ^ 2 :=
      div_le_div_of_nonneg_right hsq this.le
    linarith
  linarith

end FitData

/-! ## The round seed at `t = 0` -/

/-- At zero impact the kernel is explicit: `L(a,0) = 1/(2a)`. -/
theorem Lker_zero {a : ℝ} (ha : 0 < a) : Lker a 0 = 1 / (2 * a) := by
  have h0 := integral_Ioi_inv_pow 0 ha
  have h1 := integral_Ioi_inv_pow 1 ha
  have hpt : ∀ R ∈ Ioi a, lDens a 0 R = 1 / R ^ (0 + 2) - a * (1 / R ^ (1 + 2)) := by
    intro R hR
    have hR0 : 0 < R := lt_trans ha hR
    unfold lDens D Q f; simp; field_simp
  unfold Lker
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub h0.1 (h1.1.const_mul a),
    MeasureTheory.integral_const_mul, h0.2, h1.2]
  push_cast; field_simp; ring

/-- For the round input `E₀ = (s + ū) Id` at zero impact with `a = ū`, the trace moment is
`𝒯⁺ = ∫_0^∞ k (s + ū) ds = ∫_a^∞ (a/R³) R dR = 1`. -/
theorem round_moment {a : ℝ} (ha : 0 < a) : ∫ R in Ioi a, k a R * (R - a + a) = 1 := by
  have h0 := integral_Ioi_inv_pow 0 ha
  have hpt : ∀ R ∈ Ioi a, k a R * (R - a + a) = a * (1 / R ^ (0 + 2)) := by
    intro R hR
    have hR0 : 0 < R := lt_trans ha hR
    unfold k; field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_const_mul, h0.2]
  push_cast; field_simp; ring

/-- **Round-seed uniqueness at `t = 0`.** If the impact vanishes on the whole sky then the
fitting equation `⟨c⟩ = ū` forces `a = ū`. The round moment `𝒯⁺ = 1` is not derived here: it
enters the hypothesis `hhom` as the literal `1`, and is checked separately at `a = ū` by
`round_moment`. The homotopy normalization then forces `ζ = 0`, and the third conjunct (the
source `𝒮 = (1 + ζ - 𝒯⁺)/L` vanishes) follows trivially from `ζ = 0`. The Leray–Schauder
degree computation (`lem:degree`, Lemma 11) is not formalized. -/
theorem round_seed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a ubar : ℝ} {ζ : ℂ} (hfit : ∫ _ω : Ω, intercept a 0 ∂P = ubar)
    (hPs : 0 < ∫ _ω : Ω, 1 / Lker a 0 ∂P)
    (hhom : ((∫ _ω : Ω, 1 / Lker a 0 ∂P : ℝ) : ℂ) * ζ =
      ∫ _ω : Ω, ((1 : ℂ) - 1) / (Lker a 0 : ℂ) ∂P) :
    a = ubar ∧ ζ = 0 ∧ ((1 + ζ - 1) / (Lker a 0 : ℂ) = 0) := by
  have ha : a = ubar := by rw [← hfit, intercept_zero]; simp
  have hz : ζ = 0 := by
    have : ((∫ _ω : Ω, 1 / Lker a 0 ∂P : ℝ) : ℂ) * ζ = 0 := by rw [hhom]; simp
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (Complex.ofReal_eq_zero.1 h) hPs.ne'
    · exact h
  exact ⟨ha, hz, by rw [hz]; simp⟩

end

end NullPenrose.BochnerFit
