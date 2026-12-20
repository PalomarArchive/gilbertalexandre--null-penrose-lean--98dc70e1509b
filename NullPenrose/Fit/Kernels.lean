module

public import NullPenrose.DelayAndDegree
public import NullPenrose.SkyDivergence
public import NullPenrose.RayFamily

/-!
# Joint continuity of the comparison kernels (the Nemytskii maps of `thm:fit`)

The homotopy `𝓕_t` of `eq:map` is built from the per-ray comparison kernels: the intercept
`c(a, d)`, the capacity kernel `L(a, d)` and the trace moment
`𝒯⁺(u, a, d) = ½∫_a^∞ (k + K)(s(R) + u) dR/D` of a round generator with terminal radius `u`
(`DelayAndDegree.T0plus u a d`). Continuity of `𝓕_t` needs these jointly continuous in the scale
`a`, the impact `d` and `u` on the strictly subcritical region `|d| < d_c(a) = (3√3/2) a`.

* **Scaling.** With `R = aρ` every kernel reduces to unit scale: `D(a, d, aρ) = D(1, d/a, ρ)`,
  `s(a, d, aρ) = a s(1, d/a, ρ)`, `l(a, d, aρ) = l(1, d/a, ρ)/a`,
  `K(a, d, aρ) = K(1, d/a, ρ)/a²`, hence `c(a, d) = a c(1, d/a)` (`intercept_scale`),
  `L(a, d) = L(1, d/a)/a` (`Lker_scale`) and `𝒯⁺(u, a, d) = 𝒯⁺(u/a, 1, d/a)` (`T0plus_scale`).
* **Unit scale.** `c(1, δ)` and `L(1, δ)` are continuous on `|δ| < d_c(1)` through the
  `χ`-representation of `SkyDivergence` (`c = 1 - δ²χ/2`, `L = χ + δ²χ'`), and `𝒯⁺(v, 1, δ)` is
  jointly continuous in `(v, δ)` by dominated convergence, with the `eq:crit2`-type majorant
  `C/R²` uniform for `|δ| ≤ δ₁ < d_c(1)` (`continuousAt_T0plus_one`).
* **Joint continuity** on `{(a, d) : 0 < a, |d| < d_c(a)}`: `continuousOn_intercept`,
  `continuousOn_Lker`, `continuousOn_T0plus`.
-/

@[expose] public section

namespace NullPenrose.Fit

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.DelayAndDegree

/-! ## 1. Evenness in the impact -/

lemma Q_abs (a d R : ℝ) : Q a |d| R = Q a d R := by unfold Q; rw [sq_abs]
lemma D_abs (a d R : ℝ) : D a |d| R = D a d R := by unfold D; rw [Q_abs]
lemma travel_abs (a d R : ℝ) : travel a |d| R = travel a d R := by
  unfold travel; simp only [D_abs]
lemma lDens_abs (a d R : ℝ) : lDens a |d| R = lDens a d R := by unfold lDens; rw [D_abs]
lemma lker_abs (a d R : ℝ) : lker a |d| R = lker a d R := by unfold lker; simp only [lDens_abs]
lemma Kker_abs (a d R : ℝ) : Kker a |d| R = Kker a d R := by
  unfold Kker; rw [sq_abs, D_abs, lker_abs]
lemma Lker_abs (a d : ℝ) : Lker a |d| = Lker a d := by unfold Lker; simp only [lDens_abs]
lemma intercept_abs (a d : ℝ) : intercept a |d| = intercept a d := by
  unfold intercept; simp only [D_abs]
lemma T0plus_abs (u a d : ℝ) : T0plus u a |d| = T0plus u a d := by
  unfold T0plus Tcof; simp only [D_abs, travel_abs, Kker_abs]

lemma dc_eq_mul (a : ℝ) : dc a = dc 1 * a := by unfold dc; ring

/-! ## 2. Scaling to unit scale -/

section Scaling

variable {a : ℝ}

lemma f_scale (ha : a ≠ 0) (ρ : ℝ) : f a (a * ρ) = f 1 ρ := by
  unfold f; rw [div_mul_eq_div_div, div_self ha]

lemma Q_scale (ha : a ≠ 0) (d ρ : ℝ) : Q a d (a * ρ) = Q 1 (d / a) ρ := by
  unfold Q; rw [f_scale ha, mul_pow, div_pow]
  congr 1
  rw [mul_div_assoc, mul_div_assoc, div_div, mul_comm (a ^ 2) (ρ ^ 2)]

lemma D_scale (ha : a ≠ 0) (d ρ : ℝ) : D a d (a * ρ) = D 1 (d / a) ρ := by
  unfold D; rw [Q_scale ha]

lemma k_scale (ha : a ≠ 0) (ρ : ℝ) : k a (a * ρ) = k 1 ρ / a ^ 2 := by
  unfold k; rw [mul_pow]; field_simp

lemma lDens_scale (ha : a ≠ 0) (d ρ : ℝ) : lDens a d (a * ρ) = lDens 1 (d / a) ρ / a ^ 2 := by
  unfold lDens; rw [f_scale ha, D_scale ha, mul_pow, div_div]; congr 1; ring

lemma travel_scale (ha : 0 < a) (d ρ : ℝ) : travel a d (a * ρ) = a * travel 1 (d / a) ρ := by
  have h : travel 1 (d / a) ρ = ∫ x in (1:ℝ)..ρ, 1 / D a d (a * x) := by
    unfold travel; simp only [D_scale ha.ne']
  rw [h, intervalIntegral.integral_comp_mul_left (fun x => 1 / D a d x) ha.ne', smul_eq_mul,
    mul_one, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rfl

lemma lker_scale (ha : 0 < a) (d ρ : ℝ) : lker a d (a * ρ) = lker 1 (d / a) ρ / a := by
  have h : lker 1 (d / a) ρ = ∫ x in (1:ℝ)..ρ, a ^ 2 * lDens a d (a * x) := by
    unfold lker
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [lDens_scale ha.ne']
    field_simp
  rw [h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => lDens a d x) ha.ne', smul_eq_mul, mul_one]
  have : lker a d (a * ρ) = ∫ x in a..a * ρ, lDens a d x := rfl
  rw [this]; field_simp

lemma Kker_scale (ha : 0 < a) (d ρ : ℝ) : Kker a d (a * ρ) = Kker 1 (d / a) ρ / a ^ 2 := by
  unfold Kker
  rw [k_scale ha.ne', D_scale ha.ne', lker_scale ha, mul_pow]
  field_simp

/-- `c(a, d) = a c(1, d/a)`. -/
theorem intercept_scale (ha : 0 < a) (d : ℝ) : intercept a d = a * intercept 1 (d / a) := by
  unfold intercept
  have h := integral_comp_mul_left_Ioi (fun R => 1 / D a d R - 1) 1 ha
  rw [mul_one] at h
  have h2 : ∫ x in Ioi (1:ℝ), (1 / D a d (a * x) - 1) = ∫ x in Ioi (1:ℝ), (1 / D 1 (d / a) x - 1) :=
    by simp only [D_scale ha.ne']
  rw [h2, smul_eq_mul] at h
  rw [h]
  field_simp

/-- `L(a, d) = L(1, d/a)/a`. -/
theorem Lker_scale (ha : 0 < a) (d : ℝ) : Lker a d = Lker 1 (d / a) / a := by
  unfold Lker
  have h := integral_comp_mul_left_Ioi (fun R => lDens a d R) 1 ha
  rw [mul_one] at h
  have h2 : ∫ x in Ioi (1:ℝ), lDens a d (a * x) = (∫ x in Ioi (1:ℝ), lDens 1 (d / a) x) / a ^ 2 := by
    simp only [lDens_scale ha.ne']
    rw [integral_div]
  rw [h2, smul_eq_mul] at h
  have h3 : ∫ R in Ioi a, lDens a d R = a * ((∫ x in Ioi (1:ℝ), lDens 1 (d / a) x) / a ^ 2) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [h3]
  field_simp

/-- `𝒯⁺(u, a, d) = 𝒯⁺(u/a, 1, d/a)`. -/
theorem T0plus_scale (ha : 0 < a) (u d : ℝ) : T0plus u a d = T0plus (u / a) 1 (d / a) := by
  unfold T0plus Tcof
  congr 1
  set G : ℝ → ℝ := fun R =>
    (k a R * (travel a d R + u) + Kker a d R * (travel a d R + u)) / D a d R
  have h := integral_comp_mul_left_Ioi G 1 ha
  rw [mul_one] at h
  have h2 : ∀ x : ℝ, G (a * x) = (k 1 x * (travel 1 (d / a) x + u / a) +
      Kker 1 (d / a) x * (travel 1 (d / a) x + u / a)) / D 1 (d / a) x / a := fun x => by
    simp only [G, k_scale ha.ne', Kker_scale ha, travel_scale ha, D_scale ha.ne']
    field_simp
  simp only [h2] at h
  rw [integral_div, smul_eq_mul] at h
  have h3 := congrArg (fun z => a * z) h
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_div_cancel₀ _ ha.ne'] at h3
  exact h3.symm

end Scaling

/-! ## 3. Continuity at unit scale -/

/-- The unit-scale subcritical impacts `|δ| < d_c(1)`. -/
def U1 : Set ℝ := {δ | |δ| < dc 1}

lemma isOpen_U1 : IsOpen U1 := isOpen_lt continuous_abs continuous_const

lemma subcrit_abs {δ : ℝ} (hδ : δ ∈ U1) : Subcrit 1 |δ| := ⟨one_pos, abs_nonneg _, hδ⟩

lemma sq_lt_dc_one {δ : ℝ} (hδ : δ ∈ U1) : δ ^ 2 < dc 1 ^ 2 := by
  have h := hδ
  simp only [U1, mem_ofPred_eq] at h
  rw [← sq_abs]
  exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero

lemma intercept_one_eq {δ : ℝ} (hδ : δ ∈ U1) :
    intercept 1 δ = 1 - δ ^ 2 * SkyDivergence.chiK 1 (δ ^ 2) / 2 := by
  have h := SkyDivergence.intercept_eq_chi one_pos (sq_nonneg δ) (sq_lt_dc_one hδ)
  rwa [Real.sqrt_sq_eq_abs, intercept_abs] at h

lemma Lker_one_eq {δ : ℝ} (hδ : δ ∈ U1) :
    Lker 1 δ = SkyDivergence.chiK 1 (δ ^ 2) + δ ^ 2 * SkyDivergence.chiK' 1 (δ ^ 2) := by
  have h := SkyDivergence.chiK_add one_pos (sq_nonneg δ) (sq_lt_dc_one hδ)
  rwa [Real.sqrt_sq_eq_abs, Lker_abs, eq_comm] at h

lemma continuousOn_chiK_sq : ContinuousOn (fun δ : ℝ => SkyDivergence.chiK 1 (δ ^ 2)) U1 :=
  (SkyDivergence.continuousOn_chiK one_pos).comp (continuous_pow 2).continuousOn
    fun _ hδ => sq_lt_dc_one hδ

lemma continuousOn_chiK'_sq : ContinuousOn (fun δ : ℝ => SkyDivergence.chiK' 1 (δ ^ 2)) U1 :=
  (SkyDivergence.continuousOn_chiK' one_pos).comp (continuous_pow 2).continuousOn
    fun _ hδ => sq_lt_dc_one hδ

theorem continuousOn_intercept_one : ContinuousOn (intercept 1) U1 := by
  have h : ContinuousOn (fun δ : ℝ => 1 - δ ^ 2 * SkyDivergence.chiK 1 (δ ^ 2) / 2) U1 :=
    continuousOn_const.sub (((continuous_pow 2).continuousOn.mul continuousOn_chiK_sq).div_const 2)
  exact h.congr fun δ hδ => intercept_one_eq hδ

theorem continuousOn_Lker_one : ContinuousOn (Lker 1) U1 := by
  have h : ContinuousOn (fun δ : ℝ => SkyDivergence.chiK 1 (δ ^ 2) +
      δ ^ 2 * SkyDivergence.chiK' 1 (δ ^ 2)) U1 :=
    continuousOn_chiK_sq.add ((continuous_pow 2).continuousOn.mul continuousOn_chiK'_sq)
  exact h.congr fun δ hδ => Lker_one_eq hδ

/-- The trace-moment integrand at unit scale. -/
def tInt (v δ R : ℝ) : ℝ :=
  (k 1 R * (travel 1 δ R + v) + Kker 1 δ R * (travel 1 δ R + v)) / D 1 δ R

lemma T0plus_one_eq (v δ : ℝ) : T0plus v 1 δ = 1 / 2 * ∫ R in Ioi (1:ℝ), tInt v δ R := rfl

lemma Δc_one_anti {δ δ₁ : ℝ} (h : |δ| ≤ δ₁) : Δc 1 δ₁ ≤ Δc 1 |δ| := by
  unfold Δc
  have : |δ| ^ 2 ≤ δ₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hd : 0 < dc 1 ^ 2 := by have := dc_pos one_pos; positivity
  have := div_le_div_of_nonneg_right this hd.le
  linarith

lemma continuousAt_D_one (δ₀ R : ℝ) :
    ContinuousAt (fun δ => D 1 δ R) δ₀ := by
  unfold D Q
  exact Real.continuous_sqrt.continuousAt.comp (by fun_prop)

lemma continuousAt_travel_one {δ₀ R : ℝ} (hδ : δ₀ ∈ U1) (hR : 1 / 2 < R) :
    ContinuousAt (fun δ => travel 1 δ R) δ₀ := by
  have hY : δ₀ ^ 2 ∈ RayFamily.YD 1 := ⟨by nlinarith [sq_nonneg δ₀], sq_lt_dc_one hδ⟩
  have h := RayFamily.continuousAt_travelY one_pos hY hR
  have hc : ContinuousAt (fun δ : ℝ => (δ ^ 2, R)) δ₀ := by fun_prop
  exact ContinuousAt.comp (g := fun p : ℝ × ℝ => RayFamily.travelY 1 p.1 p.2)
    (f := fun δ : ℝ => (δ ^ 2, R)) h hc

lemma continuousAt_lker_one {δ₀ R : ℝ} (hδ : δ₀ ∈ U1) (hR : 1 / 2 < R) :
    ContinuousAt (fun δ => lker 1 δ R) δ₀ := by
  have hY : δ₀ ^ 2 ∈ RayFamily.YD 1 := ⟨by nlinarith [sq_nonneg δ₀], sq_lt_dc_one hδ⟩
  have h := RayFamily.continuousAt_lkerY one_pos hY hR
  have hc : ContinuousAt (fun δ : ℝ => (δ ^ 2, R)) δ₀ := by fun_prop
  exact ContinuousAt.comp (g := fun p : ℝ × ℝ => RayFamily.lkerY 1 p.1 p.2)
    (f := fun δ : ℝ => (δ ^ 2, R)) h hc

lemma continuousAt_tInt {v₀ δ₀ R : ℝ} (hδ : δ₀ ∈ U1) (hR : 1 < R) :
    ContinuousAt (fun p : ℝ × ℝ => tInt p.1 p.2 R) (v₀, δ₀) := by
  have hR0 : R ≠ 0 := by linarith
  have hR2 : (1:ℝ) / 2 < R := by linarith
  have hD : D 1 δ₀ R ≠ 0 := by
    rw [← D_abs]; exact ((subcrit_abs hδ).Dpos hR.le).ne'
  have ht : ContinuousAt (fun p : ℝ × ℝ => travel 1 p.2 R) (v₀, δ₀) :=
    ContinuousAt.comp (g := fun δ => travel 1 δ R) (f := Prod.snd)
      (continuousAt_travel_one hδ hR2) continuousAt_snd
  have hl : ContinuousAt (fun p : ℝ × ℝ => lker 1 p.2 R) (v₀, δ₀) :=
    ContinuousAt.comp (g := fun δ => lker 1 δ R) (f := Prod.snd)
      (continuousAt_lker_one hδ hR2) continuousAt_snd
  have hDc : ContinuousAt (fun p : ℝ × ℝ => D 1 p.2 R) (v₀, δ₀) :=
    ContinuousAt.comp (g := fun δ => D 1 δ R) (f := Prod.snd)
      (continuousAt_D_one δ₀ R) continuousAt_snd
  unfold tInt Kker
  exact ((continuousAt_const.mul (ht.add continuousAt_fst)).add
    ((continuousAt_const.add ((((continuousAt_const.mul (continuousAt_snd.pow 2)).mul hDc).mul
      hl).div_const _)).mul (ht.add continuousAt_fst))).div hDc hD

/-- The `eq:crit2`-type majorant of the trace-moment integrand, uniform for `|δ| ≤ δ₁`,
`|v| ≤ V`: `|tInt v δ R| ≤ C/R²` on `R > 1`. -/
lemma abs_tInt_le {δ₁ V v δ R : ℝ} (hδ₁ : δ₁ < dc 1) (hδ : |δ| ≤ δ₁) (hv : |v| ≤ V) (hR : 1 < R) :
    |tInt v δ R| ≤ (2 + 3 * δ₁ ^ 2 / Real.sqrt (Δc 1 δ₁) ^ 3) *
      (8 * (1 + Real.log (1 / Δc 1 δ₁)) + V + 3) / Real.sqrt (Δc 1 δ₁) * (1 / R ^ (0 + 2)) := by
  have h0 : 0 ≤ δ₁ := le_trans (abs_nonneg _) hδ
  have hS : Subcrit 1 |δ| := ⟨one_pos, abs_nonneg _, lt_of_le_of_lt hδ hδ₁⟩
  have hS₁ : Subcrit 1 δ₁ := ⟨one_pos, h0, hδ₁⟩
  have hΔ₁ := hS₁.Δpos
  have hΔle := Δc_one_anti hδ
  set m := Real.sqrt (Δc 1 δ₁) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 hΔ₁
  have hmle : m ≤ Real.sqrt (Δc 1 |δ|) := Real.sqrt_le_sqrt hΔle
  have hR0 : 0 < R := by linarith
  have hRa : (1:ℝ) ≤ R := hR.le
  -- the pieces, written at `|δ|`
  have eD : D 1 δ R = D 1 |δ| R := (D_abs 1 δ R).symm
  have et : travel 1 δ R = travel 1 |δ| R := (travel_abs 1 δ R).symm
  have eK : Kker 1 δ R = Kker 1 |δ| R := (Kker_abs 1 δ R).symm
  have hD := hS.Dpos hRa
  have hDm : m ≤ D 1 |δ| R := le_trans hmle (sqrt_Δc_le_D one_pos hRa)
  have hD1 : D 1 |δ| R ≤ 1 := D_le_one one_pos hRa
  have htr0 := hS.travel_nonneg hRa
  have htr : travel 1 |δ| R ≤ 8 * (1 + Real.log (1 / Δc 1 δ₁)) + 3 * R := by
    have h1 := travel_le_lin hS hRa
    have h2 := Nc_le_of_gap hS hΔ₁ hΔle
    nlinarith
  have hk : k 1 R = 1 / R ^ 3 := by unfold k; ring
  have hK0 := hS.Kker_nonneg hRa
  have hl0 := hS.lker_nonneg hRa
  have hlL := hS.lker_le_Lker hRa
  have hLle : Lker 1 |δ| ≤ 1 / m ^ 3 := by
    have := hS.Lker_le
    rw [mul_one] at this
    exact this.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hm0.le hmle 3))
  have hK : Kker 1 |δ| R ≤ (1 + 3 * δ₁ ^ 2 / m ^ 3) * (1 / R ^ 3) := by
    unfold Kker k
    have hd2 : |δ| ^ 2 ≤ δ₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ 2
    have h4 : 1 / R ^ 4 ≤ 1 / R ^ 3 := by
      apply one_div_le_one_div_of_le (by positivity)
      calc R ^ 3 = R ^ 3 * 1 := (mul_one _).symm
        _ ≤ R ^ 3 * R := mul_le_mul_of_nonneg_left hRa (by positivity)
        _ = R ^ 4 := by ring
    have : 3 * 1 * |δ| ^ 2 * D 1 |δ| R * lker 1 |δ| R / R ^ 4 ≤
        3 * δ₁ ^ 2 / m ^ 3 * (1 / R ^ 3) := by
      have e : 3 * 1 * |δ| ^ 2 * D 1 |δ| R * lker 1 |δ| R / R ^ 4 =
          3 * (|δ| ^ 2 * D 1 |δ| R * lker 1 |δ| R) * (1 / R ^ 4) := by ring
      rw [e]
      have hp : |δ| ^ 2 * D 1 |δ| R * lker 1 |δ| R ≤ δ₁ ^ 2 * 1 * (1 / m ^ 3) := by
        apply mul_le_mul (mul_le_mul hd2 hD1 hD.le (sq_nonneg _)) (hlL.trans hLle) hl0
          (by positivity)
      calc 3 * (|δ| ^ 2 * D 1 |δ| R * lker 1 |δ| R) * (1 / R ^ 4)
          ≤ 3 * (δ₁ ^ 2 * 1 * (1 / m ^ 3)) * (1 / R ^ 3) := by
            apply mul_le_mul (by linarith) h4 (by positivity) (by positivity)
        _ = 3 * δ₁ ^ 2 / m ^ 3 * (1 / R ^ 3) := by ring
    have e1 : 1 / R ^ 3 = 1 / R ^ 3 := rfl
    rw [show (1:ℝ) / R ^ 3 = 1 / R ^ 3 from e1]
    calc 1 / R ^ 3 + 3 * 1 * |δ| ^ 2 * D 1 |δ| R * lker 1 |δ| R / R ^ 4
        ≤ 1 / R ^ 3 + 3 * δ₁ ^ 2 / m ^ 3 * (1 / R ^ 3) := by linarith
      _ = (1 + 3 * δ₁ ^ 2 / m ^ 3) * (1 / R ^ 3) := by ring
  have hsum : |k 1 R + Kker 1 |δ| R| ≤ (2 + 3 * δ₁ ^ 2 / m ^ 3) * (1 / R ^ 3) := by
    rw [abs_of_nonneg (by rw [hk]; positivity), hk]
    linarith
  have htv : |travel 1 |δ| R + v| ≤ (8 * (1 + Real.log (1 / Δc 1 δ₁)) + V + 3) * R := by
    have hL0 : 0 ≤ Real.log (1 / Δc 1 δ₁) :=
      Real.log_nonneg (by rw [le_div_iff₀ hΔ₁]; linarith [Δc_le_one 1 δ₁])
    rw [abs_le]
    constructor <;> nlinarith [abs_le.1 hv]
  unfold tInt
  rw [et, eK, eD, ← add_mul, abs_div, abs_mul, abs_of_pos hD, div_le_iff₀ hD]
  have hC0 : 0 ≤ 2 + 3 * δ₁ ^ 2 / m ^ 3 := by positivity
  have hV0 : 0 ≤ V := le_trans (abs_nonneg _) hv
  have hN0 : 0 ≤ 8 * (1 + Real.log (1 / Δc 1 δ₁)) + V + 3 := by
    have : 0 ≤ Real.log (1 / Δc 1 δ₁) :=
      Real.log_nonneg (by rw [le_div_iff₀ hΔ₁]; linarith [Δc_le_one 1 δ₁])
    linarith
  calc |k 1 R + Kker 1 |δ| R| * |travel 1 |δ| R + v|
      ≤ (2 + 3 * δ₁ ^ 2 / m ^ 3) * (1 / R ^ 3) *
          ((8 * (1 + Real.log (1 / Δc 1 δ₁)) + V + 3) * R) :=
        mul_le_mul hsum htv (abs_nonneg _) (by positivity)
    _ = (2 + 3 * δ₁ ^ 2 / m ^ 3) * (8 * (1 + Real.log (1 / Δc 1 δ₁)) + V + 3) / m *
          (1 / R ^ (0 + 2)) * m := by
        field_simp
        ring
    _ ≤ (2 + 3 * δ₁ ^ 2 / m ^ 3) * (8 * (1 + Real.log (1 / Δc 1 δ₁)) + V + 3) / m *
          (1 / R ^ (0 + 2)) * D 1 |δ| R :=
        mul_le_mul_of_nonneg_left hDm (by positivity)

lemma continuousOn_tInt {δ : ℝ} (hδ : δ ∈ U1) (v : ℝ) :
    ContinuousOn (fun R => tInt v δ R) (Ioi 1) := by
  have hS := subcrit_abs hδ
  intro R hR
  have hR1 : (1:ℝ) < R := hR
  have hR0 : 0 < R := by linarith
  have ht : ContinuousAt (fun R => travel 1 δ R) R := by
    have := (hS.hasDerivAt_primitive hS.continuousOn_invD' hR1.le).continuousAt
    simpa only [travel, D_abs] using this
  have hl : ContinuousAt (fun R => lker 1 δ R) R := by
    have := (hS.hasDerivAt_primitive hS.continuousOn_lDens' hR1.le).continuousAt
    simpa only [lker, lDens_abs] using this
  have hD : ContinuousAt (fun R => D 1 δ R) R := continuousAt_D 1 δ hR0.ne'
  have hD0 : D 1 δ R ≠ 0 := by rw [← D_abs]; exact (hS.Dpos hR1.le).ne'
  have hk : ContinuousAt (fun R => k 1 R) R := by
    unfold k; exact continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero _ hR0.ne')
  have hK : ContinuousAt (fun R => Kker 1 δ R) R := by
    unfold Kker
    exact hk.add ((((continuousAt_const.mul hD).mul hl)).div (continuousAt_id.pow 4)
      (pow_ne_zero _ hR0.ne'))
  unfold tInt
  exact ((hk.mul (ht.add continuousAt_const)).add (hK.mul (ht.add continuousAt_const))).div
    hD hD0 |>.continuousWithinAt

/-- **Joint continuity of the unit-scale trace moment** `(v, δ) ↦ 𝒯⁺(v, 1, δ)` on
`ℝ × {|δ| < d_c(1)}`, by dominated convergence. -/
theorem continuousAt_T0plus_one {v₀ δ₀ : ℝ} (hδ : δ₀ ∈ U1) :
    ContinuousAt (fun p : ℝ × ℝ => T0plus p.1 1 p.2) (v₀, δ₀) := by
  have hδ' : |δ₀| < dc 1 := hδ
  set δ₁ := (|δ₀| + dc 1) / 2 with hδ₁def
  have hδ₁ : δ₁ < dc 1 := by rw [hδ₁def]; linarith
  have hlt : |δ₀| < δ₁ := by rw [hδ₁def]; linarith
  set V := |v₀| + 1
  have hnhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, δ₀), |p.2| < δ₁ ∧ |p.1| < V := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, δ₀), |p.2| < δ₁ :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually (Iio_mem_nhds hlt)
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, δ₀), |p.1| < V :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually
        (Iio_mem_nhds (by simp [V]))
    exact h1.and h2
  have hcont : ContinuousAt (fun p : ℝ × ℝ => ∫ R in Ioi (1:ℝ), tInt p.1 p.2 R) (v₀, δ₀) := by
    apply continuousAt_of_dominated (bound := fun R =>
      (2 + 3 * δ₁ ^ 2 / Real.sqrt (Δc 1 δ₁) ^ 3) *
        (8 * (1 + Real.log (1 / Δc 1 δ₁)) + V + 3) / Real.sqrt (Δc 1 δ₁) * (1 / R ^ (0 + 2)))
    · filter_upwards [hnhds] with p hp
      exact (continuousOn_tInt (lt_trans hp.1 hδ₁) p.1).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [hnhds] with p hp
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun R hR => by
        rw [Real.norm_eq_abs]
        exact abs_tInt_le hδ₁ hp.1.le hp.2.le hR
    · exact (integral_Ioi_inv_pow 0 one_pos).1.const_mul _
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun R hR => continuousAt_tInt (v₀ := v₀) hδ hR
  exact continuousAt_const.mul hcont

/-! ## 4. Joint continuity on the subcritical region -/

/-- The strictly subcritical region `{(a, d) : 0 < a, |d| < d_c(a)}`. -/
def Sub2 : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ |p.2| < dc p.1}

lemma isOpen_Sub2 : IsOpen Sub2 := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | |p.2| < dc p.1} := by
    unfold dc
    exact isOpen_lt (continuous_abs.comp continuous_snd) (continuous_const.mul continuous_fst)
  exact h1.inter h2

lemma div_mem_U1 {p : ℝ × ℝ} (hp : p ∈ Sub2) : p.2 / p.1 ∈ U1 := by
  obtain ⟨ha, hd⟩ := hp
  show |p.2 / p.1| < dc 1
  rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha, ← dc_eq_mul]
  exact hd

theorem continuousOn_intercept : ContinuousOn (fun p : ℝ × ℝ => intercept p.1 p.2) Sub2 := by
  intro p hp
  have hpa : 0 < p.1 := hp.1
  have e : ∀ᶠ q : ℝ × ℝ in 𝓝 p, intercept q.1 q.2 = q.1 * intercept 1 (q.2 / q.1) :=
    (isOpen_Sub2.eventually_mem hp).mono fun q hq => intercept_scale hq.1 q.2
  have hc : ContinuousAt (fun q : ℝ × ℝ => q.2 / q.1) p :=
    continuousAt_snd.div continuousAt_fst hpa.ne'
  have h1 : ContinuousAt (fun q : ℝ × ℝ => intercept 1 (q.2 / q.1)) p :=
    ContinuousAt.comp (g := intercept 1) (f := fun q : ℝ × ℝ => q.2 / q.1)
      (continuousOn_intercept_one.continuousAt (isOpen_U1.mem_nhds (div_mem_U1 hp))) hc
  exact (continuousAt_fst.mul h1).congr (e.mono fun q hq => hq.symm) |>.continuousWithinAt

theorem continuousOn_Lker : ContinuousOn (fun p : ℝ × ℝ => Lker p.1 p.2) Sub2 := by
  intro p hp
  have hpa : 0 < p.1 := hp.1
  have e : ∀ᶠ q : ℝ × ℝ in 𝓝 p, Lker q.1 q.2 = Lker 1 (q.2 / q.1) / q.1 :=
    (isOpen_Sub2.eventually_mem hp).mono fun q hq => Lker_scale hq.1 q.2
  have hc : ContinuousAt (fun q : ℝ × ℝ => q.2 / q.1) p :=
    continuousAt_snd.div continuousAt_fst hpa.ne'
  have h1 : ContinuousAt (fun q : ℝ × ℝ => Lker 1 (q.2 / q.1)) p :=
    ContinuousAt.comp (g := Lker 1) (f := fun q : ℝ × ℝ => q.2 / q.1)
      (continuousOn_Lker_one.continuousAt (isOpen_U1.mem_nhds (div_mem_U1 hp))) hc
  exact (h1.div continuousAt_fst hpa.ne').congr (e.mono fun q hq => hq.symm)
    |>.continuousWithinAt

/-- **Joint continuity of the trace moment** `(u, a, d) ↦ 𝒯⁺(u, a, d)` on `ℝ × Sub2`. -/
theorem continuousOn_T0plus :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => T0plus q.1 q.2.1 q.2.2) (univ ×ˢ Sub2) := by
  rintro ⟨u, a, d⟩ ⟨-, hp⟩
  have hpa : 0 < a := hp.1
  have hmem : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (u, a, d), q.2 ∈ Sub2 :=
    continuousAt_snd.eventually (isOpen_Sub2.mem_nhds hp)
  have e : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (u, a, d),
      T0plus q.1 q.2.1 q.2.2 = T0plus (q.1 / q.2.1) 1 (q.2.2 / q.2.1) :=
    hmem.mono fun q hq => T0plus_scale hq.1 q.1 q.2.2
  have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => (q.1 / q.2.1, q.2.2 / q.2.1)) (u, a, d) := by
    refine ContinuousAt.prodMk ?_ ?_
    · exact continuousAt_fst.div (continuous_fst.comp continuous_snd).continuousAt hpa.ne'
    · exact (continuous_snd.comp continuous_snd).continuousAt.div
        (continuous_fst.comp continuous_snd).continuousAt hpa.ne'
  have h1 : ContinuousAt (fun q : ℝ × ℝ × ℝ => T0plus (q.1 / q.2.1) 1 (q.2.2 / q.2.1)) (u, a, d) :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ => T0plus p.1 1 p.2)
      (f := fun q : ℝ × ℝ × ℝ => (q.1 / q.2.1, q.2.2 / q.2.1))
      (continuousAt_T0plus_one (v₀ := u / a) (div_mem_U1 hp)) hc
  exact h1.congr (e.mono fun q hq => hq.symm) |>.continuousWithinAt

end

end NullPenrose.Fit
