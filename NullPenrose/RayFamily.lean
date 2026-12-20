module

public import NullPenrose.NonzeroImpactAndBalance

/-!
# The comparison rays as a family in the impact

The comparison ray of `eq:ray` depends on the impact `d` only through `y = d²`. Fixing the
horizon radius `a > 0`, we parametrize the family by `y` on the open range
`-a²/4 < y < d_c(a)²` (negative `y` is allowed so that everything is differentiable through
`d = 0`), and prove:

* **A uniform floor** `Q ≥ q_low(y) > 0` on `R ≥ a/2` (`QY_ge_qlow`), locally uniform in `y`.
* **Joint continuity of the travel time** `s(y, R) = ∫_a^R dt / D_y(t)` on `R > a/2`
  (`continuousAt_travelY`) and its **impact derivative** `∂_y s = l/2`
  (`hasDerivAt_travelY_y`), by dominated differentiation.
* **The canonical ray** `R_y = s(y, ·)⁻¹` (`rayY`): a global comparison ray from the horizon
  (`isRay_rayY`), **jointly continuous in `(y, s)`** (`continuousAt_rayY`), with
  **`∂_y R = -D l/2`** (`hasDerivAt_rayY_y`), i.e. `∂_d R = -d D l` (`eq:impactder`), the
  derivative being jointly continuous (`continuousAt_dRay`).
-/

@[expose] public section

namespace NullPenrose.RayFamily

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild

/-! ## 1. The kernels in the squared impact `y = d²` -/

/-- `Q` with the squared impact `y = d²` as parameter. -/
def QY (a y R : ℝ) : ℝ := 1 - f a R * y / R ^ 2

/-- `D_y = √Q_y`. -/
def DY (a y R : ℝ) : ℝ := Real.sqrt (QY a y R)

/-- The travel time `s(y, R) = ∫_a^R dt/D_y(t)`. -/
def travelY (a y R : ℝ) : ℝ := ∫ t in a..R, 1 / DY a y t

/-- The density `f/(R² D_y³)` of `l`. -/
def lDensY (a y R : ℝ) : ℝ := f a R / (R ^ 2 * DY a y R ^ 3)

/-- `l(y, R) = ∫_a^R f/(t² D_y³) dt`. -/
def lkerY (a y R : ℝ) : ℝ := ∫ t in a..R, lDensY a y t

lemma Q_eq (a d R : ℝ) : Q a d R = QY a (d ^ 2) R := rfl
lemma D_eq (a d R : ℝ) : D a d R = DY a (d ^ 2) R := rfl
lemma travel_eq (a d R : ℝ) : travel a d R = travelY a (d ^ 2) R := rfl
lemma lDens_eq (a d R : ℝ) : lDens a d R = lDensY a (d ^ 2) R := rfl
lemma lker_eq (a d R : ℝ) : lker a d R = lkerY a (d ^ 2) R := rfl

/-- The admissible range of the squared impact. -/
def YD (a : ℝ) : Set ℝ := Ioo (-(a ^ 2 / 4)) (dc a ^ 2)

lemma isOpen_YD (a : ℝ) : IsOpen (YD a) := isOpen_Ioo

/-- The floor `q_low(y) = 1 - y⁺/d_c² - 4y⁻/a²` of `Q_y` on `R ≥ a/2`. -/
def qlow (a y : ℝ) : ℝ := 1 - max y 0 / dc a ^ 2 - 4 * max (-y) 0 / a ^ 2

lemma continuous_qlow (a : ℝ) : Continuous (qlow a) := by
  unfold qlow; fun_prop

lemma qlow_pos {a y : ℝ} (ha : 0 < a) (hy : y ∈ YD a) : 0 < qlow a y := by
  obtain ⟨h1, h2⟩ := hy
  have hdc := dc_pos ha
  have hdc2 : 0 < dc a ^ 2 := by positivity
  unfold qlow
  rcases le_total 0 y with hy0 | hy0
  · rw [max_eq_left hy0, max_eq_right (by linarith : -y ≤ 0)]
    have : y / dc a ^ 2 < 1 := (div_lt_one hdc2).2 h2
    simp only [mul_zero, zero_div, sub_zero]; linarith
  · rw [max_eq_right hy0, max_eq_left (by linarith : 0 ≤ -y)]
    have : 4 * -y / a ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    simp only [zero_div, sub_zero]; linarith

/-- **The uniform floor**: `Q_y(R) ≥ q_low(y)` for `R ≥ a/2`. -/
theorem QY_ge_qlow {a y R : ℝ} (ha : 0 < a) (hR : a / 2 ≤ R) : qlow a y ≤ QY a y R := by
  have hR0 : 0 < R := lt_of_lt_of_le (half_pos ha) hR
  have hdc2 : 0 < dc a ^ 2 := by have := dc_pos ha; positivity
  have hm1 : 0 ≤ max y 0 := le_max_right _ _
  have hm2 : 0 ≤ max (-y) 0 := le_max_right _ _
  have hyy : y = max y 0 - max (-y) 0 := by
    rcases le_total 0 y with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -y ≤ 0)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -y)]; ring
  unfold qlow QY
  rcases le_or_gt a R with hRa | hRa
  · -- `0 ≤ f/R² ≤ 1/d_c²`
    have hps := photon_sphere ha hRa
    have hf0 := f_nonneg ha hRa
    have hdc : dc a ^ 2 = 27 * a ^ 2 / 4 := dc_sq a
    have hq : f a R / R ^ 2 ≤ 1 / dc a ^ 2 := by
      rw [hdc]; convert hps using 1; field_simp
    have hq0 : 0 ≤ f a R / R ^ 2 := by positivity
    have e : f a R * y / R ^ 2 = f a R / R ^ 2 * max y 0 - f a R / R ^ 2 * max (-y) 0 := by
      linear_combination (f a R / R ^ 2) * hyy
    rw [e]
    have h1 : f a R / R ^ 2 * max y 0 ≤ max y 0 / dc a ^ 2 := by
      calc f a R / R ^ 2 * max y 0 ≤ 1 / dc a ^ 2 * max y 0 :=
            mul_le_mul_of_nonneg_right hq hm1
        _ = max y 0 / dc a ^ 2 := by ring
    have h2 : 0 ≤ f a R / R ^ 2 * max (-y) 0 := mul_nonneg hq0 hm2
    have h3 : 0 ≤ 4 * max (-y) 0 / a ^ 2 := by positivity
    linarith
  · -- `-4/a² ≤ f/R² < 0`
    have hf : f a R < 0 := by
      unfold f; have : 1 < a / R := (one_lt_div hR0).2 hRa
      linarith
    have hfl : -(4 / a ^ 2) ≤ f a R / R ^ 2 := by
      unfold f
      rw [show (1 - a / R) / R ^ 2 = (R - a) / R ^ 3 by field_simp]
      rw [neg_le, ← neg_div, neg_sub, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hR0 hR0, ha, sq_nonneg (2 * R - a), mul_pos (mul_pos hR0 hR0) hR0]
    have e : f a R * y / R ^ 2 = f a R / R ^ 2 * max y 0 - f a R / R ^ 2 * max (-y) 0 := by
      linear_combination (f a R / R ^ 2) * hyy
    rw [e]
    have hfr : f a R / R ^ 2 < 0 := div_neg_of_neg_of_pos hf (by positivity)
    have h1 : f a R / R ^ 2 * max y 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hfr.le hm1
    have h2 : -(f a R / R ^ 2 * max (-y) 0) ≤ 4 * max (-y) 0 / a ^ 2 := by
      have := mul_le_mul_of_nonneg_right hfl hm2
      have e2 : -(4 / a ^ 2) * max (-y) 0 = -(4 * max (-y) 0 / a ^ 2) := by ring
      linarith
    have h3 : 0 ≤ max y 0 / dc a ^ 2 := by positivity
    linarith

lemma QY_pos {a y R : ℝ} (ha : 0 < a) (hy : y ∈ YD a) (hR : a / 2 ≤ R) : 0 < QY a y R :=
  lt_of_lt_of_le (qlow_pos ha hy) (QY_ge_qlow ha hR)

lemma DY_pos {a y R : ℝ} (ha : 0 < a) (hy : y ∈ YD a) (hR : a / 2 ≤ R) : 0 < DY a y R :=
  Real.sqrt_pos.2 (QY_pos ha hy hR)

/-- A neighbourhood of every admissible `y` on which the floor exceeds `q_low(y₀)/2`. -/
lemma eventually_qlow {a y₀ : ℝ} (ha : 0 < a) (hy : y₀ ∈ YD a) :
    ∀ᶠ y in 𝓝 y₀, y ∈ YD a ∧ qlow a y₀ / 2 < qlow a y := by
  have h1 : ∀ᶠ y in 𝓝 y₀, y ∈ YD a := (isOpen_YD a).mem_nhds hy
  have h2 : ∀ᶠ y in 𝓝 y₀, qlow a y₀ / 2 < qlow a y :=
    (continuous_qlow a).continuousAt.eventually
      (lt_mem_nhds (by linarith [qlow_pos ha hy]))
  exact h1.and h2

/-! ## 2. Clamped integrands and the joint continuity of the travel time -/

/-- `Q_y` with the radius clamped to `R ≥ a/2` and the value floored at `δ`. -/
def Qc (a δ y t : ℝ) : ℝ := max (QY a y (max t (a / 2))) δ

lemma continuous_Qc {a δ : ℝ} (ha : 0 < a) :
    Continuous fun p : ℝ × ℝ => Qc a δ p.1 p.2 := by
  have hne : ∀ p : ℝ × ℝ, max p.2 (a / 2) ≠ 0 := fun p =>
    (lt_of_lt_of_le (half_pos ha) (le_max_right _ _)).ne'
  unfold Qc QY f
  refine Continuous.max ?_ continuous_const
  refine continuous_const.sub (Continuous.div ?_ ?_ fun p => pow_ne_zero 2 (hne p))
  · refine Continuous.mul (continuous_const.sub (Continuous.div continuous_const ?_ hne))
      continuous_fst
    exact continuous_snd.max continuous_const
  · exact (continuous_snd.max continuous_const).pow 2

lemma Qc_pos {a δ y t : ℝ} (hδ : 0 < δ) : 0 < Qc a δ y t := lt_of_lt_of_le hδ (le_max_right _ _)

lemma Qc_eq {a δ y t : ℝ} (ha : 0 < a) (ht : a / 2 ≤ t) (hδ : δ ≤ qlow a y) :
    Qc a δ y t = QY a y t := by
  unfold Qc
  rw [max_eq_left ht, max_eq_left (le_trans hδ (QY_ge_qlow ha ht))]

/-- The clamped integrand `Qc^{-1/2}`. -/
def Gc (a δ y t : ℝ) : ℝ := 1 / Real.sqrt (Qc a δ y t)

lemma continuous_Gc {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Continuous fun p : ℝ × ℝ => Gc a δ p.1 p.2 := by
  unfold Gc
  refine continuous_const.div (Real.continuous_sqrt.comp (continuous_Qc ha)) fun p => ?_
  exact (Real.sqrt_pos.2 (Qc_pos hδ)).ne'

/-- On `R ≥ a/2` and below the floor, the travel time is the clamped primitive. -/
lemma travelY_eq_Gc {a δ y R : ℝ} (ha : 0 < a) (hR : a / 2 ≤ R) (hδ : δ ≤ qlow a y) :
    travelY a y R = ∫ t in a..R, Gc a δ y t := by
  unfold travelY
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht' : a / 2 ≤ t := le_trans (le_inf (by linarith) hR) ht.1
  simp only [Gc, DY, Qc_eq ha ht' hδ]


/-- The clamped density of `l`: `f(t̃)/(t̃² Qc^{3/2})`, `t̃ = max t (a/2)`. -/
def lc (a δ y t : ℝ) : ℝ :=
  f a (max t (a / 2)) / (max t (a / 2) ^ 2 * Real.sqrt (Qc a δ y t) ^ 3)

lemma continuous_lc {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Continuous fun p : ℝ × ℝ => lc a δ p.1 p.2 := by
  have hne : ∀ p : ℝ × ℝ, max p.2 (a / 2) ≠ 0 := fun p =>
    (lt_of_lt_of_le (half_pos ha) (le_max_right _ _)).ne'
  have hm : Continuous fun p : ℝ × ℝ => max p.2 (a / 2) := continuous_snd.max continuous_const
  unfold lc f
  refine Continuous.div (continuous_const.sub (continuous_const.div hm hne)) ?_ fun p => ?_
  · exact (hm.pow 2).mul ((Real.continuous_sqrt.comp (continuous_Qc ha)).pow 3)
  · exact mul_ne_zero (pow_ne_zero 2 (hne p))
      (pow_ne_zero 3 (Real.sqrt_pos.2 (Qc_pos hδ)).ne')

lemma lc_eq {a δ y t : ℝ} (ha : 0 < a) (ht : a / 2 ≤ t) (hδ : δ ≤ qlow a y) :
    lc a δ y t = lDensY a y t := by
  simp only [lc, lDensY, DY, max_eq_left ht, Qc_eq ha ht hδ]

/-- A primitive from `a` of a function agreeing with a globally continuous clamped one on
`t ≥ a/2`, `q_low(y) ≥ δ`, is jointly continuous in `(y, R)` at `y₀ ∈ YD`, `R₀ > a/2`. -/
lemma continuousAt_primitive_clamp {a y₀ R₀ : ℝ} (ha : 0 < a) (hy : y₀ ∈ YD a)
    (hR : a / 2 < R₀) {F : ℝ → ℝ → ℝ} {Fc : ℝ → ℝ → ℝ → ℝ}
    (hFc : ∀ δ, 0 < δ → Continuous fun p : ℝ × ℝ => Fc δ p.1 p.2)
    (hEq : ∀ δ y t, a / 2 ≤ t → δ ≤ qlow a y → Fc δ y t = F y t) :
    ContinuousAt (fun p : ℝ × ℝ => ∫ t in a..p.2, F p.1 t) (y₀, R₀) := by
  set δ := qlow a y₀ / 2 with hδdef
  have hδ : 0 < δ := half_pos (qlow_pos ha hy)
  have hP : Continuous fun p : ℝ × ℝ => ∫ t in a..p.2, Fc δ p.1 t :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (f := fun y t => Fc δ y t)
      (hFc δ hδ)
  refine hP.continuousAt.congr ?_
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (y₀, R₀), δ < qlow a p.1 :=
    ((continuous_qlow a).continuousAt.comp continuousAt_fst).eventually
      (lt_mem_nhds (by simp only [Function.comp, hδdef]; linarith [qlow_pos ha hy]))
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (y₀, R₀), a / 2 < p.2 :=
    continuousAt_snd.eventually (lt_mem_nhds hR)
  filter_upwards [h1, h2] with p hp1 hp2
  refine intervalIntegral.integral_congr fun t ht => ?_
  exact hEq δ p.1 t (le_trans (le_inf (by linarith) hp2.le) ht.1) hp1.le

/-- **Joint continuity of the travel time** `s(y, R)`. -/
theorem continuousAt_travelY {a y₀ R₀ : ℝ} (ha : 0 < a) (hy : y₀ ∈ YD a) (hR : a / 2 < R₀) :
    ContinuousAt (fun p : ℝ × ℝ => travelY a p.1 p.2) (y₀, R₀) :=
  continuousAt_primitive_clamp ha hy hR (F := fun y t => 1 / DY a y t)
    (Fc := fun δ y t => Gc a δ y t) (fun _ hδ => continuous_Gc ha hδ)
    fun _ _ _ ht hδ => by simp only [Gc, DY, Qc_eq ha ht hδ]

/-- **Joint continuity of `l(y, R)`.** -/
theorem continuousAt_lkerY {a y₀ R₀ : ℝ} (ha : 0 < a) (hy : y₀ ∈ YD a) (hR : a / 2 < R₀) :
    ContinuousAt (fun p : ℝ × ℝ => lkerY a p.1 p.2) (y₀, R₀) :=
  continuousAt_primitive_clamp ha hy hR (F := fun y t => lDensY a y t)
    (Fc := fun δ y t => lc a δ y t) (fun _ hδ => continuous_lc ha hδ)
    fun _ _ _ ht hδ => lc_eq ha ht hδ

/-! ## 3. Pointwise calculus of the kernels -/

lemma continuousAt_QY_joint {a y₀ R₀ : ℝ} (hR : R₀ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => QY a p.1 p.2) (y₀, R₀) := by
  unfold QY f
  have h2 : (fun p : ℝ × ℝ => p.2) (y₀, R₀) ≠ 0 := hR
  refine continuousAt_const.sub (ContinuousAt.div ?_ (continuousAt_snd.pow 2)
    (pow_ne_zero 2 hR))
  exact (continuousAt_const.sub (continuousAt_const.div continuousAt_snd h2)).mul continuousAt_fst

lemma continuousAt_DY_joint {a y₀ R₀ : ℝ} (hR : R₀ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => DY a p.1 p.2) (y₀, R₀) :=
  Real.continuous_sqrt.continuousAt.comp (continuousAt_QY_joint hR)

lemma continuousAt_invDY_joint {a y₀ R₀ : ℝ} (ha : 0 < a) (hy : y₀ ∈ YD a) (hR : a / 2 ≤ R₀) :
    ContinuousAt (fun p : ℝ × ℝ => 1 / DY a p.1 p.2) (y₀, R₀) :=
  continuousAt_const.div (continuousAt_DY_joint (lt_of_lt_of_le (half_pos ha) hR).ne')
    (DY_pos ha hy hR).ne'

lemma continuousOn_invDY {a y : ℝ} (ha : 0 < a) (hy : y ∈ YD a) :
    ContinuousOn (fun t => 1 / DY a y t) (Ici (a / 2)) := fun t ht =>
  ((continuousAt_invDY_joint ha hy ht).comp (continuousAt_const.prodMk continuousAt_id)
    : ContinuousAt (fun t => 1 / DY a y t) t).continuousWithinAt

lemma continuousOn_lDensY {a y : ℝ} (ha : 0 < a) (hy : y ∈ YD a) :
    ContinuousOn (lDensY a y) (Ici (a / 2)) := fun t ht => by
  have ht0 : t ≠ 0 := (lt_of_lt_of_le (half_pos ha) ht).ne'
  have hD := DY_pos ha hy ht
  have hc : ContinuousAt (fun t => f a t / (t ^ 2 * DY a y t ^ 3)) t := by
    have hDc : ContinuousAt (fun t => DY a y t) t :=
      (continuousAt_DY_joint ht0).comp (continuousAt_const.prodMk continuousAt_id)
    exact (continuousAt_f a ht0).div ((continuousAt_id.pow 2).mul (hDc.pow 3))
      (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 3 hD.ne'))
  exact hc.continuousWithinAt

lemma intervalIntegrable_half {a : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici (a / 2)))
    {R₁ R₂ : ℝ} (h₁ : a / 2 ≤ R₁) (h₂ : a / 2 ≤ R₂) : IntervalIntegrable φ volume R₁ R₂ :=
  (hφ.mono fun t (ht : t ∈ uIcc R₁ R₂) =>
    (show t ∈ Ici (a / 2) from le_trans (le_inf h₁ h₂) ht.1)).intervalIntegrable

/-- `∂_R s = 1/D_y`. -/
lemma hasDerivAt_travelY_R {a y R : ℝ} (ha : 0 < a) (hy : y ∈ YD a) (hR : a / 2 < R) :
    HasDerivAt (travelY a y) (1 / DY a y R) R := by
  have hc := continuousOn_invDY ha hy
  apply intervalIntegral.integral_hasDerivAt_right
  · exact intervalIntegrable_half hc (by linarith) hR.le
  · exact (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi R hR
  · exact hc.continuousAt (Ici_mem_nhds hR)

/-- `∂_y Q_y^{-1/2} = f/(2t²D_y³)`. -/
lemma hasDerivAt_invDY_y {a y t : ℝ} (ht : t ≠ 0) (hQ : 0 < QY a y t) :
    HasDerivAt (fun y => 1 / DY a y t) (lDensY a y t / 2) y := by
  have hQd : HasDerivAt (fun y => QY a y t) (-(f a t / t ^ 2)) y := by
    have := ((hasDerivAt_id y).const_mul (f a t / t ^ 2)).const_sub 1
    unfold QY
    convert this using 1
    · funext y; simp only [id]; ring
    · ring
  have hs := (Real.hasDerivAt_sqrt hQ.ne').comp y hQd
  have hD : 0 < Real.sqrt (QY a y t) := Real.sqrt_pos.2 hQ
  have h := hs.inv hD.ne'
  have e1 : (fun y => 1 / DY a y t) =
      fun y => (((fun x => Real.sqrt x) ∘ fun y => QY a y t) y)⁻¹ := by
    funext y; simp [DY]
  rw [e1]
  refine h.congr_deriv ?_
  have hsq : Real.sqrt (QY a y t) ^ 2 = QY a y t := Real.sq_sqrt hQ.le
  simp only [Function.comp, lDensY, DY]
  rw [hsq, show Real.sqrt (QY a y t) ^ 3 = QY a y t * Real.sqrt (QY a y t) by
    rw [pow_succ, hsq]]
  field_simp

/-- **The impact derivative of the travel time**: `∂_y s(y, R) = l(y, R)/2`. -/
theorem hasDerivAt_travelY_y {a y₀ R : ℝ} (ha : 0 < a) (hy : y₀ ∈ YD a) (hR : a / 2 ≤ R) :
    HasDerivAt (fun y => travelY a y R) (lkerY a y₀ R / 2) y₀ := by
  set δ := qlow a y₀ / 2 with hδdef
  have hδ : 0 < δ := half_pos (qlow_pos ha hy)
  set S : Set ℝ := YD a ∩ {y | δ < qlow a y} with hSdef
  have hSo : IsOpen S :=
    (isOpen_YD a).inter (isOpen_lt continuous_const (continuous_qlow a))
  have hy0S : y₀ ∈ S := ⟨hy, show δ < qlow a y₀ by rw [hδdef]; linarith [qlow_pos ha hy]⟩
  have hsub : uIoc a R ⊆ Ici (a / 2) := fun t ht =>
    le_trans (le_inf (by linarith) hR) (uIoc_subset_uIcc ht).1
  set C : ℝ := 2 / (a ^ 2 * Real.sqrt δ ^ 3) with hCdef
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := R) (F := fun y t => 1 / DY a y t)
    (F' := fun y t => lDensY a y t / 2) (x₀ := y₀) (s := S) (bound := fun _ => C)
    (hSo.mem_nhds hy0S) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · rw [show lkerY a y₀ R / 2 = ∫ t in a..R, lDensY a y₀ t / 2 by
      rw [intervalIntegral.integral_div]; rfl]
    exact key.2
  · filter_upwards [hSo.mem_nhds hy0S] with y hyS
    exact ((continuousOn_invDY ha hyS.1).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact intervalIntegrable_half (continuousOn_invDY ha hy) (by linarith) hR
  · exact (((continuousOn_lDensY ha hy).div_const 2).mono hsub).aestronglyMeasurable
      measurableSet_uIoc
  · refine Eventually.of_forall fun t ht y hyS => ?_
    have ht' : a / 2 ≤ t := hsub ht
    have ht0 : 0 < t := lt_of_lt_of_le (half_pos ha) ht'
    have hQ : δ ≤ QY a y t := le_trans hyS.2.le (QY_ge_qlow ha ht')
    have hsq : Real.sqrt δ ≤ DY a y t := Real.sqrt_le_sqrt hQ
    have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
    have hfabs : |f a t| ≤ 1 := by
      unfold f
      have h1 : a / t ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
      have h2 : 0 < a / t := by positivity
      rw [abs_le]; constructor <;> linarith
    have ht2 : a ^ 2 / 4 ≤ t ^ 2 := by nlinarith
    have hD := DY_pos ha hyS.1 ht'
    have h3 : Real.sqrt δ ^ 3 ≤ DY a y t ^ 3 := pow_le_pow_left₀ hsδ.le hsq 3
    have hden : 0 < t ^ 2 * DY a y t ^ 3 := by positivity
    have hden' : a ^ 2 * Real.sqrt δ ^ 3 / 4 ≤ t ^ 2 * DY a y t ^ 3 := by
      have := mul_le_mul ht2 h3 (by positivity) (by positivity)
      linarith
    have hpos : 0 < a ^ 2 * Real.sqrt δ ^ 3 / 4 := by positivity
    rw [Real.norm_eq_abs, lDensY, abs_div, abs_div, abs_of_pos hden, abs_two]
    calc |f a t| / (t ^ 2 * DY a y t ^ 3) / 2 ≤ 1 / (t ^ 2 * DY a y t ^ 3) / 2 := by gcongr
      _ ≤ 1 / (a ^ 2 * Real.sqrt δ ^ 3 / 4) / 2 := by gcongr
      _ = C := by rw [hCdef]; field_simp; ring
  · refine Eventually.of_forall fun t ht y hyS => ?_
    have ht' : a / 2 ≤ t := hsub ht
    exact hasDerivAt_invDY_y (lt_of_lt_of_le (half_pos ha) ht').ne' (QY_pos ha hyS.1 ht')


/-! ## 4. The canonical comparison ray -/

/-- **The canonical comparison ray** `R_y`: the inverse of the travel time `s(y, ·)` on
`(a/2, ∞)`. -/
def rayY (a y : ℝ) : ℝ → ℝ := Function.invFunOn (travelY a y) (Ioi (a / 2))

lemma travelY_self (a y : ℝ) : travelY a y a = 0 := by simp [travelY]

lemma abs_f_le_one {a t : ℝ} (ha : 0 < a) (ht : a / 2 ≤ t) : |f a t| ≤ 1 := by
  have ht0 : 0 < t := lt_of_lt_of_le (half_pos ha) ht
  unfold f
  have h1 : a / t ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
  have h2 : 0 < a / t := by positivity
  rw [abs_le]; constructor <;> linarith

/-- `Q_y ≤ 1 + 4|y|/a²` on `R ≥ a/2`. -/
lemma QY_le {a y t : ℝ} (ha : 0 < a) (ht : a / 2 ≤ t) : QY a y t ≤ 1 + 4 * |y| / a ^ 2 := by
  have ht0 : 0 < t := lt_of_lt_of_le (half_pos ha) ht
  have hf := abs_f_le_one ha ht
  have ht2 : a ^ 2 / 4 ≤ t ^ 2 := by nlinarith
  unfold QY
  have h1 : -(f a t * y / t ^ 2) ≤ |f a t * y / t ^ 2| := neg_le_abs _
  have h2 : |f a t * y / t ^ 2| ≤ 4 * |y| / a ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < t ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : |f a t| * |y| ≤ |y| := by
      have := mul_le_mul_of_nonneg_right hf (abs_nonneg y); linarith
    nlinarith [abs_nonneg y, abs_nonneg (f a t)]
  linarith

section Ray

variable {a y : ℝ} (ha : 0 < a) (hy : y ∈ YD a)
include ha hy

lemma continuousOn_travelY : ContinuousOn (travelY a y) (Ici (a / 2)) := by
  have hδ : 0 < qlow a y := qlow_pos ha hy
  have hc : Continuous (Gc a (qlow a y) y) :=
    (continuous_Gc ha hδ : Continuous (Function.uncurry (Gc a (qlow a y)))).uncurry_left y
  have hP : Continuous fun R => ∫ t in a..R, Gc a (qlow a y) y t :=
    intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) a
  refine hP.continuousOn.congr fun R (hR : a / 2 ≤ R) => ?_
  exact travelY_eq_Gc ha hR le_rfl

lemma strictMonoOn_travelY : StrictMonoOn (travelY a y) (Ici (a / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuousOn_travelY ha hy) ?_
  intro R hR
  rw [interior_Ici] at hR
  rw [(hasDerivAt_travelY_R ha hy hR).deriv]
  exact one_div_pos.2 (DY_pos ha hy hR.le)

lemma tendsto_travelY : Tendsto (travelY a y) atTop atTop := by
  set c := 1 / Real.sqrt (1 + 4 * |y| / a ^ 2) with hcdef
  have hc : 0 < c := one_div_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hlin : Tendsto (fun R : ℝ => c * (R - a)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-a) tendsto_id).const_mul_atTop hc |>.congr
      fun R => by simp [sub_eq_add_neg]
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop a] with R hR
  have hle : ∫ _t in a..R, c ≤ travelY a y R := by
    refine intervalIntegral.integral_mono_on hR intervalIntegrable_const
      (intervalIntegrable_half (continuousOn_invDY ha hy) (by linarith) (by linarith))
      fun t ht => ?_
    have ht' : a / 2 ≤ t := by linarith [ht.1]
    have hD := DY_pos ha hy ht'
    rw [hcdef]
    exact one_div_le_one_div_of_le hD (Real.sqrt_le_sqrt (QY_le ha ht'))
  simpa [mul_comm] using hle

lemma image_travelY : travelY a y '' Ioi (a / 2) = Ioi (travelY a y (a / 2)) :=
  ContinuousOn.image_Ioi_of_strictMonoOn (continuousOn_travelY ha hy)
    (strictMonoOn_travelY ha hy) (tendsto_travelY ha hy)

lemma travelY_half_neg : travelY a y (a / 2) < 0 := by
  have := strictMonoOn_travelY ha hy (show a / 2 ∈ Ici (a / 2) from le_rfl)
    (show a ∈ Ici (a / 2) from by simp only [mem_Ici]; linarith) (by linarith)
  rwa [travelY_self] at this

/-- **The defining property of the canonical ray.** -/
lemma rayY_spec {s : ℝ} (hs : travelY a y (a / 2) < s) :
    a / 2 < rayY a y s ∧ travelY a y (rayY a y s) = s := by
  have hs' : s ∈ travelY a y '' Ioi (a / 2) := by rw [image_travelY ha hy]; exact hs
  exact Function.invFunOn_pos hs'

lemma rayY_travelY {R : ℝ} (hR : a / 2 < R) : rayY a y (travelY a y R) = R :=
  ((strictMonoOn_travelY ha hy).mono Ioi_subset_Ici_self).injOn.leftInvOn_invFunOn hR

lemma rayY_zero : rayY a y 0 = a := by
  have := rayY_travelY ha hy (show a / 2 < a by linarith)
  rwa [travelY_self] at this

/-- Order comparison through the travel time. -/
lemma lt_rayY_iff {s R : ℝ} (hs : travelY a y (a / 2) < s) (hR : a / 2 ≤ R) :
    R < rayY a y s ↔ travelY a y R < s := by
  obtain ⟨h1, h2⟩ := rayY_spec ha hy hs
  conv_rhs => rw [← h2]
  exact ((strictMonoOn_travelY ha hy).lt_iff_lt hR (le_of_lt h1)).symm

lemma rayY_lt_iff {s R : ℝ} (hs : travelY a y (a / 2) < s) (hR : a / 2 ≤ R) :
    rayY a y s < R ↔ s < travelY a y R := by
  obtain ⟨h1, h2⟩ := rayY_spec ha hy hs
  conv_rhs => rw [← h2]
  exact ((strictMonoOn_travelY ha hy).lt_iff_lt (le_of_lt h1) hR).symm

lemma a_le_rayY {s : ℝ} (hs : 0 ≤ s) : a ≤ rayY a y s := by
  have hs' : travelY a y (a / 2) < s := lt_of_lt_of_le (travelY_half_neg ha hy) hs
  by_contra h
  push Not at h
  have := (rayY_lt_iff ha hy hs' (by linarith)).1 h
  rw [travelY_self] at this
  linarith

lemma a_lt_rayY {s : ℝ} (hs : 0 < s) : a < rayY a y s := by
  have hs' : travelY a y (a / 2) < s := lt_trans (travelY_half_neg ha hy) hs
  exact (lt_rayY_iff ha hy hs' (by linarith)).2 (by rw [travelY_self]; exact hs)

end Ray

/-- **Joint continuity of the canonical rays** in `(y, s)`. -/
theorem continuousAt_rayY {a y₀ s₀ : ℝ} (ha : 0 < a) (hy : y₀ ∈ YD a)
    (hs : travelY a y₀ (a / 2) < s₀) :
    ContinuousAt (fun p : ℝ × ℝ => rayY a p.1 p.2) (y₀, s₀) := by
  obtain ⟨hR1, hR2⟩ := rayY_spec ha hy hs
  set R₀ := rayY a y₀ s₀ with hR₀
  -- an interior comparison radius `l' ∈ (a/2, R₀)`
  set l' := (a / 2 + R₀) / 2 with hl'
  have hl1 : a / 2 < l' := by rw [hl']; linarith
  have hl2 : l' < R₀ := by rw [hl']; linarith
  have hYD : ∀ᶠ p : ℝ × ℝ in 𝓝 (y₀, s₀), p.1 ∈ YD a :=
    continuousAt_fst.eventually ((isOpen_YD a).mem_nhds hy)
  -- `s(y, R) < s` eventually, for a fixed `R ∈ (a/2, R₀)`
  have hbelow : ∀ R, a / 2 < R → R < R₀ →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (y₀, s₀), travelY a p.1 R < p.2 := fun R hR hRR => by
    have hlt : travelY a y₀ R < s₀ := by
      rw [← hR2]; exact strictMonoOn_travelY ha hy hR.le hR1.le hRR
    have hc : ContinuousAt (fun p : ℝ × ℝ => travelY a p.1 R - p.2) (y₀, s₀) :=
      ((continuousAt_travelY ha hy hR).comp_of_eq
        (continuousAt_fst.prodMk (continuousAt_const (y := R))) rfl).sub continuousAt_snd
    filter_upwards [hc.eventually (gt_mem_nhds (show travelY a y₀ R - s₀ < 0 by linarith))]
      with p hp
    linarith
  have hrange : ∀ᶠ p : ℝ × ℝ in 𝓝 (y₀, s₀), travelY a p.1 (a / 2) < p.2 := by
    filter_upwards [hbelow l' hl1 hl2, hYD] with p hp hpy
    exact lt_trans (strictMonoOn_travelY ha hpy le_rfl hl1.le hl1) hp
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro l hl
    set m := max l l' with hm
    have hm1 : a / 2 < m := lt_of_lt_of_le hl1 (le_max_right _ _)
    have hm2 : m < R₀ := max_lt hl hl2
    filter_upwards [hbelow m hm1 hm2, hYD, hrange] with p hp hpy hpr
    exact lt_of_le_of_lt (le_max_left _ _) ((lt_rayY_iff ha hpy hpr hm1.le).2 hp)
  · intro u hu
    have hu1 : a / 2 < u := lt_trans hR1 hu
    have hgt : s₀ < travelY a y₀ u := by
      rw [← hR2]; exact strictMonoOn_travelY ha hy hR1.le hu1.le hu
    have hc : ContinuousAt (fun p : ℝ × ℝ => travelY a p.1 u - p.2) (y₀, s₀) :=
      ((continuousAt_travelY ha hy hu1).comp_of_eq
        (continuousAt_fst.prodMk (continuousAt_const (y := u))) rfl).sub continuousAt_snd
    filter_upwards [hc.eventually (lt_mem_nhds (show 0 < travelY a y₀ u - s₀ by linarith)),
      hYD, hrange] with p hp hpy hpr
    exact (rayY_lt_iff ha hpy hpr hu1.le).2 (by linarith)

/-- The canonical ray is continuous in `s`. -/
lemma continuousAt_rayY_s {a y s₀ : ℝ} (ha : 0 < a) (hy : y ∈ YD a)
    (hs : travelY a y (a / 2) < s₀) : ContinuousAt (rayY a y) s₀ := by
  have h := (continuousAt_rayY ha hy hs).comp_of_eq
    ((continuousAt_const (y := y)).prodMk continuousAt_id) rfl
  simpa only [Function.comp_def, id] using h

/-- The canonical ray solves `R' = D_y(R)`. -/
lemma hasDerivAt_rayY_s {a y s : ℝ} (ha : 0 < a) (hy : y ∈ YD a)
    (hs : travelY a y (a / 2) < s) : HasDerivAt (rayY a y) (DY a y (rayY a y s)) s := by
  obtain ⟨h1, _⟩ := rayY_spec ha hy hs
  have hD := DY_pos ha hy h1.le
  have hev : ∀ᶠ t in 𝓝 s, travelY a y (rayY a y t) = t := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (rayY_spec ha hy ht).2
  have h := HasDerivAt.of_local_left_inverse (continuousAt_rayY_s ha hy hs)
    (hasDerivAt_travelY_R ha hy h1) (one_div_ne_zero hD.ne') hev
  simpa using h

/-- **The canonical ray is a comparison ray** (`eq:ray`): for `0 ≤ d < d_c(a)`, `R_{d²}` starts
on the horizon and solves `R' = D(R)` on `[0, ∞)`. -/
theorem isRay_rayY {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) :
    IsRay a d (rayY a (d ^ 2)) := by
  have hy : d ^ 2 ∈ YD a := by
    refine ⟨by nlinarith [sq_nonneg a], ?_⟩
    have := dc_pos ha
    nlinarith
  refine ⟨ha, hd0, hd, fun s hs => a_le_rayY ha hy hs, fun s hs => ?_⟩
  exact hasDerivAt_rayY_s ha hy (lt_of_lt_of_le (travelY_half_neg ha hy) hs)

lemma rayY_zero' {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) :
    rayY a (d ^ 2) 0 = a := by
  have hy : d ^ 2 ∈ YD a := by
    refine ⟨by nlinarith [sq_nonneg a], ?_⟩
    have := dc_pos ha
    nlinarith
  exact rayY_zero ha hy


/-! ## 5. The impact derivative of the ray: `∂_y R = -D l/2` (`eq:impactder`) -/

/-- The increment of the travel time across radii, at a fixed impact. -/
lemma travelY_sub {a y R₁ R₂ : ℝ} (ha : 0 < a) (hy : y ∈ YD a) (h₁ : a / 2 ≤ R₁)
    (h₂ : a / 2 ≤ R₂) : travelY a y R₂ - travelY a y R₁ = ∫ t in R₁..R₂, 1 / DY a y t := by
  unfold travelY
  rw [intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_half (continuousOn_invDY ha hy) (by linarith) h₂)
    (intervalIntegrable_half (continuousOn_invDY ha hy) (by linarith) h₁)]

/-- The scalar estimate behind the implicit differentiation of the ray. -/
lemma implicit_bound {g₀ P c ε Δ E₁ e₂ dy dR : ℝ} (hg : 0 < g₀) (hc : 0 < c) (hε : 0 ≤ ε)
    (hε1 : ε ≤ g₀ / 2) (hε2 : ε ≤ c * g₀ ^ 2 / (4 * (|P| + 1)))
    (hΔ : g₀ * Δ = -E₁ - e₂) (hdR : dR = Δ - dy * P / g₀) (hE₁ : |E₁| ≤ ε * |dR|)
    (he₂ : |e₂| ≤ c * g₀ / 4 * |dy|) : |Δ| ≤ c * |dy| := by
  have hRR : |dR| ≤ |Δ| + |dy| * (|P| / g₀) := by
    rw [hdR]
    calc |Δ - dy * P / g₀| ≤ |Δ| + |dy * P / g₀| := abs_sub _ _
      _ = |Δ| + |dy| * (|P| / g₀) := by
        rw [abs_div, abs_mul, abs_of_pos hg]; ring
  have hεP : ε * (|P| / g₀) ≤ c * g₀ / 4 := by
    have h1 : ε * (|P| / g₀) ≤ c * g₀ ^ 2 / (4 * (|P| + 1)) * (|P| / g₀) :=
      mul_le_mul_of_nonneg_right hε2 (by positivity)
    have h2 : c * g₀ ^ 2 / (4 * (|P| + 1)) * (|P| / g₀) = c * g₀ / 4 * (|P| / (|P| + 1)) := by
      field_simp
    have h3 : |P| / (|P| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ c * g₀ / 4)
    linarith
  have h1 : g₀ * |Δ| = |E₁ + e₂| := by
    rw [← abs_of_pos hg, ← abs_mul, hΔ, show -E₁ - e₂ = -(E₁ + e₂) by ring, abs_neg]
  have h2 : |E₁ + e₂| ≤ |E₁| + |e₂| := abs_add_le _ _
  have h3 : ε * |dR| ≤ ε * |Δ| + ε * (|P| / g₀) * |dy| := by
    have := mul_le_mul_of_nonneg_left hRR hε
    linarith
  have h4 : ε * (|P| / g₀) * |dy| ≤ c * g₀ / 4 * |dy| :=
    mul_le_mul_of_nonneg_right hεP (abs_nonneg _)
  have h5 : ε * |Δ| ≤ g₀ / 2 * |Δ| := mul_le_mul_of_nonneg_right hε1 (abs_nonneg Δ)
  have hfin : g₀ / 2 * |Δ| ≤ g₀ / 2 * (c * |dy|) := by linarith
  exact le_of_mul_le_mul_left hfin (half_pos hg)

/-- **The impact derivative of the canonical ray** (`eq:impactder`):
`∂_y R_y(s) = -D_y(R) l(y, R)/2`, i.e. `∂_d R = -d D l`. -/
theorem hasDerivAt_rayY_y {a y₀ s : ℝ} (ha : 0 < a) (hy : y₀ ∈ YD a)
    (hs : travelY a y₀ (a / 2) < s) :
    HasDerivAt (fun y => rayY a y s)
      (-(DY a y₀ (rayY a y₀ s) * lkerY a y₀ (rayY a y₀ s) / 2)) y₀ := by
  obtain ⟨hR1, hR2⟩ := rayY_spec ha hy hs
  generalize hR₀ : rayY a y₀ s = R₀ at hR1 hR2 ⊢
  have hD₀ := DY_pos ha hy hR1.le
  have hg₀pos : 0 < 1 / DY a y₀ R₀ := one_div_pos.2 hD₀
  have hφc : ContinuousAt (fun y => rayY a y s) y₀ := by
    have h := (continuousAt_rayY ha hy hs).comp_of_eq
      (continuousAt_id.prodMk (continuousAt_const (y := s))) rfl
    simpa only [Function.comp_def, id] using h
  have hP : HasDerivAt (fun y => travelY a y R₀) (lkerY a y₀ R₀ / 2) y₀ :=
    hasDerivAt_travelY_y ha hy hR1.le
  have hYD : ∀ᶠ y in 𝓝 y₀, y ∈ YD a := (isOpen_YD a).mem_nhds hy
  have hrange : ∀ᶠ y in 𝓝 y₀, travelY a y (a / 2) < s := by
    have hl1 : a / 2 < (a / 2 + R₀) / 2 := by linarith
    have hl2 : (a / 2 + R₀) / 2 < R₀ := by linarith
    have hlt : travelY a y₀ ((a / 2 + R₀) / 2) < s := by
      rw [← hR2]; exact strictMonoOn_travelY ha hy hl1.le hR1.le hl2
    have hc : ContinuousAt (fun y => travelY a y ((a / 2 + R₀) / 2)) y₀ :=
      (continuousAt_travelY ha hy hl1).comp_of_eq
        (continuousAt_id.prodMk (continuousAt_const (y := (a / 2 + R₀) / 2))) rfl
    filter_upwards [hc.eventually (gt_mem_nhds hlt), hYD] with y hy1 hy2
    exact lt_trans (strictMonoOn_travelY ha hy2 le_rfl hl1.le hl1) hy1
  have hsol : ∀ᶠ y in 𝓝 y₀, y ∈ YD a ∧ a / 2 < rayY a y s ∧ travelY a y (rayY a y s) = s := by
    filter_upwards [hYD, hrange] with y hy1 hy2
    exact ⟨hy1, rayY_spec ha hy1 hy2⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have he₂ := (hasDerivAt_iff_isLittleO.1 hP)
  rw [Asymptotics.isLittleO_iff] at he₂
  have hc' : 0 < c * (1 / DY a y₀ R₀) / 4 := by positivity
  have hE2 := he₂ hc'
  set g₀ := 1 / DY a y₀ R₀ with hg₀
  set P := lkerY a y₀ R₀ / 2 with hPdef
  set ε := min (g₀ / 2) (c * g₀ ^ 2 / (4 * (|P| + 1))) with hεdef
  have hε : 0 < ε := lt_min (half_pos hg₀pos) (by positivity)
  obtain ⟨η, hη, hηb⟩ := Metric.continuousAt_iff.1 (continuousAt_invDY_joint ha hy hR1.le) ε hε
  have hnear : ∀ᶠ y in 𝓝 y₀, |y - y₀| < η ∧ |rayY a y s - R₀| < η := by
    have h1 : ∀ᶠ y in 𝓝 y₀, |y - y₀| < η := by
      filter_upwards [Metric.ball_mem_nhds y₀ hη] with y hy'
      simpa [Real.dist_eq] using hy'
    have h2 : ∀ᶠ y in 𝓝 y₀, |rayY a y s - R₀| < η := by
      have hφc' : Tendsto (fun y => rayY a y s) (𝓝 y₀) (𝓝 R₀) := by rw [← hR₀]; exact hφc
      filter_upwards [hφc'.eventually (Metric.ball_mem_nhds R₀ hη)] with y hy'
      simpa [Real.dist_eq] using hy'
    exact h1.and h2
  filter_upwards [hsol, hnear, hE2] with y ⟨hyY, hRy, hTy⟩ ⟨hyη, hRη⟩ he
  generalize hRdef : rayY a y s = R at hRy hTy hRη ⊢
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hR₀]
  have hsplit := travelY_sub ha hyY hR1.le hRy.le
  have hint : ∫ t in R₀..R, 1 / DY a y t = g₀ * (R - R₀) + ∫ t in R₀..R, (1 / DY a y t - g₀) := by
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_half (continuousOn_invDY ha hyY) hR1.le hRy.le) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hE₁b : |∫ t in R₀..R, (1 / DY a y t - g₀)| ≤ ε * |R - R₀| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := R₀) (b := R) (C := ε)
      (f := fun t => 1 / DY a y t - g₀) fun t ht => by
        have ht' : |t - R₀| < η := by
          have h1 := uIoc_subset_uIcc ht
          have hb := abs_lt.1 hRη
          rcases le_total R₀ R with h | h
          · rw [uIcc_of_le h] at h1
            rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]
          · rw [uIcc_of_ge h] at h1
            rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]
        have hd : dist (y, t) (y₀, R₀) < η := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨hyη, ht'⟩
        have := hηb hd
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]; exact this.le
    rw [Real.norm_eq_abs] at this
    exact this
  have hkey : g₀ * (R - R₀) + (∫ t in R₀..R, (1 / DY a y t - g₀)) +
      (travelY a y R₀ - travelY a y₀ R₀) = 0 := by
    have : travelY a y R - travelY a y₀ R₀ = 0 := by rw [hTy, hR2]; ring
    linarith [hsplit, hint]
  have h1 : g₀ * DY a y₀ R₀ = 1 := by rw [hg₀]; field_simp
  refine implicit_bound (g₀ := g₀) (P := P) (ε := ε)
    (E₁ := ∫ t in R₀..R, (1 / DY a y t - g₀))
    (e₂ := travelY a y R₀ - travelY a y₀ R₀ - (y - y₀) * P) (dR := R - R₀)
    hg₀pos hc hε.le (min_le_left _ _) (min_le_right _ _) ?_ ?_ hE₁b he
  · linear_combination hkey + (y - y₀) * (lkerY a y₀ R₀ / 2) * h1 - (y - y₀) * hPdef
  · have : DY a y₀ R₀ = 1 / g₀ := by rw [hg₀]; field_simp
    rw [this, hPdef]; field_simp; ring

end

end NullPenrose.RayFamily
