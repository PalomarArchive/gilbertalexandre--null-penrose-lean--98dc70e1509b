module

public import NullPenrose.Schwarzschild

/-!
# Layer 2b: the Picone identity (Section 4.3, proof of Theorem 8)

Along a comparison ray, with `h₀ = r√f`, `δ = h₀'/h₀ - g'/g` and focusing
`r'' = (-σ² - j) r`, the potential of the Picone integration by parts is
`δ² - (f/h₀²)(h₀²δ/f)' - σ² = j + (3/4)((f'/f)² + d²k²/f)`.
We prove this pointwise identity, its total-derivative form for a complex test field `Y₀`
(non-negative bulk plus the boundary flux `[δ |Y₀|²/f]`), the integrated identity, and the
evaluation of the boundary flux at both ends of the ray.
-/

@[expose] public section

namespace NullPenrose.Picone

noncomputable section

open Real Complex MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild

variable {a d : ℝ} {R : ℝ → ℝ} (hr : IsRay a d R)

/-! ## Ray notation -/

/-- `f` along the ray. -/
def F (a : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := f a (R s)
/-- `f' = k g` along the ray. -/
def F1 (a d : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := k a (R s) * g a d (R s)
/-- `f'' = 2U - (3/2) d² k²` along the ray. -/
def F2 (a d : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := 2 * U a d (R s) - 3 / 2 * d ^ 2 * k a (R s) ^ 2
/-- `g` along the ray. -/
def G (a d : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := g a d (R s)
/-- `g' = 1 - k d²/2` along the ray. -/
def G1 (a d : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := 1 - k a (R s) * d ^ 2 / 2

/-- `h₀ = r √f`. -/
def h0 (a : ℝ) (R r : ℝ → ℝ) (s : ℝ) : ℝ := r s * Real.sqrt (F a R s)

/-- `δ = h₀'/h₀ - g'/g = r'/r + f'/(2f) - g'/g`. -/
def δ (a d : ℝ) (R r r₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  r₁ s / r s + F1 a d R s / (2 * F a R s) - G1 a d R s / G a d R s

/-- `δ'`. -/
def δ1 (a d : ℝ) (R r r₁ r₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (r₂ s * r s - r₁ s * r₁ s) / r s ^ 2 +
    (F2 a d R s * (2 * F a R s) - F1 a d R s * (2 * F1 a d R s)) / (2 * F a R s) ^ 2 -
    (lam a d (R s) * G a d R s * G a d R s - G1 a d R s * G1 a d R s) / G a d R s ^ 2

/-- `(h₀² δ / f)' = (r² δ)' = 2 r r' δ + r² δ'`. -/
def Ψ1 (a d : ℝ) (R r r₁ r₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * r s * r₁ s * δ a d R r r₁ s + r s ^ 2 * δ1 a d R r r₁ r₂ s

include hr

lemma G_pos {s : ℝ} (hs : 0 ≤ s) : 0 < G a d R s := mul_pos (hr.R_pos hs) (hr.D_pos' hs)

omit hr in
lemma G_pos_at (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) {s : ℝ} (hge : a ≤ R s) :
    0 < G a d R s :=
  mul_pos (lt_of_lt_of_le ha hge) (D_pos ha hd0 hd hge)

omit hr in
lemma hasDerivAt_δ_at (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) {r r₁ r₂ : ℝ → ℝ} {s : ℝ}
    (hge : a ≤ R s) (hR : HasDerivAt R (D a d (R s)) s) (hr0 : HasDerivAt r (r₁ s) s)
    (hr1 : HasDerivAt r₁ (r₂ s) s) (hf : 0 < F a R s) (hrs : 0 < r s) :
    HasDerivAt (δ a d R r r₁) (δ1 a d R r r₁ r₂ s) s := by
  have h1 := hr1.div hr0 hrs.ne'
  have h2 := (hasDerivAt_f'_U_at ha hd0 hd hge hR).div
    ((hasDerivAt_f_at ha hge hR).const_mul 2) (by positivity : (2 * F a R s) ≠ 0)
  have h3 := (hasDerivAt_g'_at ha hge hR).div (hasDerivAt_g_at ha hd0 hd hge hR)
    (G_pos_at ha hd0 hd hge).ne'
  have := (h1.add h2).sub h3
  unfold δ δ1 F F1 F2 G G1
  convert this using 1

variable {r r₁ r₂ : ℝ → ℝ} (hr0 : ∀ s, 0 ≤ s → HasDerivAt r (r₁ s) s)
  (hr1 : ∀ s, 0 ≤ s → HasDerivAt r₁ (r₂ s) s)

include hr0 hr1 in
theorem hasDerivAt_δ {s : ℝ} (hs : 0 ≤ s) (hf : 0 < F a R s) (hrs : 0 < r s) :
    HasDerivAt (δ a d R r r₁) (δ1 a d R r r₁ r₂ s) s :=
  hasDerivAt_δ_at hr.ha hr.hd0 hr.hd (hr.hge s hs) (hr.hderiv s hs) (hr0 s hs) (hr1 s hs) hf hrs

include hr0 hr1 in
theorem hasDerivAt_rsq_δ {s : ℝ} (hs : 0 ≤ s) (hf : 0 < F a R s) (hrs : 0 < r s) :
    HasDerivAt (fun s => r s ^ 2 * δ a d R r r₁ s) (Ψ1 a d R r r₁ r₂ s) s := by
  have := ((hr0 s hs).pow 2).mul (hasDerivAt_δ hr hr0 hr1 hs hf hrs)
  unfold Ψ1
  convert this using 1
  simp only [Pi.pow_apply]; push_cast; ring

include hr0 hr1 in
/-- `h₀²δ/f = r²δ` near any point with `f > 0`, so `(h₀²δ/f)' = Ψ₁`. -/
theorem hasDerivAt_h0sq_δ_div_f {s : ℝ} (hs : 0 ≤ s) (hf : 0 < F a R s) (hrs : 0 < r s) :
    HasDerivAt (fun s => h0 a R r s ^ 2 * δ a d R r r₁ s / F a R s) (Ψ1 a d R r r₁ r₂ s) s := by
  refine (hasDerivAt_rsq_δ hr hr0 hr1 hs hf hrs).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (F a R) s := (hr.hasDerivAt_f hs).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hf)] with t ht
  unfold h0
  rw [mul_pow, Real.sq_sqrt ht.le]
  field_simp

omit hr in
/-- `h₀' = r'√f + r f'/(2√f)` and hence `h₀'/h₀ = r'/r + f'/(2f)`. -/
theorem hasDerivAt_h0 (hr : IsRay a d R) (hr0 : ∀ s, 0 ≤ s → HasDerivAt r (r₁ s) s) {s : ℝ}
    (hs : 0 ≤ s) (hf : 0 < F a R s) :
    HasDerivAt (h0 a R r)
      (r₁ s * Real.sqrt (F a R s) + r s * (F1 a d R s / (2 * Real.sqrt (F a R s)))) s := by
  have hsq := (Real.hasDerivAt_sqrt hf.ne').comp s (hr.hasDerivAt_f hs)
  have := (hr0 s hs).mul hsq
  unfold h0 F1
  convert this using 1
  · funext t; rfl
  · simp only [Function.comp_apply]; ring

omit hr in
theorem picone_pointwise_at (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) {σ2 j : ℝ → ℝ} {s : ℝ}
    (hge : a ≤ R s) (hf : 0 < F a R s) (hrs : 0 < r s)
    (hfocus : r₂ s = (-σ2 s - j s) * r s) :
    δ a d R r r₁ s ^ 2 - F a R s / h0 a R r s ^ 2 * Ψ1 a d R r r₁ r₂ s - σ2 s =
      j s + 3 / 4 * ((F1 a d R s / F a R s) ^ 2 + d ^ 2 * k a (R s) ^ 2 / F a R s) := by
  have hg := G_pos_at ha hd0 hd hge
  have hh : h0 a R r s ^ 2 = r s ^ 2 * F a R s := by
    unfold h0; rw [mul_pow, Real.sq_sqrt hf.le]
  rw [hh]
  unfold Ψ1 δ δ1 F2
  rw [hfocus]
  have hU : U a d (R s) = F a R s * lam a d (R s) - k a (R s) * G1 a d R s := by
    unfold U F G1; ring
  rw [hU]
  unfold F1 G
  have hg' : 0 < g a d (R s) := hg
  field_simp
  ring

/-- The pointwise Picone potential (Section 4.3, proof of Theorem 8):
`δ² - (f/h₀²)(h₀²δ/f)' - σ² = j + (3/4)((f'/f)² + d²k²/f)` under focusing
`r'' = (-σ² - j) r`. -/
theorem picone_pointwise {σ2 j : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hf : 0 < F a R s) (hrs : 0 < r s)
    (hfocus : r₂ s = (-σ2 s - j s) * r s) :
    δ a d R r r₁ s ^ 2 - F a R s / h0 a R r s ^ 2 * Ψ1 a d R r r₁ r₂ s - σ2 s =
      j s + 3 / 4 * ((F1 a d R s / F a R s) ^ 2 + d ^ 2 * k a (R s) ^ 2 / F a R s) :=
  picone_pointwise_at hr.ha hr.hd0 hr.hd (hr.hge s hs) hf hrs hfocus

/-! ## Total-derivative form for a complex test field -/

omit hr in
lemma hasDerivAt_normSq {Y : ℝ → ℂ} {Y' : ℂ} {s : ℝ} (hY : HasDerivAt Y Y' s) :
    HasDerivAt (fun s => normSq (Y s)) (2 * ((starRingEnd ℂ) (Y s) * Y').re) s := by
  have h := hY.norm_sq
  convert h using 1
  · funext t; rw [Complex.sq_norm]
  · rw [Complex.inner, mul_comm Y']

omit hr in
/-- The algebraic splitting `|(∂ - iω - γ)Y|² = h₀²|𝔇(Y/h₀)|² + 2δ(Re(Ȳ Y') - (h₀'/h₀)|Y|²)
+ δ²|Y|²` with `δ = h₀'/h₀ - γ`. -/
lemma normSq_split (Y Y' : ℂ) (h₀ h₀' ω γ : ℝ) (hh : h₀ ≠ 0) :
    normSq (Y' - I * ω * Y - γ * Y) =
      h₀ ^ 2 * normSq ((Y' - (h₀' / h₀ : ℝ) * Y) / h₀ - I * ω * Y / h₀) +
        2 * (h₀' / h₀ - γ) * (((starRingEnd ℂ) Y * Y').re - h₀' / h₀ * normSq Y) +
        (h₀' / h₀ - γ) ^ 2 * normSq Y := by
  simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- The Picone integrand `(1/f){|(𝔇 - g'/g)Y₀|² - σ²|Y₀|²}`. -/
def lhs (a d : ℝ) (R : ℝ → ℝ) (σ2 ω : ℝ → ℝ) (Y Y' : ℝ → ℂ) (s : ℝ) : ℝ :=
  (normSq (Y' s - I * ω s * Y s - (G1 a d R s / G a d R s : ℝ) * Y s) - σ2 s * normSq (Y s)) /
    F a R s

/-- `h₀'`. -/
def h0' (a d : ℝ) (R r r₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  r₁ s * Real.sqrt (F a R s) + r s * (F1 a d R s / (2 * Real.sqrt (F a R s)))

/-- The non-negative Picone bulk
`(h₀²/f)|𝔇(Y₀/h₀)|² + (|Y₀|²/f)(j + (3/4)((f'/f)² + d²k²/f))`. -/
def bulk (a d : ℝ) (R r r₁ : ℝ → ℝ) (j ω : ℝ → ℝ) (Y Y' : ℝ → ℂ) (s : ℝ) : ℝ :=
  h0 a R r s ^ 2 / F a R s *
      normSq ((Y' s - (h0' a d R r r₁ s / h0 a R r s : ℝ) * Y s) / h0 a R r s -
        I * ω s * Y s / h0 a R r s) +
    normSq (Y s) / F a R s *
      (j s + 3 / 4 * ((F1 a d R s / F a R s) ^ 2 + d ^ 2 * k a (R s) ^ 2 / F a R s))

/-- The boundary flux `δ|Y₀|²/f`. -/
def flux (a d : ℝ) (R r r₁ : ℝ → ℝ) (Y : ℝ → ℂ) (s : ℝ) : ℝ :=
  δ a d R r r₁ s / F a R s * normSq (Y s)

omit hr in
lemma h0'_div_h0_at {s : ℝ} (hf : 0 < F a R s) (hrs : 0 < r s) :
    h0' a d R r r₁ s / h0 a R r s = r₁ s / r s + F1 a d R s / (2 * F a R s) := by
  have hs : 0 < Real.sqrt (F a R s) := Real.sqrt_pos.2 hf
  have hsq : Real.sqrt (F a R s) ^ 2 = F a R s := Real.sq_sqrt hf.le
  unfold h0' h0
  conv_rhs => rw [← hsq]
  field_simp

omit hr in
lemma h0'_div_h0 {s : ℝ} (hf : 0 < F a R s) (hrs : 0 < r s) :
    h0' a d R r r₁ s / h0 a R r s = r₁ s / r s + F1 a d R s / (2 * F a R s) :=
  h0'_div_h0_at hf hrs

omit hr in
theorem picone_total_at (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a) {σ2 j ω : ℝ → ℝ}
    {Y Y' : ℝ → ℂ} {s : ℝ} (hge : a ≤ R s) (hR : HasDerivAt R (D a d (R s)) s)
    (hr0s : HasDerivAt r (r₁ s) s) (hr1s : HasDerivAt r₁ (r₂ s) s)
    (hf : 0 < F a R s) (hrs : 0 < r s) (hfocus : r₂ s = (-σ2 s - j s) * r s)
    (hY : HasDerivAt Y (Y' s) s) :
    HasDerivAt (flux a d R r r₁ Y) (lhs a d R σ2 ω Y Y' s - bulk a d R r r₁ j ω Y Y' s) s := by
  have hδ := hasDerivAt_δ_at ha hd0 hd hge hR hr0s hr1s hf hrs
  have hF := hasDerivAt_f_at ha hge hR
  have hP := hasDerivAt_normSq hY
  have hder := (hδ.div hF hf.ne').mul hP
  unfold flux
  convert hder using 1
  · funext t; rfl
  simp only [Pi.div_apply]
  have hh0 : 0 < h0 a R r s := mul_pos hrs (Real.sqrt_pos.2 hf)
  have hpic := picone_pointwise_at ha hd0 hd (σ2 := σ2) (j := j) (r₁ := r₁) (r₂ := r₂)
    hge hf hrs hfocus
  have hsplit := normSq_split (Y s) (Y' s) (h0 a R r s) (h0' a d R r r₁ s) (ω s)
    (G1 a d R s / G a d R s) hh0.ne'
  have hratio := h0'_div_h0_at (a := a) (d := d) (R := R) (r := r) (r₁ := r₁) hf hrs
  have hδdef : δ a d R r r₁ s = h0' a d R r r₁ s / h0 a R r s - G1 a d R s / G a d R s := by
    rw [hratio]; rfl
  have hh : h0 a R r s ^ 2 = r s ^ 2 * F a R s := by
    unfold h0; rw [mul_pow, Real.sq_sqrt hf.le]
  have e : F a R s / (r s ^ 2 * F a R s) *
      (2 * r s * r₁ s * δ a d R r r₁ s + r s ^ 2 * δ1 a d R r r₁ r₂ s) =
      2 * r₁ s * δ a d R r r₁ s / r s + δ1 a d R r r₁ r₂ s := by
    field_simp
  unfold Ψ1 at hpic
  rw [hh, e] at hpic
  unfold lhs bulk
  rw [hsplit, ← hδdef, hratio, hh]
  have hf' : 0 < f a (R s) := hf
  have hg' : 0 < g a d (R s) := G_pos_at ha hd0 hd hge
  unfold F F1 G at *
  rw [← sub_eq_zero]
  calc _ = normSq (Y s) / f a (R s) *
        ((δ a d R r r₁ s ^ 2 - (2 * r₁ s * δ a d R r r₁ s / r s + δ1 a d R r r₁ r₂ s) - σ2 s) -
          (j s + 3 / 4 * ((k a (R s) * g a d (R s) / f a (R s)) ^ 2 +
            d ^ 2 * k a (R s) ^ 2 / f a (R s)))) := by
        field_simp; ring
    _ = 0 := by rw [hpic, sub_self, mul_zero]

include hr0 hr1 in
/-- Total-derivative form of the Picone identity: `lhs = bulk + (δ|Y₀|²/f)'`. -/
theorem picone_total {σ2 j ω : ℝ → ℝ} {Y Y' : ℝ → ℂ} {s : ℝ} (hs : 0 ≤ s) (hf : 0 < F a R s)
    (hrs : 0 < r s) (hfocus : r₂ s = (-σ2 s - j s) * r s) (hY : HasDerivAt Y (Y' s) s) :
    HasDerivAt (flux a d R r r₁ Y) (lhs a d R σ2 ω Y Y' s - bulk a d R r r₁ j ω Y Y' s) s :=
  picone_total_at hr.ha hr.hd0 hr.hd (hr.hge s hs) (hr.hderiv s hs) (hr0 s hs) (hr1 s hs)
    hf hrs hfocus hY

omit hr in
/-- Non-negativity of the bulk when `j ≥ 0` and `f > 0`. -/
theorem bulk_nonneg {j ω : ℝ → ℝ} {Y Y' : ℝ → ℂ} {s : ℝ} (hf : 0 < F a R s) (hj : 0 ≤ j s) :
    0 ≤ bulk a d R r r₁ j ω Y Y' s := by
  unfold bulk
  have h1 : 0 ≤ h0 a R r s ^ 2 / F a R s := by positivity
  have h2 : 0 ≤ normSq (Y s) / F a R s := by have := normSq_nonneg (Y s); positivity
  have h3 : 0 ≤ j s + 3 / 4 * ((F1 a d R s / F a R s) ^ 2 + d ^ 2 * k a (R s) ^ 2 / F a R s) := by
    have : 0 ≤ k a (R s) ^ 2 := sq_nonneg _
    have : 0 ≤ d ^ 2 * k a (R s) ^ 2 / F a R s := by positivity
    positivity
  exact add_nonneg (mul_nonneg h1 (normSq_nonneg _)) (mul_nonneg h2 h3)

omit hr in
/-- The integrated Picone identity localized to a smooth interval `[s₀, s₁]`:
`∫ lhs = ∫ bulk + [δ|Y₀|²/f]_{s₀}^{s₁}`, with non-negative bulk when `j ≥ 0`. -/
theorem picone_integrated (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a)
    {σ2 j ω : ℝ → ℝ} {Y Y' : ℝ → ℂ} {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    (hge : ∀ s ∈ Icc s₀ s₁, a ≤ R s)
    (hR : ∀ s ∈ Icc s₀ s₁, HasDerivAt R (D a d (R s)) s)
    (hr0 : ∀ s ∈ Icc s₀ s₁, HasDerivAt r (r₁ s) s)
    (hr1 : ∀ s ∈ Icc s₀ s₁, HasDerivAt r₁ (r₂ s) s)
    (hf : ∀ s ∈ Icc s₀ s₁, 0 < F a R s) (hrs : ∀ s ∈ Icc s₀ s₁, 0 < r s)
    (hfocus : ∀ s ∈ Icc s₀ s₁, r₂ s = (-σ2 s - j s) * r s)
    (hY : ∀ s ∈ Icc s₀ s₁, HasDerivAt Y (Y' s) s)
    (hL : IntervalIntegrable (lhs a d R σ2 ω Y Y') volume s₀ s₁)
    (hB : IntervalIntegrable (bulk a d R r r₁ j ω Y Y') volume s₀ s₁) :
    ∫ s in s₀..s₁, lhs a d R σ2 ω Y Y' s =
      (∫ s in s₀..s₁, bulk a d R r r₁ j ω Y Y' s) +
        (flux a d R r r₁ Y s₁ - flux a d R r r₁ Y s₀) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := flux a d R r r₁ Y) (f' := fun s => lhs a d R σ2 ω Y Y' s - bulk a d R r r₁ j ω Y Y' s)
    (fun s hs => by
      rw [uIcc_of_le hle] at hs
      exact picone_total_at ha hd0 hd (hge s hs) (hR s hs) (hr0 s hs) (hr1 s hs)
        (hf s hs) (hrs s hs) (hfocus s hs) (hY s hs))
    (hL.sub hB)
  rw [intervalIntegral.integral_sub hL hB] at hFTC
  exact sub_eq_iff_eq_add'.mp hFTC

/-! ## The boundary flux at the two ends of the ray (`eq:far`) -/

omit hr in
/-- At infinity: if `h₀ = s + p + o(1)`, `g = s + q + o(1)`, `s(h₀'-1), s(g'-1) → 0`,
`|Y₀|²/s² → Z` and `f → 1`, then `δ|Y₀|²/f → (q - p) Z`.  With `p = u - a/2`, `q = c` and
`Z = |ζ|²` this is `(c - u + a/2)|ζ|²`. -/
theorem flux_tendsto_atTop {H H' Gg Gg' Ff P : ℝ → ℝ} {p q Z : ℝ}
    (hH : Tendsto (fun s => H s - s) atTop (𝓝 p)) (hG : Tendsto (fun s => Gg s - s) atTop (𝓝 q))
    (hH' : Tendsto (fun s => s * (H' s - 1)) atTop (𝓝 0))
    (hG' : Tendsto (fun s => s * (Gg' s - 1)) atTop (𝓝 0))
    (hP : Tendsto (fun s => P s / s ^ 2) atTop (𝓝 Z)) (hF : Tendsto Ff atTop (𝓝 1)) :
    Tendsto (fun s => (H' s / H s - Gg' s / Gg s) / Ff s * P s) atTop (𝓝 ((q - p) * Z)) := by
  have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero
  have hHs : Tendsto (fun s => H s / s) atTop (𝓝 1) := by
    have := (hH.mul hinv).const_add 1
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp; ring
  have hGs : Tendsto (fun s => Gg s / s) atTop (𝓝 1) := by
    have := (hG.mul hinv).const_add 1
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp; ring
  have hnum : Tendsto (fun s => s * (H' s - 1) * (Gg s / s) - s * (Gg' s - 1) * (H s / s) +
      (Gg s - s) - (H s - s)) atTop (𝓝 (0 * 1 - 0 * 1 + q - p)) :=
    (((hH'.mul hGs).sub (hG'.mul hHs)).add hG).sub hH
  have hden : Tendsto (fun s => H s / s * (Gg s / s)) atTop (𝓝 (1 * 1)) := hHs.mul hGs
  have hδ := (hnum.div hden (by norm_num)).mul (hP.div hF (by norm_num))
  have hlim : (0 * 1 - 0 * 1 + q - p) / (1 * 1) * (Z / 1) = (q - p) * Z := by ring
  rw [hlim] at hδ
  have hδ' := hδ
  refine hδ'.congr' ?_
  have hHpos : ∀ᶠ s in atTop, 0 < H s / s := hHs.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hGpos : ∀ᶠ s in atTop, 0 < Gg s / s := hGs.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hFpos : ∀ᶠ s in atTop, 0 < Ff s := hF.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [eventually_gt_atTop 0, hHpos, hGpos, hFpos] with s hs h1 h2 h3
  have hHne : H s ≠ 0 := by
    intro h0; rw [h0, zero_div] at h1; exact lt_irrefl _ h1
  have hGne : Gg s ≠ 0 := by
    intro h0; rw [h0, zero_div] at h2; exact lt_irrefl _ h2
  simp only [Pi.div_apply]
  have h3' := h3.ne'
  have hs' := hs.ne'
  field_simp
  ring

omit hr in
/-- At the vertex: if `|δ| ≤ C/s`, `|Y₀|² ≤ C s⁴` and `f ≥ s/C` near `0⁺`, the flux tends to `0`. -/
theorem flux_tendsto_zero {δf Ff P : ℝ → ℝ} {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hδ : ∀ s ∈ Ioo 0 ε, |δf s| ≤ C / s) (hP0 : ∀ s, 0 ≤ P s)
    (hP : ∀ s ∈ Ioo 0 ε, P s ≤ C * s ^ 4) (hF : ∀ s ∈ Ioo 0 ε, s / C ≤ Ff s) :
    Tendsto (fun s => δf s / Ff s * P s) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ => C ^ 3 * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => C ^ 3 * s ^ 2) (𝓝 0) (𝓝 (C ^ 3 * 0 ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  have hmem : Ioo (0:ℝ) ε ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT hε
  filter_upwards [hmem] with s hs
  have hs0 : 0 < s := hs.1
  have hFs : 0 < Ff s := lt_of_lt_of_le (by positivity) (hF s hs)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hFs, abs_of_nonneg (hP0 s)]
  calc |δf s| / Ff s * P s ≤ (C / s) / (s / C) * (C * s ^ 4) := by
        apply mul_le_mul _ (hP s hs) (hP0 s) (by positivity)
        exact div_le_div₀ (by positivity) (hδ s hs) (by positivity) (hF s hs)
    _ = C ^ 3 * s ^ 2 := by field_simp

end

end NullPenrose.Picone
