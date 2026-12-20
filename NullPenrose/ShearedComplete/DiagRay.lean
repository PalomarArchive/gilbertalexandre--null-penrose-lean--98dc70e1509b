module

public import NullPenrose.RoundRay
public import NullPenrose.NonzeroImpactWitness
public import NullPenrose.ShearedComplete.ZeroImpactWitness

/-!
# Sheared generators at nonzero impact: the per-ray half of `eq:transport`

A generator whose coframe, in the adapted frame `b = d e¹` of its sky point, is
`E = diag(φ, s + u)` with the shear profile

`φ = s + u - μ m²`,  `m = (1 - s)₊`,  `0 ≤ μ ≤ u/2`,

is `C¹` across the break `T = 1`, carries the shear `β = (φ - (s + u))/2 = -μm²/2 ≠ 0` on `[0, 1)`
and the focusing density `j = -φ''/(2φ) = μ/φ ≥ 0` there (`eq:twist`). Tested against the
canonical comparison ray of squared impact `y = d²` (`sRay`), every per-ray quantity of the
pairing of `eq:transport` with `X = k_a b` is computed explicitly from the coframe:

* **The moments and the linear part** (`Tm00`, `Tm11`, `lin_eq_moments`): `𝒯 = diag(∫ k φ, ∫ K σ)`
  with `σ = s + u`, so `lin = H₁₁ ∫ K σ + H₂₂ ∫ k φ`, and `M⁺ = L(H⁺ + u - c) - μ A_p/2` with the
  profile moment `A_p = ∫ k m²` (`ζr_eq`).
* **`Y`, `V` and the comparison current** (`eq:comparison`): `Y = d I e¹` with `I = ∫_0^s k φ`,
  `V = (dI/φ) e¹` and `𝔴_* = m_* b`, `m_* = r(k/2 - φ' I/φ²)`, `r = √(φσ)`.
* **`eq:rho` integrated across the break** (`Xi_eq`): `Ξ = ∫_0^∞ (d² m_*² + j r²|V|²)` with
  `j r²|V|² = j d² σ I²/φ`, from the two-piece primitive `Q = d² (φ + σφ')I²/(2φ²)`.
* **The radial exchange** (`exchange`): for the current `𝔴` solving `eq:transport` with
  `ℒE = g + m² Λ` (`g = ∇u`, `Λ` the angular derivative of the shear), explicitly
  `𝔴 = (𝔯φ)⁻¹ (C + (2φ(0) - φ) g + (φ m² - 2P) Λ)` with `P = ∫_0^s φ' m²`,
  `∫ X·ℒE = ∫ 2𝔴·𝔴_*`, from the primitive `-I (Φ·b)/φ²`, `Φ = C - 2(φ - φ(0))g - 2PΛ`.
-/

@[expose] public section

namespace NullPenrose.ShearedComplete.Diag

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus (V3 dot_self_nonneg')
open NullPenrose.RayFamily
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.ShearedComplete.ZeroImpact (hm hm_nonneg hm_le_one hm_of_le hm_of_ge
  continuous_hm hasDerivAt_hm_sq hasDerivAt_hm_cube)
open NullPenrose.ChargedPenrose (hasDerivAt_hinge_pow)

/-! ## 1. The shear profile -/

/-- The profile `p = m² = ((1 - s)₊)²`. -/
def pp (s : ℝ) : ℝ := hm s ^ 2

/-- The sheared diagonal entry `φ = s + u - μ m²`. -/
def ph (u μ s : ℝ) : ℝ := s + u - μ * pp s

/-- `φ' = 1 + 2μm`. -/
def ph₁ (μ s : ℝ) : ℝ := 1 + 2 * μ * hm s

/-- `P = ∫_0^s φ' m² = (1 - m³)/3 + μ(1 - m⁴)/2`. -/
def P2 (μ s : ℝ) : ℝ := (1 - hm s ^ 3) / 3 + μ * (1 - hm s ^ 4) / 2

lemma hasDerivAt_hm_four (s : ℝ) : HasDerivAt (fun y => hm y ^ 4) (-4 * hm s ^ 3) s := by
  convert hasDerivAt_hinge_pow 2 s using 1
  · norm_num [hm]
  · norm_num [hm]

lemma continuous_pp : Continuous pp := continuous_hm.pow 2

lemma continuous_ph (u μ : ℝ) : Continuous (ph u μ) := by
  unfold ph; have := continuous_pp; fun_prop

lemma continuous_ph₁ (μ : ℝ) : Continuous (ph₁ μ) := by
  unfold ph₁; have := continuous_hm; fun_prop

lemma continuous_P2 (μ : ℝ) : Continuous (P2 μ) := by
  unfold P2; have := continuous_hm; fun_prop

lemma hasDerivAt_ph (u μ s : ℝ) : HasDerivAt (ph u μ) (ph₁ μ s) s := by
  have h := ((hasDerivAt_id s).add_const u).sub ((hasDerivAt_hm_sq s).const_mul μ)
  refine (h.congr_deriv ?_ : HasDerivAt (ph u μ) _ s)
  simp only [ph₁]; ring

lemma hasDerivAt_ph₁ (μ : ℝ) {s : ℝ} (hs : s < 1) : HasDerivAt (ph₁ μ) (-(2 * μ)) s := by
  have hev : ph₁ μ =ᶠ[𝓝 s] fun y => 1 + 2 * μ * (1 - y) := by
    filter_upwards [Iio_mem_nhds hs] with y (hy : y < 1)
    simp only [ph₁, hm_of_le hy.le]
  have h := (((hasDerivAt_id s).const_sub 1).const_mul (2 * μ)).const_add 1
  refine (h.congr_deriv ?_).congr_of_eventuallyEq hev
  ring

lemma hasDerivAt_P2 (μ s : ℝ) : HasDerivAt (P2 μ) (ph₁ μ s * pp s) s := by
  have h := (((hasDerivAt_hm_cube s).const_sub 1).div_const 3).add
    (((hasDerivAt_hm_four s).const_sub 1).const_mul μ |>.div_const 2)
  refine (h.congr_deriv ?_ : HasDerivAt (P2 μ) _ s)
  simp only [ph₁, pp]; ring

lemma pp_nonneg (s : ℝ) : 0 ≤ pp s := sq_nonneg _

lemma pp_le_one {s : ℝ} (hs : 0 ≤ s) : pp s ≤ 1 := by
  have := hm_nonneg s; have := hm_le_one hs
  unfold pp; nlinarith

lemma pp_tail {s : ℝ} (hs : 1 ≤ s) : pp s = 0 := by simp [pp, hm_of_ge hs]

lemma ph_tail (u μ : ℝ) {s : ℝ} (hs : 1 ≤ s) : ph u μ s = s + u := by
  simp [ph, pp_tail hs]

lemma ph₁_tail (μ : ℝ) {s : ℝ} (hs : 1 ≤ s) : ph₁ μ s = 1 := by simp [ph₁, hm_of_ge hs]

lemma P2_tail (μ : ℝ) {s : ℝ} (hs : 1 ≤ s) : P2 μ s = 1 / 3 + μ / 2 := by
  simp [P2, hm_of_ge hs]

lemma ph_zero (u μ : ℝ) : ph u μ 0 = u - μ := by simp [ph, pp, hm]

section Bounds

variable {u μ : ℝ} (hu : 0 < u) (hμ0 : 0 ≤ μ) (hμ : μ ≤ u / 2)
include hu hμ0 hμ

omit hu in
lemma ph_ge {s : ℝ} (hs : 0 ≤ s) : (s + u) / 2 ≤ ph u μ s := by
  have := pp_le_one hs; have := pp_nonneg s
  have : μ * pp s ≤ μ := by nlinarith
  unfold ph; linarith

lemma ph_pos {s : ℝ} (hs : 0 ≤ s) : 0 < ph u μ s := by
  linarith [ph_ge hμ0 hμ hs]

omit hu hμ in
lemma ph_le (s : ℝ) : ph u μ s ≤ s + u := by
  have := pp_nonneg s
  unfold ph; nlinarith

omit hu hμ in
lemma ph₁_ge (s : ℝ) : 1 ≤ ph₁ μ s := by
  have := hm_nonneg s
  unfold ph₁; nlinarith

omit hu hμ in
lemma ph₁_le {s : ℝ} (hs : 0 ≤ s) : ph₁ μ s ≤ 1 + 2 * μ := by
  have := hm_nonneg s; have := hm_le_one hs
  unfold ph₁; nlinarith

omit hu hμ in
lemma P2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ P2 μ s := by
  have h0 := hm_nonneg s; have h1 := hm_le_one hs
  have : hm s ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have : hm s ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  unfold P2; nlinarith

omit hu hμ in
lemma P2_le (s : ℝ) : P2 μ s ≤ 1 / 3 + μ / 2 := by
  have h0 := hm_nonneg s
  have : 0 ≤ hm s ^ 3 := pow_nonneg h0 3
  have : 0 ≤ hm s ^ 4 := pow_nonneg h0 4
  unfold P2; nlinarith

end Bounds

/-! ## 2. The sheared generator and its comparison ray -/

/-- **The sheared generator** `E = diag(φ, s + u)`, `φ = s + u - μ m²`, as a one-break coframe:
`α = (φ + σ)/2`, `β = (φ - σ)/2`, break at `T = 1`, `j = μ/φ` on `[0, 1]`. -/
def dRay (u μ : ℝ) (hu : 0 < u) (hμ0 : 0 ≤ μ) (hμ : μ ≤ u / 2) : ShearRay where
  T := 1
  hT := one_pos
  u := u
  hTu := by linarith
  α := fun s => (((ph u μ s + (s + u)) / 2 : ℝ) : ℂ)
  α₁ := fun s => (((ph₁ μ s + 1) / 2 : ℝ) : ℂ)
  α₂ := fun _ => ((-μ : ℝ) : ℂ)
  β := fun s => (((ph u μ s - (s + u)) / 2 : ℝ) : ℂ)
  β₁ := fun s => (((ph₁ μ s - 1) / 2 : ℝ) : ℂ)
  β₂ := fun _ => ((-μ : ℝ) : ℂ)
  j := fun s => if s ∈ Icc (0:ℝ) 1 then μ / ph u μ s else 0
  hα := fun s _ => by
    have h := (((hasDerivAt_ph u μ s).add ((hasDerivAt_id s).add_const u)).div_const 2)
    exact (h.congr_deriv (by simp only) :
      HasDerivAt (fun t => (ph u μ t + (t + u)) / 2) ((ph₁ μ s + 1) / 2) s).ofReal_comp
  hα₁c := (Complex.continuous_ofReal.comp
    (((continuous_ph₁ μ).add continuous_const).div_const 2)).continuousOn
  hα₂ := fun s hs => by
    have h := ((hasDerivAt_ph₁ μ hs.2).add_const 1).div_const 2
    exact (h.congr_deriv (by ring) :
      HasDerivAt (fun t => (ph₁ μ t + 1) / 2) (-μ) s).ofReal_comp
  hβ := fun s _ => by
    have h := (((hasDerivAt_ph u μ s).sub ((hasDerivAt_id s).add_const u)).div_const 2)
    exact (h.congr_deriv (by simp only) :
      HasDerivAt (fun t => (ph u μ t - (t + u)) / 2) ((ph₁ μ s - 1) / 2) s).ofReal_comp
  hβc := (Complex.continuous_ofReal.comp
    (((continuous_ph u μ).sub (continuous_id.add continuous_const)).div_const 2)).continuousOn
  hβ₁c := (Complex.continuous_ofReal.comp
    (((continuous_ph₁ μ).sub continuous_const).div_const 2)).continuousOn
  hβ₂ := fun s hs => by
    have h := ((hasDerivAt_ph₁ μ hs.2).sub_const 1).div_const 2
    exact (h.congr_deriv (by ring) :
      HasDerivAt (fun t => (ph₁ μ t - 1) / 2) (-μ) s).ofReal_comp
  hαtail := fun s hs => by
    simp only [ph_tail u μ hs]; push_cast; ring
  hβtail := fun s hs => by
    simp only [ph_tail u μ hs, sub_self, zero_div, Complex.ofReal_zero]
  hβ₁tail := fun s hs => by
    simp only [ph₁_tail μ hs.le, sub_self, zero_div, Complex.ofReal_zero]
  hdet := fun s hs => by
    simp only [Complex.normSq_ofReal]
    have h1 := ph_pos hu hμ0 hμ hs
    have h2 : 0 < s + u := by linarith
    nlinarith [mul_pos h1 h2]
  hcof := fun s _ => by
    simp only [Complex.conj_ofReal, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero, sub_self]
  htwist := fun s hs => by
    have hp := ph_pos hu hμ0 hμ hs.1.le
    have h : (ph u μ s + (s + u)) / 2 * (-μ) - (ph u μ s - (s + u)) / 2 * (-μ) =
        -(μ / ph u μ s * ((ph u μ s + (s + u)) / 2 * ((ph u μ s + (s + u)) / 2) -
          (ph u μ s - (s + u)) / 2 * ((ph u μ s - (s + u)) / 2))) := by
      field_simp; ring
    rw [ite_eq_left (Ioo_subset_Icc_self hs)]
    simp only [Complex.conj_ofReal, Complex.normSq_ofReal]
    exact_mod_cast h
  hjc := by
    refine ContinuousOn.congr (f := fun s => μ / ph u μ s) ?_ fun s hs => ite_eq_left hs
    exact continuousOn_const.div (continuous_ph u μ).continuousOn
      fun s hs => (ph_pos hu hμ0 hμ hs.1).ne'
  hj0 := fun s => by
    split_ifs with hs
    · exact div_nonneg hμ0 (ph_pos hu hμ0 hμ hs.1).le
    · exact le_rfl
  hjtail := fun _ hs => ite_eq_right fun h => by linarith [h.2]

/-- **The sheared ray**: the sheared generator tested against the canonical comparison ray of mass
`a` and squared impact `y`, with frame matrix `H`. -/
def sRay (a y u μ : ℝ) (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) (hu : 0 < u)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ u / 2) (H : M2) : NonzeroImpactRay where
  X := dRay u μ hu hμ0 hμ
  a := a
  d := Real.sqrt y
  R := rayY a y
  hr := RoundRay.isRay_round ha hy0 hy
  hR0 := RoundRay.rayY_zero_round ha hy0 hy
  hα₂c := continuousOn_const
  hβ₂c := continuousOn_const
  H := H

/-- A ray whose generator is `diag(φ, s + u)` with the shear profile of amplitude `μ`. -/
structure IsDiag (N : NonzeroImpactRay) (μ : ℝ) : Prop where
  hα : ∀ s, N.X.α s = (((ph N.X.u μ s + (s + N.X.u)) / 2 : ℝ) : ℂ)
  hβ : ∀ s, N.X.β s = (((ph N.X.u μ s - (s + N.X.u)) / 2 : ℝ) : ℂ)
  hα₁ : ∀ s, N.X.α₁ s = (((ph₁ μ s + 1) / 2 : ℝ) : ℂ)
  hβ₁ : ∀ s, N.X.β₁ s = (((ph₁ μ s - 1) / 2 : ℝ) : ℂ)
  hj : ∀ s, N.X.j s = if s ∈ Icc (0:ℝ) 1 then μ / ph N.X.u μ s else 0
  hT : N.X.T = 1
  hu : 0 < N.X.u
  hμ0 : 0 ≤ μ
  hμ : μ ≤ N.X.u / 2

lemma isDiag_sRay {a y u μ : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) (hu : 0 < u)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ u / 2) (H : M2) : IsDiag (sRay a y u μ ha hy0 hy hu hμ0 hμ H) μ :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hu, hμ0, hμ⟩

/-! ## 3. Rows, moments, the linear part and `M⁺` -/

namespace IsDiag

variable {N : NonzeroImpactRay} {μ : ℝ} (hD : IsDiag N μ)
include hD

/-- `σ = s + u`. -/
lemma σ_pos {s : ℝ} (hs : 0 ≤ s) : 0 < s + N.X.u := by linarith [hD.hu]

lemma φ_pos {s : ℝ} (hs : 0 ≤ s) : 0 < ph N.X.u μ s := ph_pos hD.hu hD.hμ0 hD.hμ hs

lemma φ_ge {s : ℝ} (hs : 0 ≤ s) : (s + N.X.u) / 2 ≤ ph N.X.u μ s :=
  ph_ge hD.hμ0 hD.hμ hs

lemma x0 (s : ℝ) : N.x s 0 = ph N.X.u μ s := by
  show ofPM (N.X.α s) (N.X.β s) 0 0 = _
  rw [hD.hα, hD.hβ]; simp [ofPM]; ring

lemma x1 (s : ℝ) : N.x s 1 = 0 := by
  show ofPM (N.X.α s) (N.X.β s) 0 1 = _
  rw [hD.hα, hD.hβ]; simp [ofPM]

lemma y0 (s : ℝ) : N.y s 0 = 0 := by
  show ofPM (N.X.α s) (N.X.β s) 1 0 = _
  rw [hD.hα, hD.hβ]; simp [ofPM]

lemma y1 (s : ℝ) : N.y s 1 = s + N.X.u := by
  show ofPM (N.X.α s) (N.X.β s) 1 1 = _
  rw [hD.hα, hD.hβ]; simp [ofPM]; ring

lemma y₁0 (s : ℝ) : N.y₁ s 0 = 0 := by
  show ofPM (N.X.α₁ s) (N.X.β₁ s) 1 0 = _
  rw [hD.hα₁, hD.hβ₁]; simp [ofPM]

lemma y₁1 (s : ℝ) : N.y₁ s 1 = 1 := by
  show ofPM (N.X.α₁ s) (N.X.β₁ s) 1 1 = _
  rw [hD.hα₁, hD.hβ₁]; simp [ofPM]; ring

lemma Ix1 (s : ℝ) : Ix N.a N.R N.x s 1 = 0 := by
  simp only [Ix, hD.x1, mul_zero, intervalIntegral.integral_zero]

lemma ρ_eq (s : ℝ) : N.X.ρ s = ph N.X.u μ s * (s + N.X.u) := by
  simp only [ShearRay.ρ, hD.hα, hD.hβ, Complex.normSq_ofReal]; ring

lemma r_sq {s : ℝ} (hs : 0 ≤ s) : N.X.r s ^ 2 = ph N.X.u μ s * (s + N.X.u) := by
  rw [N.X.r_sq hs, hD.ρ_eq]

omit hD in
lemma r_pos {s : ℝ} (hs : 0 ≤ s) : 0 < N.X.r s := N.X.r_pos hs

lemma Tm00 : N.Tm 0 0 = ∫ s in Ioi (0:ℝ), k N.a (N.R s) * ph N.X.u μ s := by
  rw [N.Tm_row0]; simp only [hD.x0]

lemma Tm01 : N.Tm 0 1 = 0 := by
  rw [N.Tm_row0]; simp only [hD.x1, mul_zero, integral_zero]

lemma Tm10 : N.Tm 1 0 = 0 := by
  rw [N.Tm_row1]; simp only [hD.y0, mul_zero, integral_zero]

lemma Tm11 : N.Tm 1 1 =
    ∫ s in Ioi (0:ℝ), Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * (s + N.X.u) := by
  rw [N.Tm_row1]; simp only [hD.y1]

/-- **The linear part of a sheared diagonal ray**: `H₁∧𝒯₂ + 𝒯₁∧H₂ = H₁₁ 𝒯₂₂ + 𝒯₁₁ H₂₂`. -/
lemma lin_eq_moments : N.lin = N.H 0 0 * N.Tm 1 1 + N.Tm 0 0 * N.H 1 1 := by
  simp only [NonzeroImpactRay.lin, wedge, NonzeroImpactRay.rowOf, hD.Tm01, hD.Tm10]
  ring

lemma integrableOn_kφ : IntegrableOn (fun s => k N.a (N.R s) * ph N.X.u μ s) (Ioi 0) :=
  (N.integrableOn_kx 0).congr_fun (fun s _ => by simp only [hD.x0]) measurableSet_Ioi

lemma integrableOn_Kσ :
    IntegrableOn (fun s => Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * (s + N.X.u)) (Ioi 0) :=
  (N.integrableOn_Ky 1).congr_fun (fun s _ => by simp only [hD.y1]) measurableSet_Ioi

omit hD in
lemma k_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ k N.a (N.R s) := by
  unfold k; have := N.hr.R_pos hs; have := N.hr.ha; positivity

lemma integrableOn_kσ : IntegrableOn (fun s => k N.a (N.R s) * (s + N.X.u)) (Ioi 0) := by
  refine (hD.integrableOn_kφ.const_mul 2).mono'
    (((continuousOn_k N.hr).mul (continuous_id.add continuous_const).continuousOn).mono
      Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs' : 0 ≤ s := le_of_lt hs
  have hk := k_nonneg (N := N) hs'
  have hσ := hD.σ_pos hs'
  have hφ := hD.φ_ge hs'
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith

lemma integrableOn_k : IntegrableOn (fun s => k N.a (N.R s)) (Ioi 0) := by
  have hu := hD.hu
  refine (hD.integrableOn_kσ.div_const N.X.u).mono'
    (((continuousOn_k N.hr).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs' : 0 ≤ s := le_of_lt hs
  have hk0 := k_nonneg (N := N) hs'
  rw [Real.norm_eq_abs, abs_of_nonneg hk0, le_div_iff₀ hu]
  exact mul_le_mul_of_nonneg_left (by linarith) hk0

lemma integrableOn_kp : IntegrableOn (fun s => k N.a (N.R s) * pp s) (Ioi 0) := by
  refine hD.integrableOn_k.mono'
    (((continuousOn_k N.hr).mul continuous_pp.continuousOn).mono
      Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs' : 0 ≤ s := le_of_lt hs
  have hk0 := k_nonneg (N := N) hs'
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk0 (pp_nonneg s))]
  have := pp_le_one hs'
  nlinarith

/-- `𝒯₁₁ = ∫ k σ - μ A_p`, `A_p = ∫ k m²`. -/
lemma Tm00_eq : N.Tm 0 0 = (∫ s in Ioi (0:ℝ), k N.a (N.R s) * (s + N.X.u)) -
    μ * ∫ s in Ioi (0:ℝ), k N.a (N.R s) * pp s := by
  rw [hD.Tm00, ← MeasureTheory.integral_const_mul,
    ← integral_sub hD.integrableOn_kσ (hD.integrableOn_kp.const_mul μ)]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp only [ph]; ring

end IsDiag

/-- The profile moment `A_p(y) = ∫_0^∞ k_a(R_y(s)) m² ds`. -/
def Ap (a y : ℝ) : ℝ := ∫ s in Ioi (0:ℝ), k a (rayY a y s) * pp s

/-- **`M⁺` of a sheared ray**: `M⁺ = L(H⁺ + u - c) - μ A_p/2`. -/
theorem ζr_sRay {a y u μ : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) (hu : 0 < u)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ u / 2) (H : M2) :
    (sRay a y u μ ha hy0 hy hu hμ0 hμ H).ζr = (Lker a (Real.sqrt y) : ℂ) *
      (plus H + ((u - intercept a (Real.sqrt y) : ℝ) : ℂ)) - ((μ * Ap a y / 2 : ℝ) : ℂ) := by
  set N := sRay a y u μ ha hy0 hy hu hμ0 hμ H with hN
  have hD : IsDiag N μ := isDiag_sRay ha hy0 hy hu hμ0 hμ H
  have hsig := NonzeroImpactWitness.sigma_round ha hy0 hy u hu
  have i1 := NonzeroImpactWitness.integrableOn_kσ_y ha hy0 hy u hu
  have i2 := NonzeroImpactWitness.integrableOn_Kσ_y ha hy0 hy u hu
  have hsum : (∫ s in Ioi (0:ℝ), k a (rayY a y s) * (s + u)) + ∫ s in Ioi (0:ℝ),
      Green.Kray a (Real.sqrt y) (rayY a y) (lr a (Real.sqrt y) (rayY a y)) s * (s + u) =
      2 + 2 * Lker a (Real.sqrt y) * (u - intercept a (Real.sqrt y)) := by
    rw [← integral_add i1 i2, ← hsig]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by
      simp only [NonzeroImpactWitness.kK]; ring
  have h00 : N.Tm 0 0 = (∫ s in Ioi (0:ℝ), k a (rayY a y s) * (s + u)) - μ * Ap a y :=
    hD.Tm00_eq
  have h11 : N.Tm 1 1 = ∫ s in Ioi (0:ℝ),
      Green.Kray a (Real.sqrt y) (rayY a y) (lr a (Real.sqrt y) (rayY a y)) s * (s + u) :=
    hD.Tm11
  have h01 := hD.Tm01
  have h10 := hD.Tm10
  have hTm : plus N.Tm =
      ((1 + Lker a (Real.sqrt y) * (u - intercept a (Real.sqrt y)) - μ * Ap a y / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [plus, Complex.ofReal_re]
      rw [h00, h11]; linarith
    · simp only [plus, Complex.ofReal_im, h01, h10]; ring
  have hL : N.L = Lker a (Real.sqrt y) := rfl
  have hH : N.H = H := rfl
  have hM : N.M = N.L • N.H + N.Tm - 1 := rfl
  rw [NonzeroImpactRay.ζr, hM, plus_sub, plus_add, plus_smul, plus_one, hTm, hL, hH]
  push_cast
  ring

/-! ## 4. `Y`, `V`, the comparison current and `eq:rho` -/

/-- `k (s + u)² ≤ (1 + u/a)²/(√Δ_c/2)³` along any comparison ray. -/
lemma kσ2_le {a d u : ℝ} {R : ℝ → ℝ} (hr : IsRay a d R) (hR0 : R 0 = a) (hu : 0 < u) {s : ℝ}
    (hs : 0 ≤ s) : k a (R s) * (s + u) ^ 2 ≤ (1 + u / a) ^ 2 / (Real.sqrt (Δc a d) / 2) ^ 3 := by
  have ha := hr.ha
  have hR := R_ge_lin hr hR0 hs
  have hc : 0 < Real.sqrt (Δc a d) / 2 := half_pos (sqrtΔ_pos hr)
  set c := Real.sqrt (Δc a d) / 2 with hcdef
  have hRpos : 0 < R s := hr.R_pos hs
  have hsa : 0 < s + a := by linarith
  have h2 : (c * (s + a)) ^ 3 ≤ R s ^ 3 := pow_le_pow_left₀ (by positivity) hR 3
  have h3 : s + u ≤ (1 + u / a) * (s + a) := by
    have e : (1 + u / a) * (s + a) = s + u + (a + u * s / a) := by
      field_simp; ring
    have : 0 ≤ u * s / a := by positivity
    linarith
  have h4 : (s + u) ^ 2 ≤ ((1 + u / a) * (s + a)) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
  unfold k
  calc a / R s ^ 3 * (s + u) ^ 2
      ≤ a / (c * (s + a)) ^ 3 * ((1 + u / a) * (s + a)) ^ 2 := by
        apply mul_le_mul _ h4 (sq_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_left ha.le (by positivity) h2
    _ = (1 + u / a) ^ 2 / c ^ 3 * (a / (s + a)) := by
        field_simp
    _ ≤ (1 + u / a) ^ 2 / c ^ 3 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one hsa]; linarith
    _ = _ := mul_one _

/-- The comparison current coefficient `m_* = r(k/2 - φ' I/φ²)`, `𝔴_* = m_* b`
(`eq:comparison`, `I = ∫_0^s kφ`, `Y = dIe¹`). -/
def mS (N : NonzeroImpactRay) (μ s : ℝ) : ℝ :=
  N.X.r s * (k N.a (N.R s) / 2 - ph₁ μ s * RoundRay.Im N s / ph N.X.u μ s ^ 2)

/-- The matter term `j r²|V|² = j d² σ I²/φ` (`V = (dI/φ) e¹`, `r² = φσ`). -/
def jV (N : NonzeroImpactRay) (μ s : ℝ) : ℝ :=
  N.X.j s * (N.d ^ 2 * (s + N.X.u) * RoundRay.Im N s ^ 2 / ph N.X.u μ s)

/-- The primitive `Q = ρ Y·h⁻¹Y = d²(φ + σφ')I²/(2φ²)` of `eq:rho`. -/
def Qr (N : NonzeroImpactRay) (μ s : ℝ) : ℝ :=
  N.d ^ 2 * ((ph N.X.u μ s + (s + N.X.u) * ph₁ μ s) / (2 * ph N.X.u μ s ^ 2)) *
    RoundRay.Im N s ^ 2

lemma hasDerivAt_ph₁_tail (μ : ℝ) {s : ℝ} (hs : 1 < s) : HasDerivAt (ph₁ μ) 0 s := by
  refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with y (hy : 1 < y)
  exact ph₁_tail μ hy.le

namespace IsDiag

variable {N : NonzeroImpactRay} {μ : ℝ} (hD : IsDiag N μ)
include hD

lemma hasDerivAt_Im {s : ℝ} (hs : 0 < s) :
    HasDerivAt (RoundRay.Im N) (k N.a (N.R s) * ph N.X.u μ s) s := by
  have h := (hasDerivAt_pi.1 (hasDerivAt_Ix N.hr N.continuousOn_x hs)) 0
  have e : (k N.a (N.R s) • N.x s) 0 = k N.a (N.R s) * ph N.X.u μ s := by
    simp [hD.x0]
  rw [e] at h
  exact h

lemma xi_eq (s : ℝ) : N.xi s = N.d ^ 2 * k N.a (N.R s) ^ 2 / 4 * (ph N.X.u μ s * (s + N.X.u)) +
    N.d ^ 2 * k N.a (N.R s) * RoundRay.Im N s := by
  simp only [NonzeroImpactRay.xi, wedge, hD.x0, hD.x1, hD.y0, hD.y1, hD.y₁0, hD.y₁1, hD.Ix1,
    RoundRay.Im]
  ring

lemma j_in {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : N.X.j s = μ / ph N.X.u μ s := by
  rw [hD.hj, ite_eq_left hs]

lemma j_tail {s : ℝ} (hs : 1 < s) : N.X.j s = 0 := by
  rw [hD.hj, ite_eq_right fun h => by linarith [h.2]]

lemma jV_tail {s : ℝ} (hs : 1 < s) : jV N μ s = 0 := by
  simp only [jV, hD.j_tail hs, zero_mul]

/-- `j r²|V|² ≥ 0`. -/
lemma jV_nonneg (s : ℝ) : 0 ≤ jV N μ s := by
  rw [jV, hD.hj]
  split_ifs with hs
  · have hp := hD.φ_pos hs.1
    have hσ := hD.σ_pos hs.1
    have := hD.hμ0
    positivity
  · rw [zero_mul]

lemma continuousOn_mS : ContinuousOn (mS N μ) (Ici 0) := by
  have hk := continuousOn_k N.hr
  have hI := RoundRay.IsRound.continuousOn_Im (N := N)
  refine N.X.continuousOn_r.mul ((hk.div_const 2).sub
    (((continuous_ph₁ μ).continuousOn.mul hI).div ((continuous_ph N.X.u μ).continuousOn.pow 2)
      fun s hs => pow_ne_zero 2 (hD.φ_pos hs).ne'))

lemma continuousOn_xi : ContinuousOn N.xi (Ici 0) := by
  have hk := continuousOn_k N.hr
  have hI := RoundRay.IsRound.continuousOn_Im (N := N)
  have hσ : ContinuousOn (fun s => ph N.X.u μ s * (s + N.X.u)) (Ici 0) :=
    ((continuous_ph N.X.u μ).mul (continuous_id.add continuous_const)).continuousOn
  have h : ContinuousOn (fun s => N.d ^ 2 * k N.a (N.R s) ^ 2 / 4 * (ph N.X.u μ s * (s + N.X.u)) +
      N.d ^ 2 * k N.a (N.R s) * RoundRay.Im N s) (Ici 0) :=
    (((continuousOn_const.mul (hk.pow 2)).div_const 4).mul hσ).add
      ((continuousOn_const.mul hk).mul hI)
  exact h.congr fun s _ => hD.xi_eq s

lemma continuousOn_jV_in : ContinuousOn (jV N μ) (Icc 0 1) := by
  have hj : ContinuousOn N.X.j (Icc 0 1) := by
    have h := N.X.hjc; rwa [hD.hT] at h
  have hI := RoundRay.IsRound.continuousOn_Im (N := N)
  refine hj.mul (ContinuousOn.div ?_ (continuous_ph N.X.u μ).continuousOn
    fun s hs => (hD.φ_pos hs.1).ne')
  exact ((continuousOn_const.mul (continuous_id.add continuous_const).continuousOn).mul
    ((hI.mono Icc_subset_Ici_self).pow 2))

lemma continuousOn_Qr : ContinuousOn (Qr N μ) (Ici 0) := by
  have hI := RoundRay.IsRound.continuousOn_Im (N := N)
  refine (continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)).mul (hI.pow 2)
  · exact ((continuous_ph N.X.u μ).add ((continuous_id.add continuous_const).mul
      (continuous_ph₁ μ))).continuousOn
  · exact (continuous_const.mul ((continuous_ph N.X.u μ).pow 2)).continuousOn
  · intro s hs
    have := hD.φ_pos hs
    positivity

/-- The derivative of the primitive `Q` wherever `φ'` is differentiable:
`Q' = ξ - d² m_*² + (φ''/2) d²σI²/φ²`. -/
lemma hasDerivAt_Qr {s c : ℝ} (hs : 0 < s) (h2 : HasDerivAt (ph₁ μ) c s) :
    HasDerivAt (Qr N μ) (N.xi s - N.d ^ 2 * mS N μ s ^ 2 +
      c / 2 * (N.d ^ 2 * (s + N.X.u) * RoundRay.Im N s ^ 2 / ph N.X.u μ s ^ 2)) s := by
  have hp := hD.φ_pos hs.le
  have hσ := hD.σ_pos hs.le
  have hr2 := hD.r_sq hs.le
  have hI := hD.hasDerivAt_Im hs
  have hφ := hasDerivAt_ph N.X.u μ s
  have hσd : HasDerivAt (fun t => t + N.X.u) 1 s := (hasDerivAt_id s).add_const _
  have hnum := hφ.add (hσd.mul h2)
  have hden := (hφ.pow 2).const_mul 2
  have hq := hnum.div hden (by
    simp only [Pi.pow_apply]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hp.ne'))
  have h := ((hq.const_mul (N.d ^ 2)).mul (hI.pow 2))
  refine (h.congr_deriv ?_ : HasDerivAt (Qr N μ) _ s)
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply]
  rw [hD.xi_eq, mS]
  simp only [mul_pow, hr2, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
  field_simp
  ring

/-- On `(0, 1)`: `Q' = ξ - d² m_*² - j r²|V|²`. -/
lemma hasDerivAt_Qr_in {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (Qr N μ) (N.xi s - (N.d ^ 2 * mS N μ s ^ 2 + jV N μ s)) s := by
  have h := hD.hasDerivAt_Qr hs.1 (hasDerivAt_ph₁ μ hs.2)
  refine h.congr_deriv ?_
  have hp := hD.φ_pos hs.1.le
  rw [jV, hD.j_in (Ioo_subset_Icc_self hs)]
  field_simp
  ring

/-- Beyond the break: `Q' = ξ - d² m_*²` (`j = 0`). -/
lemma hasDerivAt_Qr_tail {s : ℝ} (hs : 1 < s) :
    HasDerivAt (Qr N μ) (N.xi s - (N.d ^ 2 * mS N μ s ^ 2 + jV N μ s)) s := by
  have h := hD.hasDerivAt_Qr (by linarith) (hasDerivAt_ph₁_tail μ hs)
  refine h.congr_deriv ?_
  rw [hD.jV_tail hs]
  ring

omit hD in
lemma Qr_zero : Qr N μ 0 = 0 := by
  simp [Qr, RoundRay.IsRound.Im_zero]

lemma Qr_tail {s : ℝ} (hs : 1 ≤ s) :
    Qr N μ s = N.d ^ 2 * RoundRay.Im N s ^ 2 / (s + N.X.u) := by
  have hσ := hD.σ_pos (by linarith : (0:ℝ) ≤ s)
  rw [Qr, ph_tail _ _ hs, ph₁_tail _ hs]
  field_simp
  ring

lemma tendsto_Qr : Tendsto (Qr N μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun S => N.d ^ 2 * RoundRay.Im N S ^ 2) atTop
      (𝓝 (N.d ^ 2 * N.Tm 0 0 ^ 2)) :=
    ((RoundRay.IsRound.tendsto_Im (N := N)).pow 2).const_mul _
  have h2 : Tendsto (fun S : ℝ => S + N.X.u) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine (h1.div_atTop h2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with S hS
  rw [hD.Qr_tail hS]

omit hD in
/-- `|I| ≤ M_I` on `[0, ∞)`. -/
lemma exists_bound_Im : ∃ M, 0 ≤ M ∧ ∀ s, 0 ≤ s → |RoundRay.Im N s| ≤ M :=
  NonzeroImpactRay.exists_bound_of_tendsto (RoundRay.IsRound.continuousOn_Im (N := N))
    (RoundRay.IsRound.tendsto_Im (N := N))

/-- `m_*² ≤ B/(s + u)²`. -/
lemma exists_bound_mS : ∃ B, 0 ≤ B ∧ ∀ s, 0 ≤ s → mS N μ s ^ 2 ≤ B / (s + N.X.u) ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_Im (N := N)
  set Ck := (1 + N.X.u / N.a) ^ 2 / (Real.sqrt (Δc N.a N.d) / 2) ^ 3 with hCk
  have hCk0 : 0 ≤ Ck := by have := sqrtΔ_pos N.hr; positivity
  refine ⟨Ck ^ 2 / 2 + 32 * (1 + 2 * μ) ^ 2 * M ^ 2, by positivity, fun s hs => ?_⟩
  have hσ := hD.σ_pos hs
  have hp := hD.φ_pos hs
  have hpg := hD.φ_ge hs
  have hpl := ph_le (u := N.X.u) hD.hμ0 s
  have hp1 := ph₁_ge (μ := μ) hD.hμ0 s
  have hp1u := ph₁_le (μ := μ) hD.hμ0 hs
  have hk0 := k_nonneg (N := N) hs
  have hkσ := kσ2_le N.hr N.hR0 hD.hu hs
  have hI := hM s hs
  have hr2 := hD.r_sq hs
  set I := RoundRay.Im N s
  set kk := k N.a (N.R s)
  set P := ph N.X.u μ s
  set P1 := ph₁ μ s
  set σ := s + N.X.u
  -- `v = P1 I/P²` with `|v σ²| ≤ 4(1 + 2μ)M`
  have hv : (P1 * I / P ^ 2 * σ ^ 2) ^ 2 ≤ (4 * (1 + 2 * μ) * M) ^ 2 := by
    have hP2 : σ ^ 2 ≤ 4 * P ^ 2 := by nlinarith
    have h1 : σ ^ 2 / P ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h1' : 0 ≤ σ ^ 2 / P ^ 2 := by positivity
    have hI2 : I ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hI 2
    have hP12 : P1 ^ 2 ≤ (1 + 2 * μ) ^ 2 := pow_le_pow_left₀ (by linarith) hp1u 2
    have hq2 : (σ ^ 2 / P ^ 2) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ h1' h1 2
    have e : (P1 * I / P ^ 2 * σ ^ 2) ^ 2 = P1 ^ 2 * I ^ 2 * (σ ^ 2 / P ^ 2) ^ 2 := by ring
    rw [e]
    calc P1 ^ 2 * I ^ 2 * (σ ^ 2 / P ^ 2) ^ 2 ≤ (1 + 2 * μ) ^ 2 * M ^ 2 * 4 ^ 2 :=
          mul_le_mul (mul_le_mul hP12 hI2 (sq_nonneg _) (sq_nonneg _)) hq2 (sq_nonneg _)
            (by positivity)
      _ = (4 * (1 + 2 * μ) * M) ^ 2 := by ring
  have hkk : (kk * σ ^ 2) ^ 2 ≤ Ck ^ 2 := pow_le_pow_left₀ (by positivity) hkσ 2
  rw [le_div_iff₀ (by positivity)]
  have hr2σ : N.X.r s ^ 2 ≤ σ ^ 2 := by rw [hr2]; nlinarith
  calc mS N μ s ^ 2 * σ ^ 2 = N.X.r s ^ 2 * σ ^ 2 * (kk / 2 - P1 * I / P ^ 2) ^ 2 := by
        simp only [mS]; ring
    _ ≤ σ ^ 2 * σ ^ 2 * (kk / 2 - P1 * I / P ^ 2) ^ 2 := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr2σ (sq_nonneg _))
          (sq_nonneg _)
    _ = (kk * σ ^ 2 / 2 - P1 * I / P ^ 2 * σ ^ 2) ^ 2 := by ring
    _ ≤ 2 * ((kk * σ ^ 2 / 2) ^ 2 + (P1 * I / P ^ 2 * σ ^ 2) ^ 2) := by
        nlinarith [sq_nonneg (kk * σ ^ 2 / 2 + P1 * I / P ^ 2 * σ ^ 2)]
    _ ≤ 2 * (Ck ^ 2 / 4 + (4 * (1 + 2 * μ) * M) ^ 2) := by nlinarith
    _ = Ck ^ 2 / 2 + 32 * (1 + 2 * μ) ^ 2 * M ^ 2 := by ring

lemma integrableOn_mS2 : IntegrableOn (fun s => N.d ^ 2 * mS N μ s ^ 2) (Ioi 0) := by
  obtain ⟨B, hB0, hB⟩ := hD.exists_bound_mS
  refine RoundRay.integrableOn_of_le_inv_sq (C := N.d ^ 2 * B) hD.hu
    (continuousOn_const.mul (hD.continuousOn_mS.pow 2)) fun s hs => ?_
  rw [abs_of_nonneg (by positivity), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hB s hs) (sq_nonneg _)

lemma integrableOn_jV : IntegrableOn (jV N μ) (Ioi 0) := by
  have h1 : IntegrableOn (jV N μ) (Ioc 0 1) :=
    hD.continuousOn_jV_in.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (jV N μ) (Ioi 1) :=
    integrableOn_zero.congr_fun (fun s hs => (hD.jV_tail hs).symm) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

lemma integrableOn_rho : IntegrableOn (fun s => N.d ^ 2 * mS N μ s ^ 2 + jV N μ s) (Ioi 0) :=
  hD.integrableOn_mS2.add hD.integrableOn_jV

/-- **`eq:rho` integrated across the break**: `Ξ = ∫_0^∞ (d² m_*² + j r²|V|²)`, the
`X`-quadratic part of `𝒫(E)` is the energy of the comparison current plus the matter term. -/
theorem Xi_eq : N.Xi = ∫ s in Ioi (0:ℝ), (N.d ^ 2 * mS N μ s ^ 2 + jV N μ s) := by
  have hT := hD.hT
  have hint := hD.integrableOn_rho
  have hcρ : ContinuousOn (fun s => N.d ^ 2 * mS N μ s ^ 2) (Ici 0) :=
    continuousOn_const.mul (hD.continuousOn_mS.pow 2)
  -- interval integrability of the pieces
  have iiρ : ∀ S, 0 ≤ S → IntervalIntegrable (fun s => N.d ^ 2 * mS N μ s ^ 2 + jV N μ s)
      volume 0 S := fun S hS =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).2 (hint.mono_set Ioc_subset_Ioi_self)
  have iixi : ∀ S, 0 ≤ S → IntervalIntegrable N.xi volume 0 S := fun S hS =>
    (hD.continuousOn_xi.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hS
  have hFTC : ∀ S, 1 ≤ S → ∫ s in (0:ℝ)..S, N.xi s =
      (∫ s in (0:ℝ)..S, (N.d ^ 2 * mS N μ s ^ 2 + jV N μ s)) + Qr N μ S := fun S hS => by
    have hS0 : (0:ℝ) ≤ S := by linarith
    have ii : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ S → IntervalIntegrable
        (fun s => N.xi s - (N.d ^ 2 * mS N μ s ^ 2 + jV N μ s)) volume u v :=
      fun hu huv hvS => ((iixi S hS0).sub (iiρ S hS0)).mono_set (by
        rw [uIcc_of_le huv, uIcc_of_le hS0]; exact Icc_subset_Icc hu hvS)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hD.continuousOn_Qr.mono Icc_subset_Ici_self)
      (fun s hs => hD.hasDerivAt_Qr_in hs) (ii le_rfl zero_le_one hS)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS
      (hD.continuousOn_Qr.mono (Icc_subset_Ici_iff (by linarith) |>.2 zero_le_one))
      (fun s hs => hD.hasDerivAt_Qr_tail hs.1) (ii zero_le_one hS le_rfl)
    have hsum := intervalIntegral.integral_add_adjacent_intervals (ii le_rfl zero_le_one hS)
      (ii zero_le_one hS le_rfl)
    rw [h1, h2, Qr_zero (N := N) (μ := μ)] at hsum
    rw [intervalIntegral.integral_sub (iixi S hS0) (iiρ S hS0)] at hsum
    linarith
  have hXi : Tendsto (fun S => ∫ s in (0:ℝ)..S, N.xi s) atTop (𝓝 N.Xi) := by
    have h := N.tendsto_Xi
    rwa [← h.limUnder_eq] at h
  have hlim : Tendsto (fun S => ∫ s in (0:ℝ)..S, (N.d ^ 2 * mS N μ s ^ 2 + jV N μ s)) atTop
      (𝓝 N.Xi) := by
    have := hXi.sub hD.tendsto_Qr
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    rw [hFTC S hS]; ring
  exact tendsto_nhds_unique hlim (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)

end IsDiag

/-! ## 5. The explicit current and the radial exchange -/

section Current

variable (N : NonzeroImpactRay) (μ : ℝ) (Cv g Λ : V3)

/-- The numerator `C + (2φ(0) - φ)g + (φm² - 2P)Λ` of the current. -/
def wn (s : ℝ) : V3 :=
  Cv + (2 * ph N.X.u μ 0 - ph N.X.u μ s) • g + (ph N.X.u μ s * pp s - 2 * P2 μ s) • Λ

/-- **The current** `𝔴 = (rφ)⁻¹(C + (2φ(0) - φ)g + (φm² - 2P)Λ) = (ℒE + Φ/φ)/r`, the solution of
`eq:transport` with `ℒE = g + m²Λ` and flux `Φ = C - 2(φ - φ(0))g - 2PΛ`. -/
def wv (s : ℝ) : V3 := (N.X.r s * ph N.X.u μ s)⁻¹ • wn N μ Cv g Λ s

/-- The transport flux `Φ = C - 2∫_0^s φ' ℒE = C - 2(φ - φ(0))g - 2PΛ`. -/
def Φv (s : ℝ) : V3 := Cv - (2 * (ph N.X.u μ s - ph N.X.u μ 0)) • g - (2 * P2 μ s) • Λ

lemma wn_eq (s : ℝ) : wn N μ Cv g Λ s = ph N.X.u μ s • (g + pp s • Λ) + Φv N μ Cv g Λ s := by
  simp only [wn, Φv, smul_add, smul_smul, sub_smul]
  module

lemma continuous_wn : Continuous (wn N μ Cv g Λ) := by
  unfold wn
  have h1 := continuous_ph N.X.u μ
  have h2 := continuous_pp
  have h3 := continuous_P2 μ
  fun_prop

end Current

lemma continuousOn_dot {f h : ℝ → V3} {S : Set ℝ} (hf : ContinuousOn f S)
    (hh : ContinuousOn h S) : ContinuousOn (fun s => f s ⬝ᵥ h s) S := by
  have c : ∀ i : Fin 3, ContinuousOn (fun s => f s i * h s i) S := fun i =>
    ((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hh)
  simp only [NullPenrose.SphereCalculus.dot3]
  exact ((c 0).add (c 1)).add (c 2)

/-- `(x + y + z)·(x + y + z) ≤ 3(x·x + y·y + z·z)`. -/
lemma dot_add3_le (x y z : V3) :
    (x + y + z) ⬝ᵥ (x + y + z) ≤ 3 * (x ⬝ᵥ x + y ⬝ᵥ y + z ⬝ᵥ z) := by
  have h1 := dot_self_nonneg' (x - y)
  have h2 := dot_self_nonneg' (y - z)
  have h3 := dot_self_nonneg' (x - z)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm y x, dotProduct_comm z x, dotProduct_comm z y] at *
  linarith

namespace IsDiag

variable {N : NonzeroImpactRay} {μ : ℝ} (hD : IsDiag N μ) (Cv g Λ : V3)
include hD

lemma rφ_pos {s : ℝ} (hs : 0 ≤ s) : 0 < N.X.r s * ph N.X.u μ s :=
  mul_pos (N.X.r_pos hs) (hD.φ_pos hs)

/-- `(rφ)² = φ³σ ≥ σ⁴/8`. -/
lemma rφ_sq_ge {s : ℝ} (hs : 0 ≤ s) : (s + N.X.u) ^ 4 / 8 ≤ (N.X.r s * ph N.X.u μ s) ^ 2 := by
  have hσ := hD.σ_pos hs
  have hg := hD.φ_ge hs
  have e : (N.X.r s * ph N.X.u μ s) ^ 2 = ph N.X.u μ s ^ 3 * (s + N.X.u) := by
    rw [mul_pow, hD.r_sq hs]; ring
  rw [e]
  have h3 : ((s + N.X.u) / 2) ^ 3 ≤ ph N.X.u μ s ^ 3 := pow_le_pow_left₀ (by positivity) hg 3
  nlinarith

lemma continuousOn_wv : ContinuousOn (wv N μ Cv g Λ) (Ici 0) :=
  (((N.X.continuousOn_r.mul (continuous_ph N.X.u μ).continuousOn).inv₀
    fun _ hs => (hD.rφ_pos hs).ne').smul (continuous_wn N μ Cv g Λ).continuousOn)

/-- `|α₁| ≤ 2σ` and `|α₂| ≤ K₂σ`, `K₂ = 1 + (1 + μ)/u`, for the coefficients of the current. -/
lemma coeff_bounds {s : ℝ} (hs : 0 ≤ s) :
    (2 * ph N.X.u μ 0 - ph N.X.u μ s) ^ 2 ≤ 4 * (s + N.X.u) ^ 2 ∧
    (ph N.X.u μ s * pp s - 2 * P2 μ s) ^ 2 ≤ (1 + (1 + μ) / N.X.u) ^ 2 * (s + N.X.u) ^ 2 := by
  have hu := hD.hu
  have hμ0 := hD.hμ0
  have hμ := hD.hμ
  have hσ := hD.σ_pos hs
  have hg := hD.φ_ge hs
  have hl := ph_le (u := N.X.u) hμ0 s
  have h0 := ph_zero N.X.u μ
  have hp0 := pp_nonneg s
  have hp1 := pp_le_one hs
  have hP0 := P2_nonneg hμ0 hs
  have hP1 := P2_le hμ0 s
  constructor
  · have : |2 * ph N.X.u μ 0 - ph N.X.u μ s| ≤ 2 * (s + N.X.u) := by
      rw [abs_le]; constructor <;> linarith
    calc (2 * ph N.X.u μ 0 - ph N.X.u μ s) ^ 2 = |2 * ph N.X.u μ 0 - ph N.X.u μ s| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (2 * (s + N.X.u)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = 4 * (s + N.X.u) ^ 2 := by ring
  · have hK : 1 + μ ≤ (1 + μ) / N.X.u * (s + N.X.u) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hu]; nlinarith
    have hpp : ph N.X.u μ s * pp s ≤ s + N.X.u := by nlinarith
    have : |ph N.X.u μ s * pp s - 2 * P2 μ s| ≤ (1 + (1 + μ) / N.X.u) * (s + N.X.u) := by
      rw [abs_le]; constructor <;> nlinarith
    calc (ph N.X.u μ s * pp s - 2 * P2 μ s) ^ 2 = |ph N.X.u μ s * pp s - 2 * P2 μ s| ^ 2 :=
          (sq_abs _).symm
      _ ≤ ((1 + (1 + μ) / N.X.u) * (s + N.X.u)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by ring

/-- **The current is `O(1/σ)`**: `|𝔴|² ≤ 24(|C|²/u² + 4|g|² + K₂²|Λ|²)/σ²`. -/
lemma wv_dot_le {s : ℝ} (hs : 0 ≤ s) : wv N μ Cv g Λ s ⬝ᵥ wv N μ Cv g Λ s ≤
    24 * (Cv ⬝ᵥ Cv / N.X.u ^ 2 + 4 * (g ⬝ᵥ g) + (1 + (1 + μ) / N.X.u) ^ 2 * (Λ ⬝ᵥ Λ)) /
      (s + N.X.u) ^ 2 := by
  have hu := hD.hu
  have hσ := hD.σ_pos hs
  obtain ⟨hc1, hc2⟩ := hD.coeff_bounds hs
  have hrφ := hD.rφ_pos hs
  have hrφ2 := hD.rφ_sq_ge hs
  set c1 := 2 * ph N.X.u μ 0 - ph N.X.u μ s
  set c2 := ph N.X.u μ s * pp s - 2 * P2 μ s
  set K2 := 1 + (1 + μ) / N.X.u
  set σ := s + N.X.u
  have hCC := dot_self_nonneg' Cv
  have hgg := dot_self_nonneg' g
  have hΛΛ := dot_self_nonneg' Λ
  have h3 := dot_add3_le Cv (c1 • g) (c2 • Λ)
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h3
  have hn : wn N μ Cv g Λ s ⬝ᵥ wn N μ Cv g Λ s ≤
      3 * σ ^ 2 * (Cv ⬝ᵥ Cv / N.X.u ^ 2 + 4 * (g ⬝ᵥ g) + K2 ^ 2 * (Λ ⬝ᵥ Λ)) := by
    have hCv : Cv ⬝ᵥ Cv ≤ σ ^ 2 * (Cv ⬝ᵥ Cv / N.X.u ^ 2) := by
      have h1 : 1 ≤ σ ^ 2 / N.X.u ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      calc Cv ⬝ᵥ Cv = Cv ⬝ᵥ Cv * 1 := (mul_one _).symm
        _ ≤ Cv ⬝ᵥ Cv * (σ ^ 2 / N.X.u ^ 2) := mul_le_mul_of_nonneg_left h1 hCC
        _ = σ ^ 2 * (Cv ⬝ᵥ Cv / N.X.u ^ 2) := by ring
    have e1 : c1 * (c1 * (g ⬝ᵥ g)) = c1 ^ 2 * (g ⬝ᵥ g) := by ring
    have e2 : c2 * (c2 * (Λ ⬝ᵥ Λ)) = c2 ^ 2 * (Λ ⬝ᵥ Λ) := by ring
    have hg2 : c1 ^ 2 * (g ⬝ᵥ g) ≤ 4 * σ ^ 2 * (g ⬝ᵥ g) := mul_le_mul_of_nonneg_right hc1 hgg
    have hΛ2 : c2 ^ 2 * (Λ ⬝ᵥ Λ) ≤ K2 ^ 2 * σ ^ 2 * (Λ ⬝ᵥ Λ) :=
      mul_le_mul_of_nonneg_right hc2 hΛΛ
    show (Cv + c1 • g + c2 • Λ) ⬝ᵥ (Cv + c1 • g + c2 • Λ) ≤ _
    nlinarith
  have hB : 0 ≤ Cv ⬝ᵥ Cv / N.X.u ^ 2 + 4 * (g ⬝ᵥ g) + K2 ^ 2 * (Λ ⬝ᵥ Λ) := by positivity
  simp only [wv, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← sq, inv_pow, le_div_iff₀ (by positivity)]
  rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc wn N μ Cv g Λ s ⬝ᵥ wn N μ Cv g Λ s * σ ^ 2 ≤
        3 * σ ^ 2 * (Cv ⬝ᵥ Cv / N.X.u ^ 2 + 4 * (g ⬝ᵥ g) + K2 ^ 2 * (Λ ⬝ᵥ Λ)) * σ ^ 2 :=
        mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = 24 * (Cv ⬝ᵥ Cv / N.X.u ^ 2 + 4 * (g ⬝ᵥ g) + K2 ^ 2 * (Λ ⬝ᵥ Λ)) * (σ ^ 4 / 8) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrφ2 (by positivity)

lemma integrableOn_wv2 :
    IntegrableOn (fun s => wv N μ Cv g Λ s ⬝ᵥ wv N μ Cv g Λ s) (Ioi 0) := by
  refine RoundRay.integrableOn_of_le_inv_sq (C := 24 * (Cv ⬝ᵥ Cv / N.X.u ^ 2 + 4 * (g ⬝ᵥ g) +
      (1 + (1 + μ) / N.X.u) ^ 2 * (Λ ⬝ᵥ Λ))) hD.hu
    (continuousOn_dot (hD.continuousOn_wv Cv g Λ) (hD.continuousOn_wv Cv g Λ)) fun s hs => ?_
  rw [abs_of_nonneg (dot_self_nonneg' _)]
  exact hD.wv_dot_le Cv g Λ hs

/-- `(𝔴·b)² ≤ 8K_b²/σ²`. -/
lemma exists_bound_ψ (bv : V3) : ∃ B, 0 ≤ B ∧ ∀ s, 0 ≤ s →
    (wv N μ Cv g Λ s ⬝ᵥ bv) ^ 2 ≤ B / (s + N.X.u) ^ 2 := by
  have hu := hD.hu
  set K2 := 1 + (1 + μ) / N.X.u
  set Kb := |Cv ⬝ᵥ bv| / N.X.u + 2 * |g ⬝ᵥ bv| + K2 * |Λ ⬝ᵥ bv|
  have hK2 : 0 ≤ K2 := by have := hD.hμ0; positivity
  refine ⟨8 * Kb ^ 2, by positivity, fun s hs => ?_⟩
  have hσ := hD.σ_pos hs
  obtain ⟨hc1, hc2⟩ := hD.coeff_bounds hs
  have hrφ := hD.rφ_pos hs
  have hrφ2 := hD.rφ_sq_ge hs
  set c1 := 2 * ph N.X.u μ 0 - ph N.X.u μ s
  set c2 := ph N.X.u μ s * pp s - 2 * P2 μ s
  set σ := s + N.X.u
  have ha1 : |c1| ≤ 2 * σ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by linarith), sq_abs]; nlinarith
  have ha2 : |c2| ≤ K2 * σ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK2 hσ.le), sq_abs]; nlinarith
  have hn : |wn N μ Cv g Λ s ⬝ᵥ bv| ≤ σ * Kb := by
    simp only [wn, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hC : |Cv ⬝ᵥ bv| ≤ σ * (|Cv ⬝ᵥ bv| / N.X.u) := by
      have h1 : 1 ≤ σ / N.X.u := by rw [le_div_iff₀ hu]; linarith
      calc |Cv ⬝ᵥ bv| = |Cv ⬝ᵥ bv| * 1 := (mul_one _).symm
        _ ≤ |Cv ⬝ᵥ bv| * (σ / N.X.u) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = σ * (|Cv ⬝ᵥ bv| / N.X.u) := by ring
    calc |Cv ⬝ᵥ bv + c1 * (g ⬝ᵥ bv) + c2 * (Λ ⬝ᵥ bv)| ≤
          |Cv ⬝ᵥ bv| + |c1| * |g ⬝ᵥ bv| + |c2| * |Λ ⬝ᵥ bv| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_three _ _ _
      _ ≤ σ * (|Cv ⬝ᵥ bv| / N.X.u) + 2 * σ * |g ⬝ᵥ bv| + K2 * σ * |Λ ⬝ᵥ bv| := by
          gcongr
      _ = σ * Kb := by ring
  have hψ : wv N μ Cv g Λ s ⬝ᵥ bv = (N.X.r s * ph N.X.u μ s)⁻¹ * (wn N μ Cv g Λ s ⬝ᵥ bv) := by
    simp only [wv, smul_dotProduct, smul_eq_mul]
  rw [hψ, mul_pow, inv_pow, le_div_iff₀ (by positivity), ← sq_abs (wn N μ Cv g Λ s ⬝ᵥ bv)]
  have hn2 : |wn N μ Cv g Λ s ⬝ᵥ bv| ^ 2 ≤ (σ * Kb) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc |wn N μ Cv g Λ s ⬝ᵥ bv| ^ 2 * σ ^ 2 ≤ (σ * Kb) ^ 2 * σ ^ 2 :=
        mul_le_mul_of_nonneg_right hn2 (sq_nonneg _)
    _ = 8 * Kb ^ 2 * (σ ^ 4 / 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrφ2 (by positivity)

lemma integrableOn_mSψ (bv : V3) :
    IntegrableOn (fun s => mS N μ s * (wv N μ Cv g Λ s ⬝ᵥ bv)) (Ioi 0) := by
  obtain ⟨B1, hB1, h1⟩ := hD.exists_bound_mS
  obtain ⟨B2, hB2, h2⟩ := hD.exists_bound_ψ Cv g Λ bv
  refine RoundRay.integrableOn_of_le_inv_sq (C := (B1 + B2) / 2) hD.hu
    (hD.continuousOn_mS.mul (continuousOn_dot (hD.continuousOn_wv Cv g Λ) continuousOn_const))
    fun s hs => ?_
  have hσ := hD.σ_pos hs
  have e1 := h1 s hs
  have e2 := h2 s hs
  have hab : |mS N μ s * (wv N μ Cv g Λ s ⬝ᵥ bv)| ≤
      (mS N μ s ^ 2 + (wv N μ Cv g Λ s ⬝ᵥ bv) ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|mS N μ s| - |wv N μ Cv g Λ s ⬝ᵥ bv|), sq_abs (mS N μ s),
      sq_abs (wv N μ Cv g Λ s ⬝ᵥ bv)]
  calc _ ≤ _ := hab
    _ ≤ (B1 / (s + N.X.u) ^ 2 + B2 / (s + N.X.u) ^ 2) / 2 := by linarith
    _ = (B1 + B2) / 2 / (s + N.X.u) ^ 2 := by ring

lemma integrableOn_kL (bv : V3) :
    IntegrableOn (fun s => k N.a (N.R s) * (g ⬝ᵥ bv + pp s * (Λ ⬝ᵥ bv))) (Ioi 0) :=
  IntegrableOn.congr_fun ((hD.integrableOn_k.mul_const (g ⬝ᵥ bv)).add
    (hD.integrableOn_kp.mul_const (Λ ⬝ᵥ bv)))
    (fun s _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi

/-- **The radial exchange** (the proof of `prop:first`): for the current solving `eq:transport`
with `ℒE = g + m²Λ`, `∫_0^∞ X·ℒE = ∫_0^∞ 2𝔴·𝔴_*`, i.e.
`∫ k (g·b + m² Λ·b) = ∫ 2 m_* 𝔴·b`. The primitive is `-I (Φ·b)/φ²`. -/
theorem exchange (bv : V3) :
    ∫ s in Ioi (0:ℝ), k N.a (N.R s) * (g ⬝ᵥ bv + pp s * (Λ ⬝ᵥ bv)) =
      ∫ s in Ioi (0:ℝ), 2 * (wv N μ Cv g Λ s ⬝ᵥ (mS N μ s • bv)) := by
  have hu := hD.hu
  set Φb : ℝ → ℝ := fun s => Φv N μ Cv g Λ s ⬝ᵥ bv with hΦb
  have hΦbd : ∀ s, HasDerivAt Φb (-(2 * ph₁ μ s * (g ⬝ᵥ bv + pp s * (Λ ⬝ᵥ bv)))) s := fun s => by
    have e : Φb = fun t => Cv ⬝ᵥ bv - 2 * (ph N.X.u μ t - ph N.X.u μ 0) * (g ⬝ᵥ bv) -
        2 * P2 μ t * (Λ ⬝ᵥ bv) := by
      funext t
      simp only [hΦb, Φv, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [e]
    have h := ((((hasDerivAt_ph N.X.u μ s).sub_const (ph N.X.u μ 0)).const_mul 2).mul_const
      (g ⬝ᵥ bv)).const_sub (Cv ⬝ᵥ bv) |>.sub (((hasDerivAt_P2 μ s).const_mul 2).mul_const
        (Λ ⬝ᵥ bv))
    refine h.congr_deriv ?_
    ring
  set A : ℝ → ℝ := fun s => -(RoundRay.Im N s * Φb s / ph N.X.u μ s ^ 2) with hA
  have hAd : ∀ s ∈ Ioi (0:ℝ), HasDerivAt A (k N.a (N.R s) * (g ⬝ᵥ bv + pp s * (Λ ⬝ᵥ bv)) -
      2 * (wv N μ Cv g Λ s ⬝ᵥ (mS N μ s • bv))) s := fun s hs => by
    have hs' : (0:ℝ) < s := hs
    have hp := hD.φ_pos hs'.le
    have hr := N.X.r_pos hs'.le
    have h := (((hD.hasDerivAt_Im hs').mul (hΦbd s)).div ((hasDerivAt_ph N.X.u μ s).pow 2)
      (pow_ne_zero 2 hp.ne')).neg
    refine (h.congr_deriv ?_ : HasDerivAt A _ s)
    have hwn : wn N μ Cv g Λ s ⬝ᵥ bv =
        ph N.X.u μ s * (g ⬝ᵥ bv + pp s * (Λ ⬝ᵥ bv)) + Φb s := by
      rw [wn_eq]
      simp only [hΦb, add_dotProduct, smul_dotProduct, smul_eq_mul]
    simp only [wv, dotProduct_smul, smul_dotProduct, smul_eq_mul, mS]
    rw [hwn]
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat,
      show (2:ℕ) - 1 = 1 from rfl, pow_one]
    field_simp
    ring
  have hAc : ContinuousOn A (Ici 0) := by
    have hI := RoundRay.IsRound.continuousOn_Im (N := N)
    have hΦc : Continuous Φb := by
      have e : Φb = fun t => Cv ⬝ᵥ bv - 2 * (ph N.X.u μ t - ph N.X.u μ 0) * (g ⬝ᵥ bv) -
          2 * P2 μ t * (Λ ⬝ᵥ bv) := by
        funext t
        simp only [hΦb, Φv, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [e]
      have := continuous_ph N.X.u μ
      have := continuous_P2 μ
      fun_prop
    exact ((hI.mul hΦc.continuousOn).div ((continuous_ph N.X.u μ).continuousOn.pow 2)
      fun s hs => pow_ne_zero 2 (hD.φ_pos hs).ne').neg
  have hA0 : A 0 = 0 := by simp [hA, RoundRay.IsRound.Im_zero]
  have hAlim : Tendsto A atTop (𝓝 0) := by
    have hI := RoundRay.IsRound.tendsto_Im (N := N)
    have h2 : Tendsto (fun S : ℝ => S + N.X.u) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    set c0 := Cv ⬝ᵥ bv + 2 * ph N.X.u μ 0 * (g ⬝ᵥ bv) - 2 * (1 / 3 + μ / 2) * (Λ ⬝ᵥ bv)
    have h1 := (hI.const_mul c0).div_atTop ((tendsto_pow_atTop two_ne_zero).comp h2)
    have h3 := (hI.const_mul (2 * (g ⬝ᵥ bv))).div_atTop h2
    have hlim := (h1.sub h3).neg
    simp only [sub_zero, neg_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    have hσ := hD.σ_pos (by linarith : (0:ℝ) ≤ S)
    simp only [hA, hΦb, Φv, sub_dotProduct, smul_dotProduct, smul_eq_mul, ph_tail _ _ hS,
      P2_tail _ hS, Function.comp_apply]
    field_simp
    ring
  have hint : IntegrableOn (fun s => k N.a (N.R s) * (g ⬝ᵥ bv + pp s * (Λ ⬝ᵥ bv)) -
      2 * (wv N μ Cv g Λ s ⬝ᵥ (mS N μ s • bv))) (Ioi 0) := by
    refine (hD.integrableOn_kL g Λ bv).sub (IntegrableOn.congr_fun
      ((hD.integrableOn_mSψ Cv g Λ bv).const_mul 2) (fun s _ => ?_) measurableSet_Ioi)
    simp only [dotProduct_smul, smul_eq_mul]
  have hzero := integral_Ioi_of_hasDerivAt_of_tendsto (hAc 0 le_rfl) hAd hint hAlim
  rw [hA0, sub_zero] at hzero
  have i2 : IntegrableOn (fun s => 2 * (wv N μ Cv g Λ s ⬝ᵥ (mS N μ s • bv))) (Ioi 0) :=
    IntegrableOn.congr_fun ((hD.integrableOn_mSψ Cv g Λ bv).const_mul 2)
      (fun s _ => by simp only [dotProduct_smul, smul_eq_mul]) measurableSet_Ioi
  rw [integral_sub (hD.integrableOn_kL g Λ bv) i2] at hzero
  linarith

end IsDiag

end

end NullPenrose.ShearedComplete.Diag
