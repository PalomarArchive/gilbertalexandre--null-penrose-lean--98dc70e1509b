module

public import NullPenrose.NonzeroImpactRay
public import NullPenrose.RayFamily

/-!
# Round generators at nonzero impact: the per-ray half of `eq:transport`

A generator whose coframe is round on the whole ray, `E = (s + u) Id` with `j = 0`
(`roundShear`), carries no shear but, when `u` varies over the sky, a nonzero connection
`w = (C + (u - s)∇u)/(s + u)²` (the general solution of `(r²w)' = -du`, `eq:mom`). Tested
against the canonical comparison ray `R_y` of `RayFamily` (`roundRay`), we derive the per-ray
identities behind the pairing of `eq:transport` with `X = k_a b` in `prop:first`:

* **`eq:rho` integrated** (`Xi_eq`): the `X`-quadratic part `Ξ` of `𝒫(E)` is
  `∫_0^∞ |𝔴_*|²`, `𝔴_* = (r/2)X - r E^{-*}B^*Y = m b`, `m = k(s+u)/2 - I/(s+u)`,
  `I = ∫_0^s k (t + u)`; the derivative `(ρ Y·h⁻¹Y)'` integrates to zero.
* **The current square** (`Cflat_sub_Cm`): with `Cflat = ∫|w|²` and `𝒞 = ∫|w - 𝔴_*|²`,
  `Cflat - 𝒞 + Ξ = (∇u·b) ∫_0^∞ k`, i.e. `∫ 2w·𝔴_* = ∫ X·ℒE` with `ℒE = ∇u`; this is the
  radial exchange of the order of integration in the proof of `prop:first`.
* **The linear part** (`lin_eq`): `H₁∧𝒯₂ + 𝒯₁∧H₂ = ∫_0^∞ (s + u)(k tr H + (K - k)H₁₁)`, and
  `K - k = 3a d² D l/R⁴` (`Kray_sub_k`), the impact derivative of `k_a` (`eq:impactder`).
-/

@[expose] public section

namespace NullPenrose.RoundRay

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus (V3 dot_self_nonneg')
open NullPenrose.RayFamily
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM hasDerivAt_tail_lin)

/-! ## 1. The round generator and its comparison ray -/

/-- **The round generator** `E = (s + u) Id`, `j = 0`, on the whole ray. -/
def roundShear (u : ℝ) (hu : 0 < u) : ShearRay where
  T := 1
  hT := one_pos
  u := u
  hTu := by linarith
  α := fun s => ((s + u : ℝ) : ℂ)
  α₁ := fun _ => 1
  α₂ := fun _ => 0
  β := fun _ => 0
  β₁ := fun _ => 0
  β₂ := fun _ => 0
  j := fun _ => 0
  hα := fun s _ => hasDerivAt_tail_lin u s
  hα₁c := continuousOn_const
  hα₂ := fun s _ => hasDerivAt_const s (1 : ℂ)
  hβ := fun s _ => hasDerivAt_const s (0 : ℂ)
  hβc := continuousOn_const
  hβ₁c := continuousOn_const
  hβ₂ := fun s _ => hasDerivAt_const s (0 : ℂ)
  hαtail := fun _ _ => rfl
  hβtail := fun _ _ => rfl
  hβ₁tail := fun _ _ => rfl
  hdet := fun s hs => by
    simp only [map_zero, Complex.normSq_ofReal]
    have : 0 < s + u := by linarith
    positivity
  hcof := fun s _ => by simp
  htwist := fun s _ => by simp
  hjc := continuousOn_const
  hj0 := fun _ => le_rfl
  hjtail := fun _ _ => rfl

lemma sqrt_lt_dc {a y : ℝ} (ha : 0 < a) (hy : y < dc a ^ 2) : Real.sqrt y < dc a :=
  (Real.sqrt_lt' (dc_pos ha)).2 hy

lemma isRay_round {a y : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) :
    IsRay a (Real.sqrt y) (rayY a y) := by
  have h := isRay_rayY ha (Real.sqrt_nonneg y) (sqrt_lt_dc ha hy)
  rwa [Real.sq_sqrt hy0] at h

lemma rayY_zero_round {a y : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) :
    rayY a y 0 = a := by
  have h := rayY_zero' ha (Real.sqrt_nonneg y) (sqrt_lt_dc ha hy)
  rwa [Real.sq_sqrt hy0] at h

/-- **The round ray**: the round generator of terminal radius `u` tested against the canonical
comparison ray of mass `a` and squared impact `y`, with frame matrix `H`. -/
def roundRay (a y u : ℝ) (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) (hu : 0 < u)
    (H : M2) : NonzeroImpactRay where
  X := roundShear u hu
  a := a
  d := Real.sqrt y
  R := rayY a y
  hr := isRay_round ha hy0 hy
  hR0 := rayY_zero_round ha hy0 hy
  hα₂c := continuousOn_const
  hβ₂c := continuousOn_const
  H := H

/-- A ray whose generator is round: `α = s + u`, `α' = 1`, `β = β' = 0`. -/
structure IsRound (N : NonzeroImpactRay) : Prop where
  hα : ∀ s, N.X.α s = ((s + N.X.u : ℝ) : ℂ)
  hα₁ : ∀ s, N.X.α₁ s = 1
  hβ : ∀ s, N.X.β s = 0
  hβ₁ : ∀ s, N.X.β₁ s = 0
  hu : 0 < N.X.u

lemma isRound_roundRay {a y u : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) (hu : 0 < u)
    (H : M2) : IsRound (roundRay a y u ha hy0 hy hu H) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, hu⟩

/-! ## 2. The rows, the moments and the linear part -/

namespace IsRound

variable {N : NonzeroImpactRay} (hN : IsRound N)
include hN

lemma x0 (s : ℝ) : N.x s 0 = s + N.X.u := by
  show ofPM (N.X.α s) (N.X.β s) 0 0 = _
  rw [hN.hα, hN.hβ]; simp [ofPM]

lemma x1 (s : ℝ) : N.x s 1 = 0 := by
  show ofPM (N.X.α s) (N.X.β s) 0 1 = _
  rw [hN.hα, hN.hβ]; simp [ofPM]

lemma y0 (s : ℝ) : N.y s 0 = 0 := by
  show ofPM (N.X.α s) (N.X.β s) 1 0 = _
  rw [hN.hα, hN.hβ]; simp [ofPM]

lemma y1 (s : ℝ) : N.y s 1 = s + N.X.u := by
  show ofPM (N.X.α s) (N.X.β s) 1 1 = _
  rw [hN.hα, hN.hβ]; simp [ofPM]

lemma y₁0 (s : ℝ) : N.y₁ s 0 = 0 := by
  show ofPM (N.X.α₁ s) (N.X.β₁ s) 1 0 = _
  rw [hN.hα₁, hN.hβ₁]; simp [ofPM]

lemma y₁1 (s : ℝ) : N.y₁ s 1 = 1 := by
  show ofPM (N.X.α₁ s) (N.X.β₁ s) 1 1 = _
  rw [hN.hα₁, hN.hβ₁]; simp [ofPM]

lemma Ix1 (s : ℝ) : Ix N.a N.R N.x s 1 = 0 := by
  simp only [Ix, hN.x1, mul_zero, intervalIntegral.integral_zero]

lemma Tm00 : N.Tm 0 0 = ∫ s in Ioi (0:ℝ), k N.a (N.R s) * (s + N.X.u) := by
  rw [N.Tm_row0]; simp only [hN.x0]

lemma Tm01 : N.Tm 0 1 = 0 := by
  rw [N.Tm_row0]; simp only [hN.x1, mul_zero, integral_zero]

lemma Tm10 : N.Tm 1 0 = 0 := by
  rw [N.Tm_row1]; simp only [hN.y0, mul_zero, integral_zero]

lemma Tm11 : N.Tm 1 1 =
    ∫ s in Ioi (0:ℝ), Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * (s + N.X.u) := by
  rw [N.Tm_row1]; simp only [hN.y1]

/-- **The linear part of a round ray**: `H₁∧𝒯₂ + 𝒯₁∧H₂ = H₁₁ 𝒯₂₂ + 𝒯₁₁ H₂₂`. -/
lemma lin_eq_moments : N.lin = N.H 0 0 * N.Tm 1 1 + N.Tm 0 0 * N.H 1 1 := by
  simp only [NonzeroImpactRay.lin, wedge, NonzeroImpactRay.rowOf, hN.Tm01, hN.Tm10]
  ring

lemma integrableOn_kσ :
    IntegrableOn (fun s => k N.a (N.R s) * (s + N.X.u)) (Ioi 0) :=
  (N.integrableOn_kx 0).congr_fun (fun s _ => by simp only [hN.x0]) measurableSet_Ioi

lemma integrableOn_Kσ :
    IntegrableOn (fun s => Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * (s + N.X.u)) (Ioi 0) :=
  (N.integrableOn_Ky 1).congr_fun (fun s _ => by simp only [hN.y1]) measurableSet_Ioi

/-- **The linear part as a radial integral**:
`H₁∧𝒯₂ + 𝒯₁∧H₂ = ∫_0^∞ (s + u)(k tr H + (K - k) H₁₁)`. -/
theorem lin_eq : N.lin = ∫ s in Ioi (0:ℝ), (s + N.X.u) *
    (k N.a (N.R s) * (N.H 0 0 + N.H 1 1) +
      (Green.Kray N.a N.d N.R (lr N.a N.d N.R) s - k N.a (N.R s)) * N.H 0 0) := by
  rw [hN.lin_eq_moments, hN.Tm00, hN.Tm11]
  have i1 := hN.integrableOn_kσ.mul_const (N.H 1 1)
  have i2 := hN.integrableOn_Kσ.mul_const (N.H 0 0)
  have e := integral_add i2 i1
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const] at e
  rw [mul_comm (N.H 0 0), ← e]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  ring

end IsRound

/-! ## 3. Domination on the half-line -/

/-- Domination by `C/(s + u)²` gives integrability on `(0, ∞)`. -/
lemma integrableOn_of_le_inv_sq {u C : ℝ} (hu : 0 < u) {φ : ℝ → ℝ}
    (hc : ContinuousOn φ (Ici 0)) (hb : ∀ s, 0 ≤ s → |φ s| ≤ C / (s + u) ^ 2) :
    IntegrableOn φ (Ioi 0) := by
  have hC : 0 ≤ C := by
    have h1 := le_trans (abs_nonneg _) (hb 0 le_rfl)
    have h2 : 0 < (0 + u) ^ 2 := by positivity
    by_contra h
    push Not at h
    have : C / (0 + u) ^ 2 < 0 := div_neg_of_neg_of_pos h h2
    linarith
  have hg : IntegrableOn (fun s => C / (s + u) ^ 2) (Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun s => -C * (s + u)⁻¹) (l := 0) ?_ ?_ ?_
    · intro s hs
      have hs' : (0:ℝ) ≤ s := hs
      have hne : s + u ≠ 0 := by linarith
      have h := (((hasDerivAt_id s).add_const u).inv hne).const_mul (-C)
      refine h.congr_deriv ?_
      simp only [id]
      field_simp
    · intro s hs; positivity
    · have h := (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ u tendsto_id)).const_mul (-C)
      simpa using h
  refine hg.mono' ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  rw [Real.norm_eq_abs]; exact hb s (le_of_lt hs)

/-- `ContinuousOn` on every `[0, X]` gives `ContinuousOn` on `[0, ∞)`. -/
lemma continuousOn_Ici_of_Icc {φ : ℝ → ℝ} (h : ∀ X, 0 ≤ X → ContinuousOn φ (Icc 0 X)) :
    ContinuousOn φ (Ici 0) := fun s hs => by
  have hs' : (0:ℝ) ≤ s := hs
  have h1 := h (s + 1) (by linarith) s ⟨hs', by linarith⟩
  refine h1.mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

/-! ## 4. The comparison current and `eq:rho` -/

/-- The running moment `I(s) = ∫_0^s k(t + u) dt` (`Y = d I e¹`). -/
def Im (N : NonzeroImpactRay) (s : ℝ) : ℝ := Ix N.a N.R N.x s 0

/-- The comparison current `𝔴_* = m b`, `m = k(s + u)/2 - I/(s + u)` (`eq:comparison`). -/
def mR (N : NonzeroImpactRay) (s : ℝ) : ℝ :=
  k N.a (N.R s) * (s + N.X.u) / 2 - Im N s / (s + N.X.u)

namespace IsRound

variable {N : NonzeroImpactRay} (hN : IsRound N)
include hN

lemma σ_pos {s : ℝ} (hs : 0 ≤ s) : 0 < s + N.X.u := by linarith [hN.hu]

omit hN in
lemma Im_zero : Im N 0 = 0 := by simp [Im, Ix]

lemma hasDerivAt_Im {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Im N) (k N.a (N.R s) * (s + N.X.u)) s := by
  have h := (hasDerivAt_pi.1 (hasDerivAt_Ix N.hr N.continuousOn_x hs)) 0
  have e : (k N.a (N.R s) • N.x s) 0 = k N.a (N.R s) * (s + N.X.u) := by
    simp [hN.x0]
  rw [e] at h
  exact h

omit hN in
lemma continuousOn_Im : ContinuousOn (Im N) (Ici 0) :=
  continuousOn_Ici_of_Icc fun _ hX =>
    (continuous_apply 0).comp_continuousOn (cont_Ix N.hr N.continuousOn_x hX)

omit hN in
lemma tendsto_Im : Tendsto (Im N) atTop (𝓝 (N.Tm 0 0)) := N.tendsto_Ix 0

lemma continuousOn_σinv : ContinuousOn (fun s => (s + N.X.u)⁻¹) (Ici 0) :=
  ((continuous_id.add continuous_const).continuousOn).inv₀ fun _ hs => (hN.σ_pos hs).ne'

lemma continuousOn_mR : ContinuousOn (mR N) (Ici 0) := by
  have hk := continuousOn_k N.hr
  have hσ : ContinuousOn (fun s => s + N.X.u) (Ici 0) :=
    (continuous_id.add continuous_const).continuousOn
  exact ((hk.mul hσ).div_const 2).sub (continuousOn_Im.div hσ fun _ hs => (hN.σ_pos hs).ne')

/-- `k(s + u)² ≤ (1 + u/a)²/(√Δ_c/2)³` along the ray. -/
lemma kσ2_le {s : ℝ} (hs : 0 ≤ s) :
    k N.a (N.R s) * (s + N.X.u) ^ 2 ≤
      (1 + N.X.u / N.a) ^ 2 / (Real.sqrt (Δc N.a N.d) / 2) ^ 3 := by
  have ha := N.hr.ha
  have hu := hN.hu
  have hR := R_ge_lin N.hr N.hR0 hs
  have hc : 0 < Real.sqrt (Δc N.a N.d) / 2 := half_pos (sqrtΔ_pos N.hr)
  set c := Real.sqrt (Δc N.a N.d) / 2 with hcdef
  have hRpos : 0 < N.R s := N.hr.R_pos hs
  have hsa : 0 < s + N.a := by linarith
  have h2 : (c * (s + N.a)) ^ 3 ≤ N.R s ^ 3 := pow_le_pow_left₀ (by positivity) hR 3
  have h3 : s + N.X.u ≤ (1 + N.X.u / N.a) * (s + N.a) := by
    have e : (1 + N.X.u / N.a) * (s + N.a) = s + N.X.u + (N.a + N.X.u * s / N.a) := by
      field_simp; ring
    have : 0 ≤ N.X.u * s / N.a := by positivity
    linarith
  have h4 : (s + N.X.u) ^ 2 ≤ ((1 + N.X.u / N.a) * (s + N.a)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h3 2
  have hB : 0 ≤ (1 + N.X.u / N.a) ^ 2 := sq_nonneg _
  unfold k
  calc N.a / N.R s ^ 3 * (s + N.X.u) ^ 2
      ≤ N.a / (c * (s + N.a)) ^ 3 * ((1 + N.X.u / N.a) * (s + N.a)) ^ 2 := by
        apply mul_le_mul _ h4 (sq_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_left ha.le (by positivity) h2
    _ = (1 + N.X.u / N.a) ^ 2 / c ^ 3 * (N.a / (s + N.a)) := by
        field_simp
    _ ≤ (1 + N.X.u / N.a) ^ 2 / c ^ 3 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one hsa]; linarith
    _ = _ := mul_one _

lemma exists_bound_mR : ∃ B, 0 ≤ B ∧ ∀ s, 0 ≤ s → |mR N s| ≤ B / (s + N.X.u) := by
  obtain ⟨MI, hMI0, hMI⟩ := NonzeroImpactRay.exists_bound_of_tendsto continuousOn_Im tendsto_Im
  set Bk := (1 + N.X.u / N.a) ^ 2 / (Real.sqrt (Δc N.a N.d) / 2) ^ 3 with hBk
  have hBk0 : 0 ≤ Bk := by
    have := sqrtΔ_pos N.hr
    positivity
  refine ⟨Bk / 2 + MI, by positivity, fun s hs => ?_⟩
  have hσ := hN.σ_pos hs
  have hk0 : 0 ≤ k N.a (N.R s) := by
    unfold k; have := N.hr.R_pos hs; have := N.hr.ha; positivity
  have h1 : |k N.a (N.R s) * (s + N.X.u) / 2| ≤ Bk / 2 / (s + N.X.u) := by
    rw [abs_of_nonneg (by positivity), le_div_iff₀ hσ]
    have := hN.kσ2_le hs
    nlinarith
  have h2 : |Im N s / (s + N.X.u)| ≤ MI / (s + N.X.u) := by
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (hMI s hs) hσ.le
  calc |mR N s| ≤ |k N.a (N.R s) * (s + N.X.u) / 2| + |Im N s / (s + N.X.u)| := abs_sub _ _
    _ ≤ Bk / 2 / (s + N.X.u) + MI / (s + N.X.u) := add_le_add h1 h2
    _ = (Bk / 2 + MI) / (s + N.X.u) := by ring

lemma xi_eq (s : ℝ) : N.xi s = N.d ^ 2 * k N.a (N.R s) ^ 2 / 4 * (s + N.X.u) ^ 2 +
    N.d ^ 2 * k N.a (N.R s) * Im N s := by
  simp only [NonzeroImpactRay.xi, wedge, hN.x0, hN.x1, hN.y0, hN.y1, hN.y₁0, hN.y₁1, hN.Ix1, Im]
  ring

lemma continuousOn_xi : ContinuousOn N.xi (Ici 0) := by
  have hk := continuousOn_k N.hr
  have hσ : ContinuousOn (fun s => s + N.X.u) (Ici 0) :=
    (continuous_id.add continuous_const).continuousOn
  have h : ContinuousOn (fun s => N.d ^ 2 * k N.a (N.R s) ^ 2 / 4 * (s + N.X.u) ^ 2 +
      N.d ^ 2 * k N.a (N.R s) * Im N s) (Ici 0) :=
    (((continuousOn_const.mul (hk.pow 2)).div_const 4).mul (hσ.pow 2)).add
      ((continuousOn_const.mul hk).mul continuousOn_Im)
  exact h.congr fun s _ => hN.xi_eq s

omit hN in
lemma integrableOn_wm2_aux (hN : IsRound N) :
    IntegrableOn (fun s => N.d ^ 2 * mR N s ^ 2) (Ioi 0) := by
  obtain ⟨B, hB0, hB⟩ := hN.exists_bound_mR
  have hcont : ContinuousOn (fun s => N.d ^ 2 * mR N s ^ 2) (Ici 0) :=
    continuousOn_const.mul (hN.continuousOn_mR.pow 2)
  refine integrableOn_of_le_inv_sq (C := N.d ^ 2 * B ^ 2) hN.hu hcont fun s hs => ?_
  have hσ := hN.σ_pos hs
  have h1 := hB s hs
  rw [abs_of_nonneg (by positivity)]
  have h2 : mR N s ^ 2 ≤ (B / (s + N.X.u)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc N.d ^ 2 * mR N s ^ 2 ≤ N.d ^ 2 * (B / (s + N.X.u)) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = N.d ^ 2 * B ^ 2 / (s + N.X.u) ^ 2 := by rw [div_pow]; ring

lemma integrableOn_wm2 : IntegrableOn (fun s => N.d ^ 2 * mR N s ^ 2) (Ioi 0) :=
  integrableOn_wm2_aux hN

/-- **`eq:rho` integrated** on a round ray: `Ξ = ∫_0^∞ d² m²`, the `X`-quadratic part of
`𝒫(E)` is the energy of the comparison current. -/
theorem Xi_eq : N.Xi = ∫ s in Ioi (0:ℝ), N.d ^ 2 * mR N s ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := hN.exists_bound_mR
  have hu := hN.hu
  have hcont : ContinuousOn (fun s => N.d ^ 2 * mR N s ^ 2) (Ici 0) :=
    continuousOn_const.mul (hN.continuousOn_mR.pow 2)
  have hint : IntegrableOn (fun s => N.d ^ 2 * mR N s ^ 2) (Ioi 0) := by
    refine integrableOn_of_le_inv_sq (C := N.d ^ 2 * B ^ 2) hu hcont fun s hs => ?_
    have hσ := hN.σ_pos hs
    have h1 := hB s hs
    rw [abs_of_nonneg (by positivity)]
    have h2 : mR N s ^ 2 ≤ (B / (s + N.X.u)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc N.d ^ 2 * mR N s ^ 2 ≤ N.d ^ 2 * (B / (s + N.X.u)) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = N.d ^ 2 * B ^ 2 / (s + N.X.u) ^ 2 := by rw [div_pow]; ring
  -- the derivative of `F = d² I²/(s + u)`
  have hFd : ∀ s, 0 < s → HasDerivAt (fun s => N.d ^ 2 * Im N s ^ 2 / (s + N.X.u))
      (N.xi s - N.d ^ 2 * mR N s ^ 2) s := fun s hs => by
    have hσ := hN.σ_pos hs.le
    have h := (((hN.hasDerivAt_Im hs).pow 2).const_mul (N.d ^ 2)).div
      ((hasDerivAt_id s).add_const N.X.u) hσ.ne'
    refine h.congr_deriv ?_
    rw [hN.xi_eq]
    unfold mR
    simp only [id, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one, Pi.pow_apply]
    field_simp
    ring
  have hcF : ContinuousOn (fun s => N.d ^ 2 * Im N s ^ 2 / (s + N.X.u)) (Ici 0) :=
    (continuousOn_const.mul (continuousOn_Im.pow 2)).div
      (continuous_id.add continuous_const).continuousOn fun _ hs => (hN.σ_pos hs).ne'
  have hFTC : ∀ S, 0 ≤ S → ∫ s in (0:ℝ)..S, N.xi s =
      (∫ s in (0:ℝ)..S, N.d ^ 2 * mR N s ^ 2) + N.d ^ 2 * Im N S ^ 2 / (S + N.X.u) :=
      fun S hS => by
    have hc1 : ContinuousOn (fun s => N.xi s - N.d ^ 2 * mR N s ^ 2) (Icc 0 S) :=
      (hN.continuousOn_xi.sub hcont).mono Icc_subset_Ici_self
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS
      (hcF.mono Icc_subset_Ici_self) (fun s hs => hFd s hs.1) (hc1.intervalIntegrable_of_Icc hS)
    simp only [Im_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, sub_zero] at h
    rw [intervalIntegral.integral_sub
      ((hN.continuousOn_xi.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hS)
      ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hS)] at h
    linarith
  have hXi : Tendsto (fun S => ∫ s in (0:ℝ)..S, N.xi s) atTop (𝓝 N.Xi) := by
    have h := N.tendsto_Xi
    rwa [← h.limUnder_eq] at h
  have hFlim : Tendsto (fun S => N.d ^ 2 * Im N S ^ 2 / (S + N.X.u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun S => N.d ^ 2 * Im N S ^ 2) atTop (𝓝 (N.d ^ 2 * N.Tm 0 0 ^ 2)) :=
      (tendsto_Im.pow 2).const_mul _
    have h2 : Tendsto (fun S : ℝ => S + N.X.u) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    exact h1.div_atTop h2
  have hlim : Tendsto (fun S => ∫ s in (0:ℝ)..S, N.d ^ 2 * mR N s ^ 2) atTop (𝓝 N.Xi) := by
    have := hXi.sub hFlim
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with S hS
    rw [hFTC S hS]; ring
  exact tendsto_nhds_unique hlim (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)

end IsRound

/-! ## 5. The current square: `Cflat - 𝒞 + Ξ = (∇u·b) ∫ k` -/

section Current

variable (N : NonzeroImpactRay) (Cv g bv : V3)

/-- The connection `w = (C + (u - s)∇u)/(s + u)²` of the round datum, the general solution of
`(r²w)' = -du` (`eq:mom` with `B = Id/(s + u)`). -/
def wv (s : ℝ) : V3 := ((s + N.X.u) ^ 2)⁻¹ • (Cv + (N.X.u - s) • g)

/-- `w - 𝔴_*`. -/
def dv (s : ℝ) : V3 := wv N Cv g s - mR N s • bv

/-- The flat energy `∫_0^∞ |w|²_h` of `eq:flat` (`e = 0`). -/
def Cflat : ℝ := ∫ s in Ioi (0:ℝ), wv N Cv g s ⬝ᵥ wv N Cv g s

/-- `𝒞 = ∫_0^∞ |w - 𝔴_*|²` (`eq:first`, with `j = e = J_m = 0`). -/
def Cm : ℝ := ∫ s in Ioi (0:ℝ), dv N Cv g bv s ⬝ᵥ dv N Cv g bv s

lemma Cm_nonneg : 0 ≤ Cm N Cv g bv :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => dot_self_nonneg' _

lemma wv_dot_wv (s : ℝ) (hs : s + N.X.u ≠ 0) : wv N Cv g s ⬝ᵥ wv N Cv g s =
    (Cv ⬝ᵥ Cv + 2 * (N.X.u - s) * (Cv ⬝ᵥ g) + (N.X.u - s) ^ 2 * (g ⬝ᵥ g)) /
      (s + N.X.u) ^ 4 := by
  simp only [wv, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul,
    dotProduct_comm g Cv]
  field_simp
  ring

lemma wv_dot_b (s : ℝ) (hs : s + N.X.u ≠ 0) : wv N Cv g s ⬝ᵥ bv =
    (Cv ⬝ᵥ bv + (N.X.u - s) * (g ⬝ᵥ bv)) / (s + N.X.u) ^ 2 := by
  simp only [wv, smul_dotProduct, add_dotProduct, smul_eq_mul]
  field_simp

lemma dv_dot_dv {bv : V3} (hb : bv ⬝ᵥ bv = N.d ^ 2) (s : ℝ) :
    dv N Cv g bv s ⬝ᵥ dv N Cv g bv s = wv N Cv g s ⬝ᵥ wv N Cv g s -
      2 * mR N s * (wv N Cv g s ⬝ᵥ bv) + N.d ^ 2 * mR N s ^ 2 := by
  simp only [dv, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm bv (wv N Cv g s), hb]
  ring

end Current

namespace IsRound

variable {N : NonzeroImpactRay} (hN : IsRound N) (Cv g bv : V3)
include hN

lemma continuousOn_wv2 : ContinuousOn (fun s => wv N Cv g s ⬝ᵥ wv N Cv g s) (Ici 0) := by
  have hσ : ContinuousOn (fun s => s + N.X.u) (Ici 0) :=
    (continuous_id.add continuous_const).continuousOn
  have h : ContinuousOn (fun s => (Cv ⬝ᵥ Cv + 2 * (N.X.u - s) * (Cv ⬝ᵥ g) +
      (N.X.u - s) ^ 2 * (g ⬝ᵥ g)) / (s + N.X.u) ^ 4) (Ici 0) := by
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (hσ.pow 4) fun s hs => ?_
    exact pow_ne_zero 4 (hN.σ_pos hs).ne'
  exact h.congr fun s hs => wv_dot_wv N Cv g s (hN.σ_pos hs).ne'

lemma continuousOn_wvb : ContinuousOn (fun s => wv N Cv g s ⬝ᵥ bv) (Ici 0) := by
  have hσ : ContinuousOn (fun s => s + N.X.u) (Ici 0) :=
    (continuous_id.add continuous_const).continuousOn
  have h : ContinuousOn (fun s => (Cv ⬝ᵥ bv + (N.X.u - s) * (g ⬝ᵥ bv)) / (s + N.X.u) ^ 2)
      (Ici 0) := by
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (hσ.pow 2) fun s hs => ?_
    exact pow_ne_zero 2 (hN.σ_pos hs).ne'
  exact h.congr fun s hs => wv_dot_b N Cv g bv s (hN.σ_pos hs).ne'

/-- `|w|² ≤ (|C|²/u² + 2|C·∇u|/u + |∇u|²)/(s + u)²`. -/
lemma wv2_le {s : ℝ} (hs : 0 ≤ s) : |wv N Cv g s ⬝ᵥ wv N Cv g s| ≤
    (|Cv ⬝ᵥ Cv| / N.X.u ^ 2 + 2 * |Cv ⬝ᵥ g| / N.X.u + |g ⬝ᵥ g|) / (s + N.X.u) ^ 2 := by
  have hu := hN.hu
  have hσ := hN.σ_pos hs
  rw [wv_dot_wv N Cv g s hσ.ne', abs_div, abs_of_pos (by positivity : (0:ℝ) < (s + N.X.u) ^ 4)]
  have hus : |N.X.u - s| ≤ s + N.X.u := by rw [abs_le]; constructor <;> linarith
  have hnum : |Cv ⬝ᵥ Cv + 2 * (N.X.u - s) * (Cv ⬝ᵥ g) + (N.X.u - s) ^ 2 * (g ⬝ᵥ g)| ≤
      (|Cv ⬝ᵥ Cv| / N.X.u ^ 2 + 2 * |Cv ⬝ᵥ g| / N.X.u + |g ⬝ᵥ g|) * (s + N.X.u) ^ 2 := by
    have h1 : |Cv ⬝ᵥ Cv| ≤ |Cv ⬝ᵥ Cv| / N.X.u ^ 2 * (s + N.X.u) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le (by linarith) 2) (abs_nonneg _)
    have h2 : |2 * (N.X.u - s) * (Cv ⬝ᵥ g)| ≤ 2 * |Cv ⬝ᵥ g| / N.X.u * (s + N.X.u) ^ 2 := by
      rw [abs_mul, abs_mul, abs_two, div_mul_eq_mul_div, le_div_iff₀ hu]
      have := mul_le_mul hus (show N.X.u ≤ s + N.X.u by linarith) hu.le hσ.le
      nlinarith [abs_nonneg (Cv ⬝ᵥ g), abs_nonneg (N.X.u - s)]
    have h3 : |(N.X.u - s) ^ 2 * (g ⬝ᵥ g)| ≤ |g ⬝ᵥ g| * (s + N.X.u) ^ 2 := by
      rw [abs_mul, abs_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hus 2) (abs_nonneg _)
    calc _ ≤ |Cv ⬝ᵥ Cv| + |2 * (N.X.u - s) * (Cv ⬝ᵥ g)| + |(N.X.u - s) ^ 2 * (g ⬝ᵥ g)| :=
          abs_add_three _ _ _
      _ ≤ _ := by linarith
  calc _ ≤ (|Cv ⬝ᵥ Cv| / N.X.u ^ 2 + 2 * |Cv ⬝ᵥ g| / N.X.u + |g ⬝ᵥ g|) * (s + N.X.u) ^ 2 /
        (s + N.X.u) ^ 4 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp

lemma integrableOn_wv2 : IntegrableOn (fun s => wv N Cv g s ⬝ᵥ wv N Cv g s) (Ioi 0) :=
  integrableOn_of_le_inv_sq hN.hu (hN.continuousOn_wv2 Cv g) fun _ hs => hN.wv2_le Cv g hs

/-- `|m w·b| ≤ B (|C·b|/u + |∇u·b|)/(s + u)²`. -/
lemma integrableOn_mwvb : IntegrableOn (fun s => mR N s * (wv N Cv g s ⬝ᵥ bv)) (Ioi 0) := by
  obtain ⟨B, hB0, hB⟩ := hN.exists_bound_mR
  have hu := hN.hu
  refine integrableOn_of_le_inv_sq (C := B * (|Cv ⬝ᵥ bv| / N.X.u + |g ⬝ᵥ bv|)) hu
    (hN.continuousOn_mR.mul (hN.continuousOn_wvb Cv g bv)) fun s hs => ?_
  have hσ := hN.σ_pos hs
  have hus : |N.X.u - s| ≤ s + N.X.u := by rw [abs_le]; constructor <;> linarith
  have h1 : |wv N Cv g s ⬝ᵥ bv| ≤ (|Cv ⬝ᵥ bv| / N.X.u + |g ⬝ᵥ bv|) / (s + N.X.u) := by
    rw [wv_dot_b N Cv g bv s hσ.ne', abs_div, abs_of_pos (by positivity : (0:ℝ) < (s + N.X.u) ^ 2)]
    have hnum : |Cv ⬝ᵥ bv + (N.X.u - s) * (g ⬝ᵥ bv)| ≤
        (|Cv ⬝ᵥ bv| / N.X.u + |g ⬝ᵥ bv|) * (s + N.X.u) := by
      have h2 : |Cv ⬝ᵥ bv| ≤ |Cv ⬝ᵥ bv| / N.X.u * (s + N.X.u) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hu]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h3 : |(N.X.u - s) * (g ⬝ᵥ bv)| ≤ |g ⬝ᵥ bv| * (s + N.X.u) := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hus (abs_nonneg _)
      calc _ ≤ |Cv ⬝ᵥ bv| + |(N.X.u - s) * (g ⬝ᵥ bv)| := abs_add_le _ _
        _ ≤ _ := by linarith
    calc _ ≤ (|Cv ⬝ᵥ bv| / N.X.u + |g ⬝ᵥ bv|) * (s + N.X.u) / (s + N.X.u) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = _ := by field_simp
  rw [abs_mul]
  calc |mR N s| * |wv N Cv g s ⬝ᵥ bv| ≤ B / (s + N.X.u) *
        ((|Cv ⬝ᵥ bv| / N.X.u + |g ⬝ᵥ bv|) / (s + N.X.u)) :=
        mul_le_mul (hB s hs) h1 (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

lemma integrableOn_dv2 (hb : bv ⬝ᵥ bv = N.d ^ 2) :
    IntegrableOn (fun s => dv N Cv g bv s ⬝ᵥ dv N Cv g bv s) (Ioi 0) := by
  have h := ((hN.integrableOn_wv2 Cv g).sub ((hN.integrableOn_mwvb Cv g bv).const_mul 2)).add
    (hN.integrableOn_wm2 (N := N))
  refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
  rw [dv_dot_dv N Cv g hb]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

lemma integrableOn_k : IntegrableOn (fun s => k N.a (N.R s)) (Ioi 0) := by
  have hu := hN.hu
  refine (hN.integrableOn_kσ.div_const N.X.u).mono'
    (((continuousOn_k N.hr).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs' : 0 ≤ s := le_of_lt hs
  have hk0 : 0 ≤ k N.a (N.R s) := by
    unfold k; have := N.hr.R_pos hs'; have := N.hr.ha; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hk0, le_div_iff₀ hu]
  exact mul_le_mul_of_nonneg_left (by linarith) hk0

/-- **The current square on a round ray** (the per-ray half of the pairing of `eq:transport`
with `X` in `prop:first`): `∫|w|² - ∫|w - 𝔴_*|² + Ξ = (∇u·b) ∫_0^∞ k`. -/
theorem Cflat_sub_Cm (hb : bv ⬝ᵥ bv = N.d ^ 2) :
    Cflat N Cv g - Cm N Cv g bv + N.Xi = (g ⬝ᵥ bv) * ∫ s in Ioi (0:ℝ), k N.a (N.R s) := by
  have hu := hN.hu
  set q := g ⬝ᵥ bv with hq
  set p₁ := Cv ⬝ᵥ bv + 2 * N.X.u * q with hp₁
  -- the antiderivative `F₂ = p₁ I/σ² - 2q I/σ`
  have hF : ∀ s, 0 < s → HasDerivAt (fun s => p₁ * Im N s / (s + N.X.u) ^ 2 -
      2 * q * Im N s / (s + N.X.u))
      (2 * (mR N s * (wv N Cv g s ⬝ᵥ bv)) - q * k N.a (N.R s)) s := fun s hs => by
    have hσ := hN.σ_pos hs.le
    have hI := hN.hasDerivAt_Im hs
    have hσd : HasDerivAt (fun s => s + N.X.u) 1 s := (hasDerivAt_id s).add_const _
    have h := ((hI.const_mul p₁).div (hσd.pow 2) (pow_ne_zero 2 hσ.ne')).sub
      ((hI.const_mul (2 * q)).div hσd hσ.ne')
    refine h.congr_deriv ?_
    rw [wv_dot_b N Cv g bv s hσ.ne']
    unfold mR
    simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one, Pi.pow_apply]
    field_simp
    ring
  have hcF : ContinuousOn (fun s => p₁ * Im N s / (s + N.X.u) ^ 2 -
      2 * q * Im N s / (s + N.X.u)) (Ici 0) := by
    have hσ : ContinuousOn (fun s => s + N.X.u) (Ici 0) :=
      (continuous_id.add continuous_const).continuousOn
    exact ((continuousOn_const.mul continuousOn_Im).div (hσ.pow 2)
      fun s hs => pow_ne_zero 2 (hN.σ_pos hs).ne').sub
      ((continuousOn_const.mul continuousOn_Im).div hσ fun s hs => (hN.σ_pos hs).ne')
  have hlim : Tendsto (fun s => p₁ * Im N s / (s + N.X.u) ^ 2 -
      2 * q * Im N s / (s + N.X.u)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun S : ℝ => S + N.X.u) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have h1 := ((tendsto_Im (N := N)).const_mul p₁).div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp h2)
    have h3 := ((tendsto_Im (N := N)).const_mul (2 * q)).div_atTop h2
    simpa using h1.sub h3
  have hint2 : IntegrableOn (fun s => 2 * (mR N s * (wv N Cv g s ⬝ᵥ bv)) -
      q * k N.a (N.R s)) (Ioi 0) :=
    ((hN.integrableOn_mwvb Cv g bv).const_mul 2).sub (hN.integrableOn_k.const_mul q)
  have hzero := integral_Ioi_of_hasDerivAt_of_tendsto (hcF 0 le_rfl) hF hint2 hlim
  simp only [Im_zero, mul_zero, zero_div, sub_zero] at hzero
  have iW : IntegrableOn (fun s => wv N Cv g s ⬝ᵥ wv N Cv g s -
      dv N Cv g bv s ⬝ᵥ dv N Cv g bv s) (Ioi 0) :=
    (hN.integrableOn_wv2 Cv g).sub (hN.integrableOn_dv2 Cv g bv hb)
  have e0 : ∫ s in Ioi (0:ℝ), (wv N Cv g s ⬝ᵥ wv N Cv g s - dv N Cv g bv s ⬝ᵥ dv N Cv g bv s +
      N.d ^ 2 * mR N s ^ 2) = (∫ s in Ioi (0:ℝ), wv N Cv g s ⬝ᵥ wv N Cv g s) -
      (∫ s in Ioi (0:ℝ), dv N Cv g bv s ⬝ᵥ dv N Cv g bv s) +
      ∫ s in Ioi (0:ℝ), N.d ^ 2 * mR N s ^ 2 := by
    rw [integral_add iW hN.integrableOn_wm2,
      integral_sub (hN.integrableOn_wv2 Cv g) (hN.integrableOn_dv2 Cv g bv hb)]
  have e1 : ∫ s in Ioi (0:ℝ), (wv N Cv g s ⬝ᵥ wv N Cv g s - dv N Cv g bv s ⬝ᵥ dv N Cv g bv s +
      N.d ^ 2 * mR N s ^ 2) = ∫ s in Ioi (0:ℝ), 2 * (mR N s * (wv N Cv g s ⬝ᵥ bv)) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ => by
      rw [dv_dot_dv N Cv g hb]; ring
  have i2 : IntegrableOn (fun s => 2 * (mR N s * (wv N Cv g s ⬝ᵥ bv))) (Ioi 0) :=
    (hN.integrableOn_mwvb Cv g bv).const_mul 2
  have i3 : IntegrableOn (fun s => q * k N.a (N.R s)) (Ioi 0) := hN.integrableOn_k.const_mul q
  have e2 := integral_sub i2 i3
  have e3 : ∫ s in Ioi (0:ℝ), q * k N.a (N.R s) = q * ∫ s in Ioi (0:ℝ), k N.a (N.R s) :=
    MeasureTheory.integral_const_mul q _
  rw [Cflat, Cm, hN.Xi_eq]
  linarith

end IsRound

/-- **`K - k = 3a d² D l/R⁴`**: the trace kernel exceeds `k_a` by the impact derivative. -/
lemma Kray_sub_k {a d : ℝ} {R : ℝ → ℝ} (s : ℝ) :
    Green.Kray a d R (lr a d R) s - k a (R s) =
      3 * a * d ^ 2 * D a d (R s) * lker a d (R s) / R s ^ 4 := by
  simp only [Green.Kray, Green.kp, lr]
  ring

end

end NullPenrose.RoundRay
