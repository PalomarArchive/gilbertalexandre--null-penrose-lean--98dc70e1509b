module

public import NullPenrose.BondiAdS
public import NullPenrose.Uniformization.TailContraction
public import NullPenrose.Uniformization.FeffermanGraham
public import NullPenrose.Uniformization.ConformalSphere

/-!
# Theorems 14–16: the Bondi and anti-de Sitter limits and their rigidity

`NullPenrose.BondiAdS` passes the finite charged inequality to the limit for the records
`BondiEnd` and `AdSEnd`, whose convergence fields (`limE`, `limD`) are hypotheses. This file
derives those fields.

* **Theorem 14 (`thm:bondi`).** A `LuminosityEnd` records the projected density
  `½⟨(1, 𝐧) z⟩`, `z = r²p + r`, whose `r`-derivative (the projection of `eq:lum3`) is integrable on
  `(R₀, ∞)`, and the observed four-momentum `𝐏_τ(S_r)`, which differs from it by an error tending
  to zero (the uniformization error of `ConformalSphere.weight_replacement_tendsto` and the
  projected corrections). Both limits of `eq:limit` then exist and coincide
  (`LuminosityEnd.tendsto_Ez`, `tendsto_En`, `tendsto_Dz`, `tendsto_Dv`), with value
  `(E_B, 𝐃_B) = lim ½⟨(1, 𝐧) z⟩`. A `ChargedLuminosityEnd` therefore yields a genuine `BondiEnd`
  (`ChargedLuminosityEnd.toBondiEnd`) and the charged Bondi bound
  `E_B ≥ √(|𝐃_B|² + m_{0,Q}(a∘)²)` (`charged_bondi_bound`); the uncharged bound
  `E_B ≥ √(|𝐃_B|² + a∘²/4)` is `LuminosityEnd.bondi_bound`. In a Bondi–Sachs chart,
  `r - 𝒱 = z + (1 - Q)(r - z) - r² div 𝒰` (`bondi_mass_aspect_identity`), `r(1 - Q) → 0`
  (`tendsto_r_one_sub_Q`), so the four moments of `(r - 𝒱)/2` (the Bondi mass aspect) have the same
  limits (`mass_aspect_moments`).
* **Theorem 15 (`thm:equal`) and the charged equality at `ν = 0`.** The actual coframe rows and
  those of a tilted Schwarzschild sheet (`F₁'' = λF₁`, `F₂'' = -λF₂`, `λ = 3ad²/(2R⁵)`) with the
  same asymptote coincide on the whole sheet (`schwarzschild_rows_rigidity`), by the tail
  contraction of `TailContraction`; the same holds for the rows of a Reissner–Nordström sheet
  (`F₂'' + (λ_Q + 2C₀²)F₂ = 0`, `rn_rows_rigidity`). Positivity of any Jacobian-type quantity
  then transfers from the actual coframe to the comparison sheet.
* **Theorem 16 (`thm:ads`).** An `FGEnd` records the uniformized cut family `S_z` of a
  Fefferman–Graham collar; its observed energy and conformal dipole converge to the boundary charge
  `(3L/4)⟨(1, 𝐧)H_tt⟩` (`FGEnd.tendsto_energy`, `FGEnd.tendsto_dipole`, `eq:boundary`). A
  `ChargedFGEnd` yields a genuine `AdSEnd` (`ChargedFGEnd.toAdSEnd`) and the bound
  `𝓔 ≥ √(|𝐃|² + m_{ν,Q}(a∘)²)` for the boundary charge (`ads_charged_bound`). At equality the
  vanishing of `ϰ_z(u_z - r_{i,z})` forces an affine area radius (`ads_equality_affine`).
* **Witnesses.** The exact Schwarzschild end (`exists_luminosityEnd_schwarzschild`), the exact
  Reissner–Nordström end with derived limit `E_B = m` and the threshold mass
  (`exists_chargedLuminosityEnd_RN`), the exact Schwarzschild–AdS cut family with Fefferman–
  Graham data `H_tt = 4m/(3L)` and boundary charge `m` (`sadsFGEnd`, `exists_fgEnd_sads`), and
  its threshold version as a `ChargedFGEnd` attaining the bound of Theorem 16
  (`sadsChargedFGEnd`, `sads_ads_equality`).

The per-cut analytic estimates on `𝕊²` (the integrability of each term of the projected
`eq:lum3`, the quadratic remainder of `eq:dual`, the Fefferman–Graham expansions of `K_q`, `H_N`,
`H_U`, `dv_q Z`, `|Z|²`) enter as the hypotheses of `LuminosityEnd` and `FGEnd`; the conclusions
of the limits (`limE`, `limD`) are derived from them.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.FiniteInequality NullPenrose.ChargedPenrose NullPenrose.BondiAdS

/-! ## Theorem 14: the luminosity end -/

/-- **The luminosity end of `thm:bondi`.** `Ez`, `Dz` are the projected densities `½⟨z⟩`,
`½⟨𝐧 z⟩` of `z = r²p + r`; their derivatives (the projections of `eq:lum3`) are assumed
integrable on `(R₀, ∞)`, which the proof of `thm:bondi` obtains term by term from
`eq:integrable`. The observed four-momentum
`(En, Dv) = 𝐏_τ(S_r)` differs from them by at most `err r → 0` (the weight replacement of
`weight_replacement_tendsto` and the projected corrections `⟨φ(K_h - 1)⟩`, `⟨φ dv_h w⟩`,
`τ⟨φ|w|²⟩`). -/
structure LuminosityEnd where
  R₀ : ℝ
  hR₀ : 0 < R₀
  Ez : ℝ → ℝ
  Dz : ℝ → E3
  Ez' : ℝ → ℝ
  Dz' : ℝ → E3
  hEz : ∀ r, R₀ < r → HasDerivAt Ez (Ez' r) r
  hDz : ∀ r, R₀ < r → HasDerivAt Dz (Dz' r) r
  intE : IntegrableOn Ez' (Ioi R₀)
  intD : IntegrableOn Dz' (Ioi R₀)
  En : ℝ → ℝ
  Dv : ℝ → E3
  err : ℝ → ℝ
  errE : ∀ r, R₀ < r → |En r - Ez r| ≤ err r
  errD : ∀ r, R₀ < r → ‖Dv r - Dz r‖ ≤ err r
  err_lim : Tendsto err atTop (𝓝 0)

namespace LuminosityEnd

variable (X : LuminosityEnd)

/-- The Bondi energy `E_B = lim ½⟨z⟩`. -/
def EB : ℝ := limUnder atTop X.Ez

/-- The Bondi dipole `𝐃_B = lim ½⟨𝐧 z⟩`. -/
def DB : E3 := limUnder atTop X.Dz

/-- **The first limit of `eq:limit` exists** (integrable projected `eq:lum3`). -/
theorem tendsto_Ez : Tendsto X.Ez atTop (𝓝 X.EB) :=
  tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun r hr => X.hEz r hr) X.intE

theorem tendsto_Dz : Tendsto X.Dz atTop (𝓝 X.DB) :=
  tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun r hr => X.hDz r hr) X.intD

/-- **The second limit of `eq:limit` equals the first**: `𝓔_τ(S_r) → E_B`. -/
theorem tendsto_En : Tendsto X.En atTop (𝓝 X.EB) := by
  have h1 : Tendsto (fun r => X.En r - X.Ez r) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ X.err_lim
    filter_upwards [eventually_gt_atTop X.R₀] with r hr
    rw [Real.norm_eq_abs]; exact X.errE r hr
  simpa using h1.add X.tendsto_Ez

/-- `𝐃_τ(S_r) → 𝐃_B`. -/
theorem tendsto_Dv : Tendsto X.Dv atTop (𝓝 X.DB) := by
  have h1 : Tendsto (fun r => X.Dv r - X.Dz r) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ X.err_lim
    filter_upwards [eventually_gt_atTop X.R₀] with r hr
    exact X.errD r hr
  simpa using h1.add X.tendsto_Dz

/-- **Theorem 14, uncharged (`eq:limit`)**: if the finite inequality
`𝓔(S_r) ≥ √(|𝐃(S_r)|² + (a∘(r)/2)²)` holds on every cut and `a∘(r) → a∘`, then
`E_B ≥ √(|𝐃_B|² + a∘²/4)`. -/
theorem bondi_bound {aCr : ℝ → ℝ} {aC : ℝ} (hlim : Tendsto aCr atTop (𝓝 aC))
    (hfin : ∀ᶠ r in atTop, Real.sqrt (‖X.Dv r‖ ^ 2 + (aCr r / 2) ^ 2) ≤ X.En r) :
    Real.sqrt (‖X.DB‖ ^ 2 + (aC / 2) ^ 2) ≤ X.EB := by
  have hlhs : Tendsto (fun r => Real.sqrt (‖X.Dv r‖ ^ 2 + (aCr r / 2) ^ 2)) atTop
      (𝓝 (Real.sqrt (‖X.DB‖ ^ 2 + (aC / 2) ^ 2))) :=
    ((X.tendsto_Dv.norm.pow 2).add ((hlim.div_const 2).pow 2)).sqrt
  exact le_of_tendsto_of_tendsto hlhs X.tendsto_En hfin

end LuminosityEnd

/-- **A charged luminosity end** (`thm:bondi` with `thm:charge`, `ν = 0`): the charged
observation differs from the uncharged one by at most `C r³‖e‖_{L¹}`, `r²‖e‖_{L¹}` is integrable,
`a∘(r) → a∘`, and the finite charged inequality holds on every cut. -/
structure ChargedLuminosityEnd extends LuminosityEnd where
  aC : ℝ
  Q : ℝ
  Cc : ℝ
  Ech : ℝ → ℝ
  Dch : ℝ → E3
  aCr : ℝ → ℝ
  eL1 : ℝ → ℝ
  haC : 0 < aC
  heL : ∀ r, R₀ ≤ r → 0 ≤ eL1 r
  int_e : IntegrableOn (fun r => r ^ 2 * eL1 r) (Ici R₀)
  limaC : Tendsto aCr atTop (𝓝 aC)
  corrE : ∀ r, R₀ ≤ r → |Ech r - En r| ≤ Cc * (r ^ 3 * eL1 r)
  corrD : ∀ r, R₀ ≤ r → ‖Dch r - Dv r‖ ≤ Cc * (r ^ 3 * eL1 r)
  finite : ∀ r, R₀ ≤ r → Real.sqrt (‖Dch r‖ ^ 2 + mCharged 0 Q (aCr r) ^ 2) ≤ Ech r

namespace ChargedLuminosityEnd

variable (X : ChargedLuminosityEnd)

/-- **The `BondiEnd` record with derived limits**: `limE` and `limD` are `tendsto_En` and
`tendsto_Dv`. -/
def toBondiEnd : BondiEnd where
  aC := X.aC
  Q := X.Q
  ν := 0
  Cc := X.Cc
  R₀ := X.R₀
  Elim := X.EB
  Dlim := X.DB
  En := X.En
  Ech := X.Ech
  Dv := X.Dv
  Dch := X.Dch
  aCr := X.aCr
  eL1 := X.eL1
  haC := X.haC
  hR₀ := X.hR₀
  heL := X.heL
  int_e := X.int_e
  limE := X.tendsto_En
  limD := X.tendsto_Dv
  limaC := X.limaC
  corrE := X.corrE
  corrD := X.corrD
  finite := X.finite

/-- **Theorem 14 with charge**: `E_B ≥ √(|𝐃_B|² + m_{0,Q}(a∘)²)`. -/
theorem charged_bondi_bound :
    Real.sqrt (‖X.DB‖ ^ 2 + mCharged 0 X.Q X.aC ^ 2) ≤ X.EB :=
  X.toBondiEnd.charged_bound

end ChargedLuminosityEnd

/-- **The Bondi–Sachs identity.** If `z = r²p + r` and `Qp = div 𝒰 - 𝒱/r²`, then
`r - 𝒱 = z + (1 - Q)(r - z) - r² div 𝒰`. -/
theorem bondi_mass_aspect_identity {r z V Q divU p : ℝ} (hz : z = r ^ 2 * p + r)
    (hQp : Q * p = divU - V / r ^ 2) (hr : r ≠ 0) :
    r - V = z + (1 - Q) * (r - z) - r ^ 2 * divU := by
  have hV : V = r ^ 2 * divU - Q * (z - r) := by
    rw [hz]
    have : V = r ^ 2 * (divU - Q * p) := by rw [hQp]; field_simp; ring
    rw [this]; ring
  rw [hV]; ring

/-- **`Q - 1 = o(1/r)`.** If `Q = e^{-K}` with `0 ≤ K` and `rK → 0` (from `Q'/Q = κ` and
`∫ rκ < ∞`), then `r(1 - Q) → 0`. -/
theorem tendsto_r_one_sub_Q {K : ℝ → ℝ} (hK : ∀ r, 0 ≤ K r)
    (hrK : Tendsto (fun r => r * K r) atTop (𝓝 0)) :
    Tendsto (fun r => r * (1 - Real.exp (-K r))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ hrK
  filter_upwards [eventually_ge_atTop 0] with r hr
  have h1 : 0 ≤ 1 - Real.exp (-K r) := by
    have : Real.exp (-K r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hK r])
    linarith
  have h2 : 1 - Real.exp (-K r) ≤ K r := by linarith [Real.add_one_le_exp (-K r)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr h1)]
  exact mul_le_mul_of_nonneg_left h2 hr

/-- **The Bondi mass aspect has the same four moments.** If the projected identity
`⟨φ(r - 𝒱)⟩ = ⟨φz⟩ + ⟨φ(1 - Q)(r - z)⟩ - r²⟨φ div 𝒰⟩` holds and the last two terms tend to zero
(`tendsto_r_one_sub_Q`; `r²⟨𝒰 · dφ⟩ → 0` by integration from infinity), then the moments of
`(r - 𝒱)/2` converge to those of `z/2`. -/
theorem mass_aspect_moments {mz mV mQ mU : ℝ → ℝ} {M : ℝ}
    (hid : ∀ᶠ r in atTop, mV r = mz r + mQ r - mU r) (hz : Tendsto mz atTop (𝓝 M))
    (hQ : Tendsto mQ atTop (𝓝 0)) (hU : Tendsto mU atTop (𝓝 0)) :
    Tendsto mV atTop (𝓝 M) := by
  have h := (hz.add hQ).sub hU
  simp only [add_zero, sub_zero] at h
  exact h.congr' (hid.mono fun r hr => hr.symm)

/-! ### Theorem 14 witnesses -/

/-- **The exact Schwarzschild end**: `p = -(1 - 2m/r)/r`, `z = r²p + r = 2m`, and on the round
luminosity cuts `𝓔(S_r) = ½r³(K + θp/2) = m` (`radial_density`); `E_B = m`, `𝐃_B = 0`. -/
theorem exists_luminosityEnd_schwarzschild (m : ℝ) :
    ∃ X : LuminosityEnd, X.EB = m ∧ X.DB = 0 ∧ ∀ r, X.R₀ < r →
      X.En r = 1 / 2 * (r ^ 3 * (1 / r ^ 2 + 2 / r * (-(1 - 2 * m / r + 0 ^ 2 / r ^ 2 +
        0 * r ^ 2) / r) / 2 + 0)) ∧
      X.Ez r = 1 / 2 * (r ^ 2 * (-(1 - 2 * m / r) / r) + r) := by
  let X : LuminosityEnd := {
    R₀ := 1, hR₀ := one_pos, Ez := fun _ => m, Dz := fun _ => 0, Ez' := fun _ => 0,
    Dz' := fun _ => 0, hEz := fun r _ => hasDerivAt_const r m,
    hDz := fun r _ => hasDerivAt_const r (0 : E3), intE := integrableOn_zero,
    intD := integrableOn_zero, En := fun _ => m, Dv := fun _ => 0, err := fun _ => 0,
    errE := fun r _ => by simp, errD := fun r _ => by simp, err_lim := tendsto_const_nhds }
  refine ⟨X, tendsto_nhds_unique X.tendsto_Ez tendsto_const_nhds,
    tendsto_nhds_unique X.tendsto_Dz tendsto_const_nhds, fun r hr => ⟨?_, ?_⟩⟩
  · have hr0 : r ≠ 0 := by have : (1 : ℝ) < r := hr; linarith
    rw [radial_density m 0 0 hr0]
    show m = _
    ring
  · have hr0 : r ≠ 0 := by have : (1 : ℝ) < r := hr; linarith
    show m = _
    field_simp
    ring

/-- `∫_{(1, ∞)} Q²/(2r²) dr` is finite. -/
lemma integrableOn_coulomb (Q : ℝ) : IntegrableOn (fun r : ℝ => Q ^ 2 / (2 * r ^ 2)) (Ioi 1) := by
  have h := ((NullPenrose.Schwarzschild.integral_Ioi_inv_pow 0 one_pos).1).const_mul (Q ^ 2 / 2)
  refine IntegrableOn.congr_fun h (fun r (hr : 1 < r) => ?_) measurableSet_Ioi
  have : r ≠ 0 := by linarith
  field_simp

/-- **The exact Reissner–Nordström end with derived Bondi limit.** `z = 2m - Q²/r` solves the
projected `eq:lum3` with integrable source `Q²/(2r²)`; the round cuts observe
`𝓔(S_r) = m - Q²/(2r)`, the charged correction is `r³‖e‖_{L¹}/2 = Q²/(2r)`, and with the threshold
mass `m = m_{0,Q}(a∘)` the record is a `ChargedLuminosityEnd` whose Bondi energy `E_B = m` is
derived (not assumed). -/
theorem exists_chargedLuminosityEnd_RN {aC Q : ℝ} (haC : 0 < aC) :
    ∃ X : ChargedLuminosityEnd, X.aC = aC ∧ X.Q = Q ∧ X.EB = mCharged 0 Q aC ∧ X.DB = 0 ∧
      ∀ r, X.R₀ < r → X.En r = 1 / 2 * (r ^ 3 * (1 / r ^ 2 + 2 / r * (-(1 -
        2 * mCharged 0 Q aC / r + Q ^ 2 / r ^ 2 + 0 * r ^ 2) / r) / 2 + 0)) := by
  set m := mCharged 0 Q aC with hm
  have hmpos : 0 < m := mCharged_pos haC le_rfl
  have hderiv : ∀ r, (1 : ℝ) < r →
      HasDerivAt (fun r => m - Q ^ 2 / (2 * r)) (Q ^ 2 / (2 * r ^ 2)) r := fun r hr => by
    have hr0 : r ≠ 0 := by linarith
    refine (((hasDerivAt_id' r).const_mul 2).inv (by positivity)).const_mul (Q ^ 2 / 1)
      |>.const_sub m |>.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · filter_upwards with y; simp [div_eq_mul_inv]
    · field_simp
  have hlimE : Tendsto (fun r : ℝ => m - Q ^ 2 / (2 * r)) atTop (𝓝 m) := by
    have : Tendsto (fun r : ℝ => Q ^ 2 / (2 * r)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop
        (show (0:ℝ) < 2 by norm_num))).const_mul (Q ^ 2)
      simpa [Function.comp, div_eq_mul_inv] using this
    simpa using (tendsto_const_nhds (x := m)).sub this
  have hint : IntegrableOn (fun r : ℝ => r ^ 2 * (Q ^ 2 / r ^ 4)) (Ici 1) := by
    have h := (NullPenrose.Schwarzschild.integral_Ioi_inv_pow 0 one_pos).1.const_mul (Q ^ 2)
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine IntegrableOn.congr_fun h (fun r (hr : 1 < r) => ?_) measurableSet_Ioi
    have : r ≠ 0 := by linarith
    field_simp
  let X : ChargedLuminosityEnd := {
    R₀ := 1, hR₀ := one_pos, Ez := fun r => m - Q ^ 2 / (2 * r), Dz := fun _ => 0,
    Ez' := fun r => Q ^ 2 / (2 * r ^ 2), Dz' := fun _ => 0, hEz := hderiv,
    hDz := fun r _ => hasDerivAt_const r (0 : E3), intE := integrableOn_coulomb Q,
    intD := integrableOn_zero, En := fun r => m - Q ^ 2 / (2 * r), Dv := fun _ => 0,
    err := fun _ => 0, errE := fun r _ => by simp, errD := fun r _ => by simp,
    err_lim := tendsto_const_nhds, aC := aC, Q := Q, Cc := 1 / 2, Ech := fun _ => m,
    Dch := fun _ => 0, aCr := fun _ => aC, eL1 := fun r => Q ^ 2 / r ^ 4, haC := haC,
    heL := fun r _ => by positivity, int_e := hint, limaC := tendsto_const_nhds,
    corrE := fun r hr => by
      have hr0 : 0 < r := by linarith
      show |m - (m - Q ^ 2 / (2 * r))| ≤ 1 / 2 * (r ^ 3 * (Q ^ 2 / r ^ 4))
      rw [show m - (m - Q ^ 2 / (2 * r)) = Q ^ 2 / (2 * r) by ring,
        abs_of_nonneg (by positivity)]
      apply le_of_eq; field_simp,
    corrD := fun r hr => by
      show ‖(0 : E3) - 0‖ ≤ 1 / 2 * (r ^ 3 * (Q ^ 2 / r ^ 4))
      simp only [sub_self, norm_zero]
      have : 0 < r := by linarith
      positivity,
    finite := fun r _ => by
      show Real.sqrt (‖(0 : E3)‖ ^ 2 + mCharged 0 Q aC ^ 2) ≤ m
      rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hmpos.le] }
  refine ⟨X, rfl, rfl, tendsto_nhds_unique X.tendsto_Ez hlimE,
    tendsto_nhds_unique X.tendsto_Dz tendsto_const_nhds, fun r hr => ?_⟩
  have hr0 : r ≠ 0 := by have : (1 : ℝ) < r := hr; linarith
  rw [radial_density m Q 0 hr0]
  show m - Q ^ 2 / (2 * r) = _
  field_simp

/-! ## Theorem 15: Schwarzschild-sheet rigidity, and the charged rigidity at `ν = 0` -/

section Rows

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Row rigidity.** Two coframes `(E₁, E₂)`, `(F₁, F₂)` whose rows solve the same equations
`y'' = μᵢ(t) y`, `μᵢ = Aᵢ/R⁵ + Bᵢ/R⁶` on a ray with `R(t) ≥ k t`, `R` continuous, and that have the
same asymptote, coincide on `[S₀, ∞)`. -/
theorem rows_rigidity {E₁ E₂ F₁ F₂ E₁' E₂' F₁' F₂' : ℝ → V} {R : ℝ → ℝ}
    {A₁ B₁ A₂ B₂ k S₀ : ℝ} (hS₀ : 0 < S₀) (hk : 0 < k) (hR : ∀ t, S₀ ≤ t → k * t ≤ R t)
    (hRc : ContinuousOn R (Ici S₀))
    (hE₁ : ∀ t, S₀ ≤ t → HasDerivAt E₁ (E₁' t) t)
    (hE₁' : ∀ t, S₀ ≤ t → HasDerivAt E₁' ((A₁ / R t ^ 5 + B₁ / R t ^ 6) • E₁ t) t)
    (hF₁ : ∀ t, S₀ ≤ t → HasDerivAt F₁ (F₁' t) t)
    (hF₁' : ∀ t, S₀ ≤ t → HasDerivAt F₁' ((A₁ / R t ^ 5 + B₁ / R t ^ 6) • F₁ t) t)
    (hE₂ : ∀ t, S₀ ≤ t → HasDerivAt E₂ (E₂' t) t)
    (hE₂' : ∀ t, S₀ ≤ t → HasDerivAt E₂' ((A₂ / R t ^ 5 + B₂ / R t ^ 6) • E₂ t) t)
    (hF₂ : ∀ t, S₀ ≤ t → HasDerivAt F₂ (F₂' t) t)
    (hF₂' : ∀ t, S₀ ≤ t → HasDerivAt F₂' ((A₂ / R t ^ 5 + B₂ / R t ^ 6) • F₂ t) t)
    (h₁ : Tendsto (fun t => E₁ t - F₁ t) atTop (𝓝 0))
    (h₁' : Tendsto (fun t => E₁' t - F₁' t) atTop (𝓝 0))
    (h₂ : Tendsto (fun t => E₂ t - F₂ t) atTop (𝓝 0))
    (h₂' : Tendsto (fun t => E₂' t - F₂' t) atTop (𝓝 0)) :
    ∀ t, S₀ ≤ t → E₁ t = F₁ t ∧ E₂ t = F₂ t := by
  have hRpos : ∀ t ∈ Ici S₀, R t ≠ 0 := fun t ht =>
    (lt_of_lt_of_le (mul_pos hk (lt_of_lt_of_le hS₀ ht)) (hR t ht)).ne'
  have hμc : ∀ A B : ℝ, ContinuousOn (fun t => A / R t ^ 5 + B / R t ^ 6) (Ici S₀) :=
    fun A B => (continuousOn_const.div (hRc.pow 5) fun t ht => pow_ne_zero 5 (hRpos t ht)).add
      (continuousOn_const.div (hRc.pow 6) fun t ht => pow_ne_zero 6 (hRpos t ht))
  have hμ : ∀ A B : ℝ, ∀ t, S₀ ≤ t → |A / R t ^ 5 + B / R t ^ 6| ≤
      (|A| / (k ^ 5 * S₀ ^ 2) + |B| / (k ^ 6 * S₀ ^ 3)) / t ^ 3 :=
    fun A B t ht => ray_coefficient_le hk hS₀ ht (hR t ht)
  intro t ht
  exact ⟨rows_eq_of_jacobi hS₀ (by positivity) hE₁ hE₁' hF₁ hF₁' (hμc A₁ B₁) (hμ A₁ B₁) h₁ h₁' t ht,
    rows_eq_of_jacobi hS₀ (by positivity) hE₂ hE₂' hF₂ hF₂' (hμc A₂ B₂) (hμ A₂ B₂) h₂ h₂' t ht⟩

/-- **Theorem 15 (`thm:equal`): Schwarzschild-sheet rigidity.** At equality the actual parallel
coframe `(E₁, E₂)` and the rows `eq:Schrows` of the tilted Schwarzschild sheet,
`F₁'' = λF₁`, `F₂'' = -λF₂`, `λ = 3ad²/(2R⁵)`, have the same asymptote `(s + c)Id - H + O(1/s)`,
hence coincide on the whole sheet; in particular every positive Jacobian-type quantity of the
actual coframe (`det E > 0`) holds for the Schwarzschild rows. -/
theorem schwarzschild_rows_rigidity {E₁ E₂ F₁ F₂ E₁' E₂' F₁' F₂' : ℝ → V} {R : ℝ → ℝ}
    {a d k S₀ : ℝ} (hS₀ : 0 < S₀) (hk : 0 < k) (hR : ∀ t, S₀ ≤ t → k * t ≤ R t)
    (hRc : ContinuousOn R (Ici S₀))
    (hE₁ : ∀ t, S₀ ≤ t → HasDerivAt E₁ (E₁' t) t)
    (hE₁' : ∀ t, S₀ ≤ t → HasDerivAt E₁' ((3 * a * d ^ 2 / (2 * R t ^ 5)) • E₁ t) t)
    (hF₁ : ∀ t, S₀ ≤ t → HasDerivAt F₁ (F₁' t) t)
    (hF₁' : ∀ t, S₀ ≤ t → HasDerivAt F₁' ((3 * a * d ^ 2 / (2 * R t ^ 5)) • F₁ t) t)
    (hE₂ : ∀ t, S₀ ≤ t → HasDerivAt E₂ (E₂' t) t)
    (hE₂' : ∀ t, S₀ ≤ t → HasDerivAt E₂' ((-(3 * a * d ^ 2 / (2 * R t ^ 5))) • E₂ t) t)
    (hF₂ : ∀ t, S₀ ≤ t → HasDerivAt F₂ (F₂' t) t)
    (hF₂' : ∀ t, S₀ ≤ t → HasDerivAt F₂' ((-(3 * a * d ^ 2 / (2 * R t ^ 5))) • F₂ t) t)
    (h₁ : Tendsto (fun t => E₁ t - F₁ t) atTop (𝓝 0))
    (h₁' : Tendsto (fun t => E₁' t - F₁' t) atTop (𝓝 0))
    (h₂ : Tendsto (fun t => E₂ t - F₂ t) atTop (𝓝 0))
    (h₂' : Tendsto (fun t => E₂' t - F₂' t) atTop (𝓝 0))
    (J : V → V → ℝ) (hJ : ∀ t, S₀ ≤ t → 0 < J (E₁ t) (E₂ t)) :
    (∀ t, S₀ ≤ t → E₁ t = F₁ t ∧ E₂ t = F₂ t) ∧ ∀ t, S₀ ≤ t → 0 < J (F₁ t) (F₂ t) := by
  have e1 : ∀ t, 3 * a * d ^ 2 / (2 * R t ^ 5) = 3 * a * d ^ 2 / 2 / R t ^ 5 + 0 / R t ^ 6 :=
    fun t => by ring
  have e2 : ∀ t, -(3 * a * d ^ 2 / (2 * R t ^ 5)) =
      -(3 * a * d ^ 2 / 2) / R t ^ 5 + 0 / R t ^ 6 := fun t => by ring
  have key := rows_rigidity (A₁ := 3 * a * d ^ 2 / 2) (B₁ := 0) (A₂ := -(3 * a * d ^ 2 / 2))
    (B₂ := 0) hS₀ hk hR hRc hE₁ (fun t ht => by rw [← e1]; exact hE₁' t ht) hF₁
    (fun t ht => by rw [← e1]; exact hF₁' t ht) hE₂ (fun t ht => by rw [← e2]; exact hE₂' t ht)
    hF₂ (fun t ht => by rw [← e2]; exact hF₂' t ht) h₁ h₁' h₂ h₂'
  refine ⟨key, fun t ht => ?_⟩
  obtain ⟨k1, k2⟩ := key t ht
  rw [← k1, ← k2]
  exact hJ t ht

/-- **The charged rigidity at `ν = 0`.** The rows of a tilted Reissner–Nordström sheet solve
`F₁'' = λ_Q F₁` and `F₂'' = -(λ_Q + 2C₀²)F₂` (`row1_jacobi`, `row2_jacobi`,
`rn_row2_coefficient`, `rn_g_jacobi`), with `λ_Q = 3a_Q d²/(2R⁵) - 4q²d²/R⁶`, `C₀ = qd/R³`; an
actual coframe with the same row equations and asymptote coincides with them. -/
theorem rn_rows_rigidity {E₁ E₂ F₁ F₂ E₁' E₂' F₁' F₂' : ℝ → V} {R : ℝ → ℝ}
    {a q d k S₀ : ℝ} (hS₀ : 0 < S₀) (hk : 0 < k) (hR : ∀ t, S₀ ≤ t → k * t ≤ R t)
    (hRc : ContinuousOn R (Ici S₀))
    (hE₁ : ∀ t, S₀ ≤ t → HasDerivAt E₁ (E₁' t) t)
    (hE₁' : ∀ t, S₀ ≤ t → HasDerivAt E₁' (lamQ a q d (R t) • E₁ t) t)
    (hF₁ : ∀ t, S₀ ≤ t → HasDerivAt F₁ (F₁' t) t)
    (hF₁' : ∀ t, S₀ ≤ t → HasDerivAt F₁' (lamQ a q d (R t) • F₁ t) t)
    (hE₂ : ∀ t, S₀ ≤ t → HasDerivAt E₂ (E₂' t) t)
    (hE₂' : ∀ t, S₀ ≤ t →
      HasDerivAt E₂' ((-(lamQ a q d (R t) + 2 * C0 q d (R t) ^ 2)) • E₂ t) t)
    (hF₂ : ∀ t, S₀ ≤ t → HasDerivAt F₂ (F₂' t) t)
    (hF₂' : ∀ t, S₀ ≤ t →
      HasDerivAt F₂' ((-(lamQ a q d (R t) + 2 * C0 q d (R t) ^ 2)) • F₂ t) t)
    (h₁ : Tendsto (fun t => E₁ t - F₁ t) atTop (𝓝 0))
    (h₁' : Tendsto (fun t => E₁' t - F₁' t) atTop (𝓝 0))
    (h₂ : Tendsto (fun t => E₂ t - F₂ t) atTop (𝓝 0))
    (h₂' : Tendsto (fun t => E₂' t - F₂' t) atTop (𝓝 0)) :
    ∀ t, S₀ ≤ t → E₁ t = F₁ t ∧ E₂ t = F₂ t := by
  have e1 : ∀ t, lamQ a q d (R t) =
      3 * aQ a q * d ^ 2 / 2 / R t ^ 5 + (-(4 * q ^ 2 * d ^ 2)) / R t ^ 6 :=
    fun t => by unfold lamQ; ring
  have e2 : ∀ t, -(lamQ a q d (R t) + 2 * C0 q d (R t) ^ 2) =
      -(3 * aQ a q * d ^ 2 / 2) / R t ^ 5 + (2 * q ^ 2 * d ^ 2) / R t ^ 6 :=
    fun t => by unfold lamQ C0; ring
  exact rows_rigidity hS₀ hk hR hRc hE₁ (fun t ht => by rw [← e1]; exact hE₁' t ht) hF₁
    (fun t ht => by rw [← e1]; exact hF₁' t ht) hE₂ (fun t ht => by rw [← e2]; exact hE₂' t ht)
    hF₂ (fun t ht => by rw [← e2]; exact hF₂' t ht) h₁ h₁' h₂ h₂'

end Rows

/-! ## Theorem 16: the Fefferman–Graham end -/

/-- **A Fefferman–Graham cut family** (`thm:ads`). On the sky probability space `(Ω, P)`
(`P = dΩ/4π`) with unit direction field `𝐧`, the uniformized cuts `S_z`, `0 < z < z₀ ≤ 1`, have
`r³ = L³q/z³` with `|q - 1| ≤ Cz²` (`r = L(1 - z²/4 + O(z³))/z`), and their charge density
`F = F_τ + ν` satisfies `|L²F - (3/2)z³H_tt| ≤ Cz⁴` (`F_expansion`), with `|H_tt| ≤ M`. -/
structure FGEnd (Ω : Type*) [MeasurableSpace Ω] where
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  L : ℝ
  z₀ : ℝ
  C : ℝ
  M : ℝ
  q : ℝ → Ω → ℝ
  F : ℝ → Ω → ℝ
  Htt : Ω → ℝ
  n : Ω → E3
  hL : 0 < L
  hz₀ : 0 < z₀
  hz₀1 : z₀ ≤ 1
  hC : 0 ≤ C
  hq : ∀ z ∈ Ioo 0 z₀, ∀ x, |q z x - 1| ≤ C * z ^ 2
  hqpos : ∀ z ∈ Ioo 0 z₀, ∀ x, 0 < q z x
  hqm : ∀ z ∈ Ioo 0 z₀, AEStronglyMeasurable (q z) P
  hF : ∀ z ∈ Ioo 0 z₀, ∀ x, |L ^ 2 * F z x - 3 / 2 * z ^ 3 * Htt x| ≤ C * z ^ 4
  hM : ∀ x, |Htt x| ≤ M
  hFi : ∀ z ∈ Ioo 0 z₀, Integrable (F z) P
  hHi : Integrable Htt P
  hn : AEStronglyMeasurable n P
  hnb : ∀ x, ‖n x‖ ≤ 1

namespace FGEnd

variable {Ω : Type*} [MeasurableSpace Ω] (X : FGEnd Ω)

attribute [instance] FGEnd.prob

/-- The charge density `r³(F_τ + ν)` on `S_z`. -/
def dens (z : ℝ) (x : Ω) : ℝ := X.L ^ 3 * X.q z x / z ^ 3 * X.F z x

/-- The observed energy `½⟨r³(F_τ + ν)⟩` of `S_z` (`eq:mass`). -/
def energy (z : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ x, X.dens z x ∂X.P

/-- The observed conformal dipole `½⟨𝐧 r³(F_τ + ν)⟩` of `S_z`. -/
def dipole (z : ℝ) : E3 := (1 / 2 : ℝ) • ∫ x, X.dens z x • X.n x ∂X.P

/-- The boundary energy `(3L/4)⟨H_tt⟩ = (3L/16π)∫H_tt dΩ` (`eq:boundary`). -/
def Ebdry : ℝ := 3 * X.L / 4 * ∫ x, X.Htt x ∂X.P

/-- The boundary dipole `(3L/4)⟨𝐧 H_tt⟩`. -/
def Dbdry : E3 := (3 * X.L / 4) • ∫ x, X.Htt x • X.n x ∂X.P

lemma dens_bound : ∀ z ∈ Ioo 0 X.z₀, ∀ x,
    |X.dens z x - 3 * X.L / 2 * X.Htt x| ≤
      X.L * (3 / 2 * X.C * X.M + (1 + X.C) * X.C) * z := fun z hz x =>
  density_bound X.hL hz.1 (le_trans hz.2.le X.hz₀1) X.hC (X.hM x) (X.hq z hz x) (X.hF z hz x)

lemma integrable_dens : ∀ z ∈ Ioo 0 X.z₀, Integrable (X.dens z) X.P := fun z hz =>
  by
    have hm : AEStronglyMeasurable (fun x => X.L ^ 3 * X.q z x / z ^ 3) X.P :=
      (show Continuous (fun y : ℝ => X.L ^ 3 * y / z ^ 3) by fun_prop).comp_aestronglyMeasurable
        (X.hqm z hz)
    refine (((X.hHi.const_mul (3 * X.L / 2)).norm).add
      (integrable_const (X.L * (3 / 2 * X.C * X.M + (1 + X.C) * X.C) * z))).mono'
      (hm.mul (X.hFi z hz).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have h := X.dens_bound z hz x
    change ‖X.dens z x‖ ≤ ‖3 * X.L / 2 * X.Htt x‖ + _
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (X.dens z x) (3 * X.L / 2 * X.Htt x)]

/-- **`eq:boundary`, energy**: `𝓔(S_z) → (3L/4)⟨H_tt⟩` as `z ↓ 0`. -/
theorem tendsto_energy : Tendsto X.energy (𝓝[>] 0) (𝓝 X.Ebdry) := by
  have h := boundary_charge_tendsto (V := ℝ) (w := fun _ => (1 : ℝ)) X.hz₀ X.integrable_dens
    (X.hHi.const_mul (3 * X.L / 2)) aestronglyMeasurable_const (fun _ => by simp) X.dens_bound
  simp only [smul_eq_mul, mul_one] at h
  have h2 := h.const_mul (1 / 2 : ℝ)
  unfold energy Ebdry
  rw [integral_const_mul] at h2
  convert h2 using 2
  ring

/-- **`eq:boundary`, dipole**: `𝐃(S_z) → (3L/4)⟨𝐧 H_tt⟩` as `z ↓ 0`. -/
theorem tendsto_dipole : Tendsto X.dipole (𝓝[>] 0) (𝓝 X.Dbdry) := by
  have h := boundary_charge_tendsto (w := X.n) (ρ₀ := fun x => 3 * X.L / 2 * X.Htt x) X.hz₀
    X.integrable_dens (X.hHi.const_mul (3 * X.L / 2)) X.hn X.hnb X.dens_bound
  have h2 := h.const_smul (1 / 2 : ℝ)
  unfold dipole Dbdry
  convert h2 using 2
  simp_rw [mul_smul]
  rw [integral_smul, smul_smul]
  congr 1
  ring

end FGEnd

/-- **A charged Fefferman–Graham end** (`thm:ads` with `thm:charge`): the charged observation is
within `C_c z` of the uncharged one (`P, B_M = O(z²)`), `a∘(z) → a∘`, and the finite charged
inequality holds on every cut `S_z`. -/
structure ChargedFGEnd (Ω : Type*) [MeasurableSpace Ω] extends FGEnd Ω where
  aC : ℝ
  Q : ℝ
  ν : ℝ
  Cc : ℝ
  Ech : ℝ → ℝ
  Dch : ℝ → E3
  aCz : ℝ → ℝ
  haC : 0 < aC
  hν : 0 < ν
  curvature : ν = 1 / L ^ 2
  hCc : 0 ≤ Cc
  limaC : Tendsto aCz (𝓝[>] 0) (𝓝 aC)
  corrE : ∀ z ∈ Ioo 0 z₀, |Ech z - toFGEnd.energy z| ≤ Cc * z
  corrD : ∀ z ∈ Ioo 0 z₀, ‖Dch z - toFGEnd.dipole z‖ ≤ Cc * z
  finite : ∀ z ∈ Ioo 0 z₀, Real.sqrt (‖Dch z‖ ^ 2 + mCharged ν Q (aCz z) ^ 2) ≤ Ech z

namespace ChargedFGEnd

variable {Ω : Type*} [MeasurableSpace Ω] (X : ChargedFGEnd Ω)

/-- The clamp `z ↦ min z (z₀/2)`, which lands in `(0, z₀)` for `z > 0`. -/
def clamp (z : ℝ) : ℝ := min z (X.z₀ / 2)

lemma clamp_mem {z : ℝ} (hz : 0 < z) : X.clamp z ∈ Ioo 0 X.z₀ := by
  have h0 := X.hz₀
  refine ⟨lt_min hz (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩

lemma clamp_le (z : ℝ) : X.clamp z ≤ z := min_le_left _ _

lemma clamp_eventually : ∀ᶠ z in 𝓝[>] (0 : ℝ), X.clamp z = z := by
  filter_upwards [Ioo_mem_nhdsGT (half_pos X.hz₀)] with z hz
  exact min_eq_left hz.2.le

lemma tendsto_comp_clamp {β : Type*} [TopologicalSpace β] {f : ℝ → β} {b : β}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 b)) : Tendsto (fun z => f (X.clamp z)) (𝓝[>] 0) (𝓝 b) :=
  hf.congr' (X.clamp_eventually.mono fun z hz => by show f z = f (X.clamp z); rw [hz])

/-- **The `AdSEnd` record with derived limits**: `limE` and `limD` are the boundary charge limits
`FGEnd.tendsto_energy`, `FGEnd.tendsto_dipole` (on the clamped family, which agrees with the
original one for `z < z₀/2`). -/
def toAdSEnd : AdSEnd where
  aC := X.aC
  Q := X.Q
  ν := X.ν
  Cc := X.Cc
  Elim := X.Ebdry
  Dlim := X.Dbdry
  En := fun z => X.energy (X.clamp z)
  Ech := fun z => X.Ech (X.clamp z)
  Dv := fun z => X.dipole (X.clamp z)
  Dch := fun z => X.Dch (X.clamp z)
  aCz := fun z => X.aCz (X.clamp z)
  haC := X.haC
  hν := X.hν
  limE := X.tendsto_comp_clamp X.tendsto_energy
  limD := X.tendsto_comp_clamp X.tendsto_dipole
  limaC := X.tendsto_comp_clamp X.limaC
  corrE := fun z hz => (X.corrE _ (X.clamp_mem hz)).trans
    (mul_le_mul_of_nonneg_left (X.clamp_le z) X.hCc)
  corrD := fun z hz => (X.corrD _ (X.clamp_mem hz)).trans
    (mul_le_mul_of_nonneg_left (X.clamp_le z) X.hCc)
  finite := fun z hz => X.finite (X.clamp z) (X.clamp_mem hz)

/-- **Theorem 16 (`thm:ads`) with charge**: the boundary charge `(3L/4)⟨(1, 𝐧)H_tt⟩` satisfies
`𝓔 ≥ √(|𝐃|² + m_{ν,Q}(a∘)²)`. -/
theorem ads_charged_bound :
    Real.sqrt (‖X.Dbdry‖ ^ 2 + mCharged X.ν X.Q X.aC ^ 2) ≤ X.Ebdry :=
  X.toAdSEnd.charged_bound

end ChargedFGEnd

/-- **The equality case of Theorem 16: an affine area radius.** Let `v` (with `v² = dA_q/dΩ`) be
`C²` on `[0, ∞)` with `v'' ≤ 0` (focusing). If along cuts with endpoints `S_k → ∞` and scalings
`ϰ_k ≥ c > 0` the deficits `u_k - r_{i,k} = ϰ_k(v(S_k) - S_k v'(S_k) - v(0))` tend to zero (as
forced by equality, `eq:balance` and the power-mean inequality), then `v'' = 0` and
`v(t) = v(0) + t v'(0)`: the sheet has the radial profile `r = s + a∘` of `eq:radial`. -/
theorem ads_equality_affine {v v' v'' : ℝ → ℝ} (hv : ∀ t, 0 ≤ t → HasDerivAt v (v' t) t)
    (hv' : ∀ t, 0 ≤ t → HasDerivAt v' (v'' t) t) (hc : ContinuousOn v'' (Ici 0))
    (hneg : ∀ t, 0 ≤ t → v'' t ≤ 0) {S : ℕ → ℝ} {ϰ : ℕ → ℝ} {c : ℝ} (hc0 : 0 < c)
    (hS : Tendsto S atTop atTop) (hS0 : ∀ k, 0 ≤ S k) (hϰ : ∀ k, c ≤ ϰ k)
    (hdef : Tendsto (fun k => ϰ k * (v (S k) - S k * v' (S k) - v 0)) atTop (𝓝 0)) :
    (∀ t, 0 < t → v'' t = 0) ∧ ∀ t, 0 ≤ t → v t = v 0 + t * v' 0 := by
  have hibp : ∀ k, v (S k) - S k * v' (S k) - v 0 = ∫ t in (0 : ℝ)..S k, t * (-v'' t) :=
    fun k => ibp_profile (hS0 k) (fun t ht => hv t ht.1) (fun t ht => hv' t ht.1)
      (hc.mono Icc_subset_Ici_self)
  have hnn : ∀ k, 0 ≤ ∫ t in (0 : ℝ)..S k, t * (-v'' t) := fun k =>
    intervalIntegral.integral_nonneg (hS0 k) fun t ht => mul_nonneg ht.1 (by linarith [hneg t ht.1])
  have hlim : Tendsto (fun k => ∫ t in (0 : ℝ)..S k, t * (-v'' t)) atTop (𝓝 0) := by
    have hd := hdef.div_const c
    rw [zero_div] at hd
    refine squeeze_zero (fun k => hnn k) (fun k => ?_) hd
    rw [← hibp k, le_div_iff₀ hc0]
    have := hnn k
    rw [← hibp k] at this
    nlinarith [hϰ k]
  have hzero := vpp_eq_zero_of_tendsto hc hneg hS hlim
  refine ⟨hzero, fun t ht => ?_⟩
  have hv'0 : ∀ x ∈ Icc 0 t, HasDerivAt v' 0 x := fun x hx => by
    rcases eq_or_lt_of_le hx.1 with h | h
    · have := hv' x hx.1
      have hval : v'' x = 0 := by
        have hcx : Tendsto v'' (𝓝[>] 0) (𝓝 (v'' 0)) :=
          ((hc 0 (le_refl _)).mono Ioi_subset_Ici_self).tendsto
        have hlim0 : Tendsto v'' (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hzero y hy).symm)
        rw [← h]
        exact tendsto_nhds_unique hcx hlim0
      rwa [hval] at this
    · have := hv' x hx.1
      rwa [hzero x h] at this
  exact affine_of_vpp_zero (fun x hx => hv x hx.1) hv'0 t ⟨ht, le_rfl⟩

/-! ### The Schwarzschild–AdS witnesses -/

/-- **The Schwarzschild–AdS cut family** on the one-point sky: the round cuts of radius
`r = L(1 - z²/4)/z` (`q = (1 - z²/4)³`) with charge density `F_τ + ν = 2m/r³` (`radial_density`)
and boundary data `H_tt = 4m/(3L)`; the hypotheses are `sads_cut_hypotheses`. -/
def sadsFGEnd (m : ℝ) {L : ℝ} (hL : 0 < L) : FGEnd Unit where
  P := Measure.dirac ()
  L := L
  z₀ := 1
  C := max 1 (4 * |m| / L)
  M := |4 * m / (3 * L)|
  q := fun z _ => (1 - z ^ 2 / 4) ^ 3
  F := fun z _ => 2 * m / (L * (1 - z ^ 2 / 4) / z) ^ 3
  Htt := fun _ => 4 * m / (3 * L)
  n := fun _ => 0
  hL := hL
  hz₀ := one_pos
  hz₀1 := le_rfl
  hC := le_trans zero_le_one (le_max_left _ _)
  hqpos := fun z hz _ => pow_pos (by nlinarith [hz.1, hz.2]) _
  hqm := fun _ _ => aestronglyMeasurable_const
  hq := fun z hz _ => by
    have h := (sads_cut_hypotheses (m := m) hL hz.1 hz.2.le).1
    rw [show z * (L * (1 - z ^ 2 / 4) / z) / L = 1 - z ^ 2 / 4 by
      have := hz.1.ne'; have := hL.ne'; field_simp] at h
    exact h.trans (le_mul_of_one_le_left (sq_nonneg z) (le_max_left _ _))
  hF := fun z hz _ => by
    have h := (sads_cut_hypotheses (m := m) hL hz.1 hz.2.le).2
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  hM := fun _ => le_rfl
  hFi := fun z _ => integrable_const _
  hHi := integrable_const _
  hn := aestronglyMeasurable_const
  hnb := fun _ => by simp

/-- The Schwarzschild–AdS cuts observe exactly the energy `m`. -/
theorem sadsFGEnd_energy (m : ℝ) {L : ℝ} (hL : 0 < L) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (sadsFGEnd m hL).energy z = m := by
  show (1 / 2 : ℝ) * ∫ _ : Unit, L ^ 3 * (1 - z ^ 2 / 4) ^ 3 / z ^ 3 *
    (2 * m / (L * (1 - z ^ 2 / 4) / z) ^ 3) ∂(Measure.dirac ()) = m
  rw [integral_const, probReal_univ, one_smul]
  have hz0 := hz.1.ne'
  have hz1 : z < 1 := hz.2
  have ha : 1 - z ^ 2 / 4 ≠ 0 := by nlinarith [hz.1]
  have h4 : (4 : ℝ) - z ^ 2 ≠ 0 := by nlinarith [hz.1]
  have := hL.ne'
  field_simp

/-- The Schwarzschild–AdS cuts observe zero conformal dipole (one-point sky, `𝐧 = 0`). -/
theorem sadsFGEnd_dipole (m : ℝ) {L : ℝ} (hL : 0 < L) (z : ℝ) :
    (sadsFGEnd m hL).dipole z = 0 := by
  show (1 / 2 : ℝ) • ∫ x : Unit, (sadsFGEnd m hL).dens z x • (0 : E3) ∂(Measure.dirac ()) = 0
  simp

/-- The Schwarzschild–AdS boundary charge is `(m, 0)`. -/
theorem sadsFGEnd_bdry (m : ℝ) {L : ℝ} (hL : 0 < L) :
    (sadsFGEnd m hL).Ebdry = m ∧ (sadsFGEnd m hL).Dbdry = 0 := by
  constructor
  · show 3 * L / 4 * ∫ _ : Unit, 4 * m / (3 * L) ∂(Measure.dirac ()) = m
    rw [integral_const, probReal_univ, one_smul]
    exact (sads_boundary_value hL.ne').1
  · show (3 * L / 4) • ∫ _ : Unit, (4 * m / (3 * L)) • (0 : E3) ∂(Measure.dirac ()) = 0
    simp

/-- **The exact Schwarzschild–AdS end**: an `FGEnd` whose observed energy is `m` on every cut and
whose boundary charge (`eq:boundary`) is `(m, 0)`. -/
theorem exists_fgEnd_sads (m : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ X : FGEnd Unit, X.L = L ∧ X.Ebdry = m ∧ X.Dbdry = 0 ∧
      ∀ z ∈ Ioo 0 X.z₀, X.energy z = m :=
  ⟨sadsFGEnd m hL, rfl, (sadsFGEnd_bdry m hL).1, (sadsFGEnd_bdry m hL).2,
    fun _ hz => sadsFGEnd_energy m hL hz⟩

/-- **The threshold Schwarzschild–AdS end as a charged Fefferman–Graham end**: with
`ν = 1/L²`, `Q = 0` and mass `m = m_{ν,0}(a∘)`, the Schwarzschild–AdS cut family is a
`ChargedFGEnd`; its `AdSEnd` has derived limits and the bound of `ads_charged_bound` is attained. -/
def sadsChargedFGEnd {aC L : ℝ} (haC : 0 < aC) (hL : 0 < L) : ChargedFGEnd Unit where
  toFGEnd := sadsFGEnd (mCharged (1 / L ^ 2) 0 aC) hL
  aC := aC
  Q := 0
  ν := 1 / L ^ 2
  Cc := 0
  Ech := fun z => (sadsFGEnd (mCharged (1 / L ^ 2) 0 aC) hL).energy z
  Dch := fun z => (sadsFGEnd (mCharged (1 / L ^ 2) 0 aC) hL).dipole z
  aCz := fun _ => aC
  haC := haC
  hν := by positivity
  curvature := rfl
  hCc := le_rfl
  limaC := tendsto_const_nhds
  corrE := fun z _ => by simp
  corrD := fun z _ => by simp
  finite := fun z hz => by
    have hz' : z ∈ Ioo (0 : ℝ) 1 := hz
    show Real.sqrt (‖(sadsFGEnd (mCharged (1 / L ^ 2) 0 aC) hL).dipole z‖ ^ 2 +
      mCharged (1 / L ^ 2) 0 aC ^ 2) ≤ (sadsFGEnd (mCharged (1 / L ^ 2) 0 aC) hL).energy z
    rw [sadsFGEnd_dipole, sadsFGEnd_energy _ hL hz', norm_zero, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (mCharged_pos haC (by positivity)).le]

/-- **Theorem 16 is attained by Schwarzschild–AdS**: the boundary charge of the threshold
Schwarzschild–AdS end equals `m_{1/L², 0}(a∘) = (a∘ + a∘³/L²)/2`, and the bound
`ads_charged_bound` holds with equality. -/
theorem sads_ads_equality {aC L : ℝ} (haC : 0 < aC) (hL : 0 < L) :
    (sadsChargedFGEnd haC hL).Ebdry = mν (1 / L ^ 2) aC ∧
      Real.sqrt (‖(sadsChargedFGEnd haC hL).Dbdry‖ ^ 2 +
        mCharged (sadsChargedFGEnd haC hL).ν (sadsChargedFGEnd haC hL).Q
          (sadsChargedFGEnd haC hL).aC ^ 2) = (sadsChargedFGEnd haC hL).Ebdry := by
  have hb := sadsFGEnd_bdry (mCharged (1 / L ^ 2) 0 aC) hL
  have hE : (sadsChargedFGEnd haC hL).Ebdry = mCharged (1 / L ^ 2) 0 aC := hb.1
  have hD : (sadsChargedFGEnd haC hL).Dbdry = 0 := hb.2
  refine ⟨by rw [hE, mCharged_uncharged haC (by positivity)], ?_⟩
  rw [hD, hE, norm_zero, zero_pow two_ne_zero, zero_add]
  show Real.sqrt (mCharged (1 / L ^ 2) 0 aC ^ 2) = mCharged (1 / L ^ 2) 0 aC
  exact Real.sqrt_sq (mCharged_pos haC (by positivity)).le

end

end NullPenrose.Uniformization
