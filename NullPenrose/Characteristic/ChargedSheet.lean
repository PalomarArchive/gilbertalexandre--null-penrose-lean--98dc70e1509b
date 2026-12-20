module

public import NullPenrose.Characteristic.SmoothBalance
public import NullPenrose.ChargedPenrose

/-!
# Non-radial Einstein–Maxwell–`Λ` sheets: coordinate `eq:flatprice` and `thm:charge`

`ChargedPenrose.ChargedData` takes the flat price `eq:flatprice`, the balance with the volume term,
`eq:flat`, `eq:restart` and the level flux bound as record fields, and `NullConstraints` derives
them only for radial cones. Here the charged bound is derived on a **`ChargedSheet`**: a
`SmoothBalanceSheet` (moving break `T(x)`, angularly varying `r = exp ℓ`, focusing `j ≥ 0`,
connection one-form `w`, so that `lem:balance` is a theorem) carrying a Maxwell field with normal
electric component `P = 𝓕(ℓ, n)` and magnetic component `B_M` subject to

* the two intrinsic Maxwell equations `eq:chgauss` with no transverse current (`t = 0`):
  `(r²P)' = 0`, `(r²B_M)' = 0` along every generator on `0 < s < T`;
* `e ≥ P² + B_M²` (the remaining matter has `e_N ≥ 0`), and `p₀ ≥ 0`.

The charge densities `ρ_E = r²P = r_i²P(0)`, `ρ_B = r²B_M` may vary over the sky, and
`Q = |⟨ρ_E + iρ_B⟩|` (`Qc`, invariant under the constant duality rotation). Beyond the break the
data are continued by the Coulomb tail (`r = s + u`, `r²(P + iB_M)` constant along rays, `e = P²
+ B_M²`); the observed energy `eq:chobs` is `2𝓔_ch = 2𝓔 + ⟨R₁³(P_g² + B_g²)⟩` with `P_g = P(T)`.

Results:

* `balance_ch`: `2𝓔_ch = 2𝓔_*^{ch} + ν⟨u³ + 3∫_0^T((s + u)² - r²)⟩`, `2𝓔_*^{ch}` including the
  appended Coulomb integral `∫_T^∞ r²e = (ρ_E² + ρ_B²)/R₁`;
* `master`: for every real `k`,
  `2𝓔_*^{ch} ≥ ⟨r_i²p₀⟩ + (1 - k²)⟨u⟩ + ⟨𝒳_N⟩ + 2kQ`, where `𝒳_N` is the flux of the remaining
  fields `|w|_h² + r²e_N` (`XN`). The proof uses the ray-wise Gauss law, the cone comparison
  `r ≤ s + u` (from focusing), the pointwise square `ρ²/u - 2kρ + k²u = (ρ - ku)²/u` and the
  duality direction of `⟨ρ_E + iρ_B⟩`;
* `flatprice` (**`eq:flatprice`**): `2𝓔_*^{ch} - ⟨r_i²p₀⟩ ≥ (1 - ϑ²)a∘ + 2ϑQ` for `0 ≤ ϑ ≤ 1`,
  given the uncharged comparison `a∘ ≤ ⟨u + 𝒳_N⟩` (Theorem 12, `eq:flat`, for the remaining
  fields);
* `thm_charge_coordinate` (**`thm:charge`**, energy bound): `𝓔_ch ≥ m_{ν,Q}(a∘)`, for `ν ≥ 0`,
  whenever `Q ≥ a∘` or the uncharged comparison holds. In the overcharged regime `Q ≥ a∘`, and
  whenever `⟨u⟩ ≥ a∘` (e.g. a round first cut), **no comparison hypothesis is needed**
  (`thm_charge_coordinate_of_overcharged`, `thm_charge_coordinate_of_mean`).

Witnesses: `exists_nonradial_charged` (a moving break `T = 1 + cos θ/4`, angularly varying
`u = r_i = 1 + cos θ/8`, nonzero tangent current, electric density `ρ_E = 2 + cos θ/2`, `ν = 1`),
and `rn_ads_equality` (the Reissner–Nordström–AdS sheet `r = s + 1`, `ρ_E = 1/2`, `p₀ = 0`,
`ν = 1`, on which `𝓔_ch = m_{ν,Q}(a∘) = 9/8`).

Caveat: the transverse current `t = 𝓕(ℓ, ·)|_{TS}` vanishes here. With `t ≠ 0` the ray charges are
not conserved and the paper derives `eq:flatprice` from the full identity `eq:chidentity`.
-/

@[expose] public section

namespace NullPenrose.Characteristic

open Real MeasureTheory Set Filter Topology NullPenrose.SphereCalculus
  NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose

noncomputable section

/-! ## Sky integrals -/

lemma int_C2 {F : ℝ → ℝ → ℝ} (hF : C2 F) : Integrable (fun ω : ℝ × ℝ => F ω.1 ω.2) skyProb :=
  integrable_skyProb hF.continuousOn

lemma integral_pos_sky {f : ℝ × ℝ → ℝ} (hf : ∀ ω, 0 < f ω) (hi : Integrable f skyProb) :
    0 < ∫ ω, f ω ∂skyProb := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hf ω).le) hi]
  have : Function.support f = univ := eq_univ_of_forall fun ω => (hf ω).ne'
  rw [this, measure_univ]
  exact one_pos

lemma integral_const_sky (c : ℝ) : ∫ _ω : ℝ × ℝ, c ∂skyProb = c := by simp

/-- `2𝓔_*` as the sky mean of its closed-form ray integrand. -/
lemma Estar2_int (D : BalanceDatum) : D.Estar2 = ∫ ω, D.RHS ω.1 ω.2 ∂skyProb := by
  rw [D.Estar2_eq, BalanceDatum.skyProb_I2 D.C2_RHS]

/-- A function with zero derivative on `(0, T)`, continuous, is constant on `[0, T]`. -/
lemma const_on_Icc {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f 0 s)
    {s : ℝ} (hs : s ∈ Icc 0 T) : f s = f 0 := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h hf.continuousOn
      (fun t ht => hd t ⟨ht.1, ht.2.trans_le hs.2⟩)
    have h2 : (f s - f 0) / (s - 0) = 0 := hc.symm
    rcases div_eq_zero_iff.1 h2 with h3 | h3
    · linarith
    · exfalso; linarith

/-! ## The charged sheet -/

/-- **A non-radial Einstein–Maxwell–`Λ` sheet.** A `SmoothBalanceSheet` with a Maxwell field whose
normal electric and magnetic components `P`, `B_M` satisfy `eq:chgauss` with `t = 0` along every
generator, whose energy is part of `e`, and a nonnegative initial transverse expansion. -/
structure ChargedSheet extends SmoothBalanceSheet where
  /-- the normal electric field `P = 𝓕(ℓ, n)` -/
  P : ℝ × V3 → ℝ
  /-- the magnetic field `B_M`, `𝓕|_{TS} = B_M dA_q` -/
  B : ℝ × V3 → ℝ
  hP : Continuous P
  hB : Continuous B
  /-- `eq:chgauss`, electric, with `t = 0`: `(r²P)' = 0` -/
  gaussE : ∀ θ φ, ∀ s ∈ Ioo 0 (T (nVec θ φ)),
    HasDerivAt (fun s => exp (ℓ (s, nVec θ φ)) ^ 2 * P (s, nVec θ φ)) 0 s
  /-- `eq:chgauss`, magnetic, with `t = 0`: `(r²B_M)' = 0` -/
  gaussB : ∀ θ φ, ∀ s ∈ Ioo 0 (T (nVec θ φ)),
    HasDerivAt (fun s => exp (ℓ (s, nVec θ φ)) ^ 2 * B (s, nVec θ φ)) 0 s
  /-- `e = P² + B_M² + e_N` with `e_N ≥ 0` -/
  energy : ∀ s θ φ, P (s, nVec θ φ) ^ 2 + B (s, nVec θ φ) ^ 2 ≤ e (s, nVec θ φ)
  hp0nn : ∀ θ φ, 0 ≤ p0 (nVec θ φ)

namespace ChargedSheet

variable (X : ChargedSheet)

/-- The coordinate `BalanceDatum` of the sheet. -/
abbrev D : BalanceDatum := X.toSmoothBalanceSheet.toDatum

/-- The electric ray density `ρ_E = r²P = r_i²P(0)`. -/
def Gc (θ φ : ℝ) : ℝ := X.r 0 θ φ ^ 2 * X.P (0, nVec θ φ)

/-- The magnetic ray density `ρ_B = r²B_M`. -/
def Hc (θ φ : ℝ) : ℝ := X.r 0 θ φ ^ 2 * X.B (0, nVec θ φ)

/-- `ρ_E² + ρ_B²`. -/
def cq (θ φ : ℝ) : ℝ := X.Gc θ φ ^ 2 + X.Hc θ φ ^ 2

lemma cq_nonneg (θ φ : ℝ) : 0 ≤ X.cq θ φ := by unfold cq; positivity

lemma cont_r2 (F : ℝ × V3 → ℝ) (hF : Continuous F) (θ φ : ℝ) :
    Continuous fun s => exp (X.ℓ (s, nVec θ φ)) ^ 2 * F (s, nVec θ φ) :=
  ((continuous_exp.comp (X.hℓ.continuous.comp (continuous_id.prodMk continuous_const))).pow 2).mul
    (hF.comp (continuous_id.prodMk continuous_const))

/-- **Conservation of the electric flux along each generator**: `r²P = ρ_E` on `[0, T]`. -/
lemma fluxE (θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (X.T (nVec θ φ))) :
    X.r s θ φ ^ 2 * X.P (s, nVec θ φ) = X.Gc θ φ :=
  const_on_Icc (X.cont_r2 X.P X.hP θ φ) (X.gaussE θ φ) hs

lemma fluxB (θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (X.T (nVec θ φ))) :
    X.r s θ φ ^ 2 * X.B (s, nVec θ φ) = X.Hc θ φ :=
  const_on_Icc (X.cont_r2 X.B X.hB θ φ) (X.gaussB θ φ) hs

/-- `ρ_E² + ρ_B² ≤ r⁴e` on `[0, T]`. -/
lemma cq_le (θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (X.T (nVec θ φ))) :
    X.cq θ φ ≤ X.r s θ φ ^ 4 * X.e (s, nVec θ φ) := by
  have h1 := X.fluxE θ φ hs
  have h2 := X.fluxB θ φ hs
  have hr4 : 0 ≤ X.r s θ φ ^ 4 := by positivity
  calc X.cq θ φ = X.r s θ φ ^ 4 * (X.P (s, nVec θ φ) ^ 2 + X.B (s, nVec θ φ) ^ 2) := by
        rw [cq, ← h1, ← h2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (X.energy s θ φ) hr4

lemma C2_r0 : C2 fun θ φ => X.r 0 θ φ := BalanceDatum.C2_at0 X.C3_r

lemma C2_Gc : C2 X.Gc :=
  (X.C2_r0.fun_pow 2).fun_mul (X.hP.comp ((continuous_const).prodMk continuous_nVec))

lemma C2_Hc : C2 X.Hc :=
  (X.C2_r0.fun_pow 2).fun_mul (X.hB.comp ((continuous_const).prodMk continuous_nVec))

lemma C2_cq : C2 X.cq := (X.C2_Gc.fun_pow 2).fun_add (X.C2_Hc.fun_pow 2)

/-! ### The energies -/

/-- **`eq:chobs`**: `2𝓔_ch = ⟨R₁³(F_{1/3} + ν + P_g² + B_g²)⟩`, with `P_g = P(T)`, `B_g = B_M(T)`
since `t = 0`. -/
def En2ch : ℝ := X.D.En2 + ∫ ω, X.D.R1 ω.1 ω.2 ^ 3 *
  (X.P (X.T (nVec ω.1 ω.2), nVec ω.1 ω.2) ^ 2 + X.B (X.T (nVec ω.1 ω.2), nVec ω.1 ω.2) ^ 2)
  ∂skyProb

/-- The observed charged energy `𝓔_ch`. -/
def Ech : ℝ := X.En2ch / 2

/-- `2𝓔_*` of `eq:flat` with the appended Coulomb integral `∫_T^∞ r²e = ∫_T^∞ (ρ_E² + ρ_B²)/(s +
u)²` (on the tail `r = s + u`, `r²(P + iB_M)` constant along rays). -/
def Estar2ch : ℝ := X.D.Estar2 + ∫ ω, (∫ s in Ioi (X.T (nVec ω.1 ω.2)),
  X.cq ω.1 ω.2 / (s + X.ua (nVec ω.1 ω.2)) ^ 2) ∂skyProb

lemma R1_eq (θ φ : ℝ) : X.D.R1 θ φ = X.R1a (nVec θ φ) := X.T_add_ua _

lemma graph_value (θ φ : ℝ) : X.D.R1 θ φ ^ 3 *
    (X.P (X.T (nVec θ φ), nVec θ φ) ^ 2 + X.B (X.T (nVec θ φ), nVec θ φ) ^ 2) =
    X.cq θ φ / X.D.R1 θ φ := by
  have hT : X.T (nVec θ φ) ∈ Icc 0 (X.T (nVec θ φ)) := ⟨(X.hTpos θ φ).le, le_rfl⟩
  have h1 := X.fluxE θ φ hT
  have h2 := X.fluxB θ φ hT
  rw [X.r_T] at h1 h2
  rw [X.R1_eq, cq, ← h1, ← h2]
  have := X.R1a_ne (nVec θ φ)
  field_simp

lemma tail_value (θ φ : ℝ) : ∫ s in Ioi (X.T (nVec θ φ)),
    X.cq θ φ / (s + X.ua (nVec θ φ)) ^ 2 = X.cq θ φ / X.D.R1 θ φ := by
  have hR : 0 < X.T (nVec θ φ) + X.ua (nVec θ φ) := by rw [X.T_add_ua]; exact X.R1a_pos _
  obtain ⟨i1, e1⟩ := integral_Ioi_coulomb (Q := X.Gc θ φ) hR
  obtain ⟨i2, e2⟩ := integral_Ioi_coulomb (Q := X.Hc θ φ) hR
  have e : (fun s => X.cq θ φ / (s + X.ua (nVec θ φ)) ^ 2) = fun s =>
      X.Gc θ φ ^ 2 / (s + X.ua (nVec θ φ)) ^ 2 + X.Hc θ φ ^ 2 / (s + X.ua (nVec θ φ)) ^ 2 := by
    funext s; rw [cq]; ring
  rw [e, integral_add i1 i2, e1, e2, cq]
  show _ = _ / (X.T (nVec θ φ) + X.ua (nVec θ φ))
  ring

lemma C2_R1 : C2 X.D.R1 := X.D.C2_R1

lemma C2_cqR : C2 fun θ φ => X.cq θ φ / X.D.R1 θ φ :=
  X.C2_cq.div X.C2_R1 fun q => X.D.R1_ne q.1 q.2

lemma En2ch_eq : X.En2ch = X.D.En2 + ∫ ω, X.cq ω.1 ω.2 / X.D.R1 ω.1 ω.2 ∂skyProb := by
  rw [En2ch]; congr 2; funext ω; exact X.graph_value ω.1 ω.2

lemma Estar2ch_eq : X.Estar2ch = X.D.Estar2 + ∫ ω, X.cq ω.1 ω.2 / X.D.R1 ω.1 ω.2 ∂skyProb := by
  rw [Estar2ch]; congr 2; funext ω; exact X.tail_value ω.1 ω.2

/-- **`eq:balance` with the Maxwell field**: `2𝓔_ch = 2𝓔_*^{ch} + ν⟨u³ + 3∫_0^T((s+u)² - r²)⟩`. -/
theorem balance_ch : X.En2ch = X.Estar2ch + X.ν * X.D.cosmo := by
  rw [X.En2ch_eq, X.Estar2ch_eq, X.D.balance]
  have : X.D.ν = X.ν := rfl
  rw [this]
  ring

/-! ### The flux of the remaining fields -/

/-- `∫_0^T r⁻²`. -/
def Iinv (θ φ : ℝ) : ℝ := ∫ s in (0:ℝ)..X.T (nVec θ φ), 1 / X.r s θ φ ^ 2

/-- The appended vacuum flux `|du|²/R₁ - ⟨Z, du⟩ + R₁|Z|²/3` of `w`. -/
def tailc (θ φ : ℝ) : ℝ := ‖X.D.du θ φ‖ ^ 2 / X.D.R1 θ φ -
  inner ℝ (X.D.Z θ φ) (X.D.du θ φ) + X.D.R1 θ φ * ‖X.D.Z θ φ‖ ^ 2 / 3

/-- **The flux of the remaining fields** `∫_0^∞(|w|_h² + r²e_N)`, `e_N = e - P² - B_M²`:
`∫_0^T r²(|w|_q² + e) - (ρ_E² + ρ_B²)∫_0^T r⁻² + (appended `w` flux)`. -/
def XN (θ φ : ℝ) : ℝ := X.D.Wf θ φ - X.cq θ φ * X.Iinv θ φ + X.tailc θ φ

lemma C3_rinv : C3 fun s θ φ => 1 / X.r s θ φ ^ 2 :=
  continuous_const.div (X.C3_r.pow 2) fun _ => pow_ne_zero 2 (X.r_ne _ _ _)

lemma C2_Iinv : C2 X.Iinv := C2_moving X.C3_rinv X.D.hTc

lemma C2_tailc : C2 X.tailc := X.D.C2_tail

lemma C2_XN : C2 X.XN := (X.D.C2_Wf.fun_sub (X.C2_cq.fun_mul X.C2_Iinv)).fun_add X.C2_tailc

lemma RHS_eq (θ φ : ℝ) : X.D.RHS θ φ + X.cq θ φ / X.D.R1 θ φ =
    X.ua (nVec θ φ) + X.r 0 θ φ ^ 2 * X.p 0 θ φ + X.XN θ φ +
      X.cq θ φ * (X.Iinv θ φ + 1 / X.D.R1 θ φ) := by
  have e1 : X.D.r 0 θ φ ^ 2 * X.D.p 0 θ φ = X.r 0 θ φ ^ 2 * X.p 0 θ φ := rfl
  have e2 : X.D.u θ φ = X.ua (nVec θ φ) := rfl
  simp only [BalanceDatum.RHS, XN, tailc, e1, e2]
  ring

lemma tailc_nonneg (θ φ : ℝ) : 0 ≤ X.tailc θ φ := by
  have hR : 0 < X.D.R1 θ φ := X.D.hR1 θ φ
  have := FiniteInequality.terminal_cost_ge (X.D.Z θ φ) (X.D.du θ φ) hR
  have : 0 ≤ X.D.R1 θ φ * ‖X.D.Z θ φ‖ ^ 2 / 12 := by positivity
  unfold tailc; linarith

lemma XN_nonneg (θ φ : ℝ) : 0 ≤ X.XN θ φ := by
  set T := X.T (nVec θ φ) with hTdef
  have hT : 0 ≤ T := (X.hTpos θ φ).le
  have c1 : Continuous fun s => X.r s θ φ ^ 2 * (X.wq2 s θ φ + X.ee s θ φ) :=
    ((C3.slice X.C3_r θ φ).fun_pow 2).fun_mul
      ((C3.slice X.C3_wq2 θ φ).fun_add (C3.slice X.C3_ee θ φ))
  have c2 : Continuous fun s => 1 / X.r s θ φ ^ 2 := C3.slice X.C3_rinv θ φ
  have hW : X.D.Wf θ φ - X.cq θ φ * X.Iinv θ φ = ∫ s in (0:ℝ)..T,
      (X.r s θ φ ^ 2 * (X.wq2 s θ φ + X.ee s θ φ) - X.cq θ φ * (1 / X.r s θ φ ^ 2)) := by
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _)
      ((c2.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul]
    rfl
  have hpos : 0 ≤ ∫ s in (0:ℝ)..T,
      (X.r s θ φ ^ 2 * (X.wq2 s θ φ + X.ee s θ φ) - X.cq θ φ * (1 / X.r s θ φ ^ 2)) := by
    refine intervalIntegral.integral_nonneg hT fun s hs => ?_
    have h1 := X.cq_le θ φ hs
    have hr2 : 0 < X.r s θ φ ^ 2 := pow_pos (X.r_pos s θ φ) 2
    have hdot : 0 ≤ X.W (s, nVec θ φ) ⬝ᵥ X.W (s, nVec θ φ) := by
      rw [dot3]
      exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    have hw : 0 ≤ X.wq2 s θ φ := div_nonneg hdot hr2.le
    have e1 : X.cq θ φ * (1 / X.r s θ φ ^ 2) ≤ X.r s θ φ ^ 2 * X.ee s θ φ := by
      rw [mul_one_div, div_le_iff₀ hr2]
      calc X.cq θ φ ≤ X.r s θ φ ^ 4 * X.e (s, nVec θ φ) := h1
        _ = X.r s θ φ ^ 2 * X.ee s θ φ * X.r s θ φ ^ 2 := by
          simp only [SmoothBalanceSheet.ee]; ring
    nlinarith [mul_nonneg hr2.le hw]
  unfold XN
  linarith [X.tailc_nonneg θ φ]

/-- **The ray-wise Coulomb cost**: `∫_0^∞ r²(P² + B_M²) = (ρ_E² + ρ_B²)(∫_0^T r⁻² + 1/R₁) ≥
(ρ_E² + ρ_B²)/u`, from the cone comparison `r ≤ s + u` on `[0, T]` and the tail `r = s + u`. -/
lemma ray_bound (θ φ : ℝ) :
    X.cq θ φ / X.ua (nVec θ φ) ≤ X.cq θ φ * (X.Iinv θ φ + 1 / X.D.R1 θ φ) := by
  set T := X.T (nVec θ φ) with hTdef
  set u := X.ua (nVec θ φ) with hudef
  have hT : 0 ≤ T := (X.hTpos θ φ).le
  have hu : 0 < u := X.ua_pos θ φ
  have hR : X.D.R1 θ φ = T + u := rfl
  have hderiv : ∀ s ∈ uIcc (0:ℝ) T,
      HasDerivAt (fun y => -(y + u)⁻¹) (-(-1 / (s + u) ^ 2)) s := by
    intro s hs
    rw [uIcc_of_le hT] at hs
    have hne : s + u ≠ 0 := by linarith [hs.1]
    exact (((hasDerivAt_id' s).add_const u).inv hne).neg
  have hci : ContinuousOn (fun s => -(-1 / (s + u) ^ 2)) (uIcc 0 T) := by
    refine (continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      fun s hs => ?_).neg
    rw [uIcc_of_le hT] at hs
    have : 0 < s + u := by linarith [hs.1]
    exact pow_ne_zero 2 this.ne'
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci.intervalIntegrable
  have hcmp : ∫ s in (0:ℝ)..T, -(-1 / (s + u) ^ 2) ≤ X.Iinv θ φ := by
    refine intervalIntegral.integral_mono_on hT hci.intervalIntegrable
      ((C3.slice X.C3_rinv θ φ).intervalIntegrable _ _) fun s hs => ?_
    have hr := X.r_pos s θ φ
    have hle := X.r_le θ φ hs
    rw [neg_div, neg_neg]
    exact one_div_le_one_div_of_le (pow_pos hr 2) (pow_le_pow_left₀ hr.le hle 2)
  have hsum : 1 / u ≤ X.Iinv θ φ + 1 / X.D.R1 θ φ := by
    rw [hI] at hcmp
    rw [hR]
    simp only [zero_add] at hcmp
    have e : 1 / (T + u) = (T + u)⁻¹ := one_div _
    rw [e, one_div]
    linarith
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hsum (X.cq_nonneg θ φ)

/-! ### Charge and the master inequality -/

/-- `⟨u⟩`. -/
def U1 : ℝ := ∫ ω, X.ua (nVec ω.1 ω.2) ∂skyProb

/-- `⟨𝒳_N⟩`, the averaged flux of the remaining fields. -/
def XNbar : ℝ := ∫ ω, X.XN ω.1 ω.2 ∂skyProb

/-- `⟨r_i²p₀⟩`. -/
def ri2p0 : ℝ := ∫ ω, X.r 0 ω.1 ω.2 ^ 2 * X.p 0 ω.1 ω.2 ∂skyProb

/-- `⟨ρ_E⟩`. -/
def Gbar : ℝ := ∫ ω, X.Gc ω.1 ω.2 ∂skyProb

/-- `⟨ρ_B⟩`. -/
def Hbar : ℝ := ∫ ω, X.Hc ω.1 ω.2 ∂skyProb

/-- **The total charge** `Q = |⟨ρ_E + iρ_B⟩|`, invariant under the constant duality rotation. -/
def Qc : ℝ := Real.sqrt (X.Gbar ^ 2 + X.Hbar ^ 2)

lemma Qc_nonneg : 0 ≤ X.Qc := Real.sqrt_nonneg _

/-- The duality direction of `⟨ρ_E + iρ_B⟩`. -/
lemma dir : ∃ c d : ℝ, c ^ 2 + d ^ 2 ≤ 1 ∧ c * X.Gbar + d * X.Hbar = X.Qc := by
  by_cases hQ : X.Qc = 0
  · have h0 : X.Gbar ^ 2 + X.Hbar ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 hQ
    have hG2 : X.Gbar ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg X.Hbar]) (sq_nonneg _)
    have hG : X.Gbar = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hG2
    exact ⟨1, 0, by norm_num, by rw [hG, hQ]; ring⟩
  · have hpos : 0 < X.Qc := lt_of_le_of_ne X.Qc_nonneg (Ne.symm hQ)
    have hsq : X.Qc ^ 2 = X.Gbar ^ 2 + X.Hbar ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨X.Gbar / X.Qc, X.Hbar / X.Qc, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← hsq, div_self (by positivity)]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hpos.ne']
      nlinarith [hsq]

lemma rp0_eq (θ φ : ℝ) : X.r 0 θ φ ^ 2 * X.p 0 θ φ = X.r 0 θ φ ^ 2 * X.p0 (nVec θ φ) := by
  have h := X.r_ne 0 θ φ
  simp only [SmoothBalanceSheet.p, SmoothBalanceSheet.rp2, intervalIntegral.integral_same,
    add_zero]
  field_simp

lemma C2_rp0 : C2 fun θ φ => X.r 0 θ φ ^ 2 * X.p 0 θ φ :=
  (X.C2_r0.fun_pow 2).fun_mul (BalanceDatum.C2_at0 X.C3_p)

lemma XNbar_nonneg : 0 ≤ X.XNbar := integral_nonneg fun ω => X.XN_nonneg ω.1 ω.2

lemma ri2p0_nonneg : 0 ≤ X.ri2p0 := integral_nonneg fun ω => by
  rw [X.rp0_eq]; exact mul_nonneg (sq_nonneg _) (X.hp0nn _ _)

/-- **The master inequality**: for every `k`,
`2𝓔_*^{ch} ≥ ⟨r_i²p₀⟩ + (1 - k²)⟨u⟩ + ⟨𝒳_N⟩ + 2kQ`. -/
theorem master (k : ℝ) : X.ri2p0 + (1 - k ^ 2) * X.U1 + X.XNbar + 2 * k * X.Qc ≤ X.Estar2ch := by
  obtain ⟨c, d, hcd, hQ⟩ := X.dir
  have iA : Integrable (fun ω : ℝ × ℝ => X.r 0 ω.1 ω.2 ^ 2 * X.p 0 ω.1 ω.2) skyProb :=
    int_C2 X.C2_rp0
  have iU : Integrable (fun ω : ℝ × ℝ => X.ua (nVec ω.1 ω.2)) skyProb := int_C2 X.D.huc
  have iN : Integrable (fun ω : ℝ × ℝ => X.XN ω.1 ω.2) skyProb := int_C2 X.C2_XN
  have iG : Integrable (fun ω : ℝ × ℝ => X.Gc ω.1 ω.2) skyProb := int_C2 X.C2_Gc
  have iH : Integrable (fun ω : ℝ × ℝ => X.Hc ω.1 ω.2) skyProb := int_C2 X.C2_Hc
  have iF : Integrable (fun ω : ℝ × ℝ => X.D.RHS ω.1 ω.2 + X.cq ω.1 ω.2 / X.D.R1 ω.1 ω.2)
      skyProb := integrable_skyProb (X.D.C2_RHS.fun_add X.C2_cqR).continuousOn
  have i1 : Integrable (fun ω : ℝ × ℝ => X.r 0 ω.1 ω.2 ^ 2 * X.p 0 ω.1 ω.2 +
      (1 - k ^ 2) * X.ua (nVec ω.1 ω.2)) skyProb := iA.fun_add (iU.const_mul _)
  have i2 : Integrable (fun ω : ℝ × ℝ => X.r 0 ω.1 ω.2 ^ 2 * X.p 0 ω.1 ω.2 +
      (1 - k ^ 2) * X.ua (nVec ω.1 ω.2) + X.XN ω.1 ω.2) skyProb := i1.fun_add iN
  have i3 : Integrable (fun ω : ℝ × ℝ => c * X.Gc ω.1 ω.2 + d * X.Hc ω.1 ω.2) skyProb :=
    (iG.const_mul c).fun_add (iH.const_mul d)
  have i4 : Integrable (fun ω : ℝ × ℝ => 2 * k * (c * X.Gc ω.1 ω.2 + d * X.Hc ω.1 ω.2))
      skyProb := i3.const_mul _
  have iL : Integrable (fun ω : ℝ × ℝ => X.r 0 ω.1 ω.2 ^ 2 * X.p 0 ω.1 ω.2 +
      (1 - k ^ 2) * X.ua (nVec ω.1 ω.2) + X.XN ω.1 ω.2 +
      2 * k * (c * X.Gc ω.1 ω.2 + d * X.Hc ω.1 ω.2)) skyProb := i2.fun_add i4
  have hle : ∀ ω : ℝ × ℝ, X.r 0 ω.1 ω.2 ^ 2 * X.p 0 ω.1 ω.2 +
      (1 - k ^ 2) * X.ua (nVec ω.1 ω.2) + X.XN ω.1 ω.2 +
      2 * k * (c * X.Gc ω.1 ω.2 + d * X.Hc ω.1 ω.2) ≤
      X.D.RHS ω.1 ω.2 + X.cq ω.1 ω.2 / X.D.R1 ω.1 ω.2 := by
    intro ω
    rw [X.RHS_eq]
    set G := X.Gc ω.1 ω.2
    set H := X.Hc ω.1 ω.2
    set u := X.ua (nVec ω.1 ω.2)
    have h1 := X.ray_bound ω.1 ω.2
    have hu : 0 < u := X.ua_pos ω.1 ω.2
    have hGr : (c * G + d * H) ^ 2 ≤ X.cq ω.1 ω.2 := by
      have e : (c * G + d * H) ^ 2 = (c ^ 2 + d ^ 2) * (G ^ 2 + H ^ 2) - (c * H - d * G) ^ 2 := by
        ring
      have h3 := mul_le_mul_of_nonneg_right hcd (add_nonneg (sq_nonneg G) (sq_nonneg H))
      have h4 := sq_nonneg (c * H - d * G)
      rw [e]
      show _ ≤ G ^ 2 + H ^ 2
      linarith
    have h2 : 2 * k * (c * G + d * H) - k ^ 2 * u ≤ X.cq ω.1 ω.2 / u := by
      rw [le_div_iff₀ hu]
      have h5 := sq_nonneg (c * G + d * H - k * u)
      nlinarith
    linarith
  have hmono := integral_mono iL iF hle
  have hint : ∫ ω, (X.r 0 ω.1 ω.2 ^ 2 * X.p 0 ω.1 ω.2 + (1 - k ^ 2) * X.ua (nVec ω.1 ω.2) +
      X.XN ω.1 ω.2 + 2 * k * (c * X.Gc ω.1 ω.2 + d * X.Hc ω.1 ω.2)) ∂skyProb =
      X.ri2p0 + (1 - k ^ 2) * X.U1 + X.XNbar + 2 * k * X.Qc := by
    rw [integral_add i2 i4, integral_add i1 iN, integral_add iA (iU.const_mul _),
      integral_const_mul, integral_const_mul, integral_add (iG.const_mul c) (iH.const_mul d),
      integral_const_mul, integral_const_mul, ← hQ]
    rfl
  have hE : X.Estar2ch = ∫ ω, (X.D.RHS ω.1 ω.2 + X.cq ω.1 ω.2 / X.D.R1 ω.1 ω.2) ∂skyProb := by
    rw [X.Estar2ch_eq, Estar2_int, integral_add (int_C2 X.D.C2_RHS) (int_C2 X.C2_cqR)]
  rw [hE, ← hint]
  exact hmono

/-- **`eq:flatprice`**: given the uncharged comparison `a∘ ≤ ⟨u + 𝒳_N⟩` for the remaining fields
(Theorem 12 / `eq:flat`), `2𝓔_*^{ch} - ⟨r_i²p₀⟩ ≥ (1 - ϑ²)a∘ + 2ϑQ` for `0 ≤ ϑ ≤ 1`. -/
theorem flatprice (hfit : X.aC ≤ X.U1 + X.XNbar) {ϑ : ℝ} (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1) :
    (1 - ϑ ^ 2) * X.aC + 2 * ϑ * X.Qc ≤ X.Estar2ch - X.ri2p0 := by
  have hm := X.master ϑ
  have hN := X.XNbar_nonneg
  have h2 : 0 ≤ 1 - ϑ ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left hfit h2
  have h4 := mul_nonneg (sq_nonneg ϑ) hN
  nlinarith

lemma aC_pos : 0 < X.aC := by
  have hc : Continuous fun ω : ℝ × ℝ => X.r 0 ω.1 ω.2 ^ 2 := X.C2_r0.fun_pow 2
  exact Real.sqrt_pos.2 (integral_pos_sky (fun ω => pow_pos (X.r_pos 0 ω.1 ω.2) 2)
    (integrable_skyProb hc.continuousOn))

lemma iU : Integrable (fun ω : ℝ × ℝ => X.ua (nVec ω.1 ω.2)) skyProb := int_C2 X.D.huc

lemma iU2 : Integrable (fun ω : ℝ × ℝ => X.ua (nVec ω.1 ω.2) ^ 2) skyProb := by
  have hc : Continuous fun ω : ℝ × ℝ => X.ua (nVec ω.1 ω.2) ^ 2 := X.D.huc.fun_pow 2
  exact integrable_skyProb hc.continuousOn

lemma iU3 : Integrable (fun ω : ℝ × ℝ => X.ua (nVec ω.1 ω.2) ^ 3) skyProb := by
  have hc : Continuous fun ω : ℝ × ℝ => X.ua (nVec ω.1 ω.2) ^ 3 := X.D.huc.fun_pow 3
  exact integrable_skyProb hc.continuousOn

lemma U1_pos : 0 < X.U1 := integral_pos_sky (fun ω => X.ua_pos ω.1 ω.2) X.iU

/-- `⟨u⟩² ≤ ⟨u²⟩`. -/
lemma U1_sq_le : X.U1 ^ 2 ≤ ∫ ω, X.ua (nVec ω.1 ω.2) ^ 2 ∂skyProb := by
  have ic : Integrable (fun _ : ℝ × ℝ => -X.U1 ^ 2) skyProb := integrable_const _
  have il : Integrable (fun ω : ℝ × ℝ => 2 * X.U1 * X.ua (nVec ω.1 ω.2) + -X.U1 ^ 2) skyProb :=
    (X.iU.const_mul _).fun_add ic
  have h := integral_mono il X.iU2 fun ω => by
    have := sq_nonneg (X.ua (nVec ω.1 ω.2) - X.U1)
    show 2 * X.U1 * X.ua (nVec ω.1 ω.2) + -X.U1 ^ 2 ≤ X.ua (nVec ω.1 ω.2) ^ 2
    nlinarith
  rw [integral_add (X.iU.const_mul _) ic, integral_const_mul, integral_const_sky] at h
  have e : ∫ ω, X.ua (nVec ω.1 ω.2) ∂skyProb = X.U1 := rfl
  rw [e] at h
  nlinarith

/-- `⟨u⟩³ ≤ ⟨u³⟩`. -/
lemma U1_cube : X.U1 ^ 3 ≤ ∫ ω, X.ua (nVec ω.1 ω.2) ^ 3 ∂skyProb :=
  FiniteInequality.cube_mean_ge (P := skyProb) (u := fun ω : ℝ × ℝ => X.ua (nVec ω.1 ω.2))
    X.U1_pos.le (fun ω => (X.ua_pos ω.1 ω.2).le) X.iU2 X.iU3 X.U1_sq_le

/-- The two-branch energy bound behind `thm:charge`. -/
theorem two_charge_bound (hν : 0 ≤ X.ν) (hfit : X.aC ≤ X.Qc ∨ X.aC ≤ X.U1 + X.XNbar) :
    2 * mCharged X.ν X.Qc X.aC ≤ X.En2ch := by
  have haC := X.aC_pos
  have hU := X.U1_pos
  have hN := X.XNbar_nonneg
  have hri := X.ri2p0_nonneg
  have hbal := X.balance_ch
  have hcos : X.D.cosmo = (∫ ω, X.ua (nVec ω.1 ω.2) ^ 3 ∂skyProb) + X.volDef := X.cosmo_split
  have hvol := X.volDef_nonneg
  have hleast := (mCharged_isLeast (ν := X.ν) (Q := X.Qc) haC hν).1.2
  have hmaster : X.ri2p0 + X.U1 + X.XNbar + X.Qc ^ 2 / X.U1 ≤ X.Estar2ch := by
    have hm := X.master (X.Qc / X.U1)
    have e : X.ri2p0 + (1 - (X.Qc / X.U1) ^ 2) * X.U1 + X.XNbar + 2 * (X.Qc / X.U1) * X.Qc =
        X.ri2p0 + X.U1 + X.XNbar + X.Qc ^ 2 / X.U1 := by
      field_simp; ring
    linarith
  have hνv := mul_nonneg hν hvol
  rcases le_or_gt X.aC X.U1 with h | h
  · have h1 : 2 * mCharged X.ν X.Qc X.aC ≤ phiQ X.ν X.Qc X.U1 := hleast ⟨X.U1, h, rfl⟩
    have h3 := mul_le_mul_of_nonneg_left X.U1_cube hν
    unfold phiQ at h1
    rw [hbal, hcos]
    nlinarith
  · have h1 : 2 * mCharged X.ν X.Qc X.aC ≤ phiQ X.ν X.Qc X.aC := hleast ⟨X.aC, le_rfl, rfl⟩
    have h3 := mul_le_mul_of_nonneg_left X.cube_gap hν
    unfold phiQ at h1
    have h2 : X.Qc ^ 2 / X.aC ≤ X.Qc ^ 2 / X.U1 :=
      div_le_div_of_nonneg_left (sq_nonneg _) hU h.le
    have h4 : X.aC + X.Qc ^ 2 / X.aC ≤ X.U1 + X.XNbar + X.Qc ^ 2 / X.U1 := by
      rcases hfit with hq | hq
      · have hk : X.aC * X.U1 ≤ X.Qc ^ 2 := by nlinarith
        have e : X.U1 + X.Qc ^ 2 / X.U1 - (X.aC + X.Qc ^ 2 / X.aC) =
            (X.aC - X.U1) * (X.Qc ^ 2 - X.aC * X.U1) / (X.aC * X.U1) := by
          field_simp; ring
        have : 0 ≤ (X.aC - X.U1) * (X.Qc ^ 2 - X.aC * X.U1) / (X.aC * X.U1) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
        linarith
      · linarith
    rw [hbal, hcos]
    nlinarith

/-- **`thm:charge` (energy bound) on non-radial Einstein–Maxwell–`Λ` sheets**: given the uncharged
comparison for the remaining fields, `𝓔_ch ≥ m_{ν,Q}(a∘)` with `Q = |⟨ρ_E + iρ_B⟩|`. -/
theorem thm_charge_coordinate (hν : 0 ≤ X.ν) (hfit : X.aC ≤ X.U1 + X.XNbar) :
    mCharged X.ν X.Qc X.aC ≤ X.Ech := by
  have := X.two_charge_bound hν (Or.inr hfit)
  unfold Ech; linarith

/-- **`thm:charge` in the overcharged regime `Q ≥ a∘`, unconditionally.** -/
theorem thm_charge_coordinate_of_overcharged (hν : 0 ≤ X.ν) (hQ : X.aC ≤ X.Qc) :
    mCharged X.ν X.Qc X.aC ≤ X.Ech := by
  have := X.two_charge_bound hν (Or.inl hQ)
  unfold Ech; linarith

/-- **`thm:charge` when `⟨u⟩ ≥ a∘`** (e.g. a round first cut), unconditionally. -/
theorem thm_charge_coordinate_of_mean (hν : 0 ≤ X.ν) (h : X.aC ≤ X.U1) :
    mCharged X.ν X.Qc X.aC ≤ X.Ech :=
  X.thm_charge_coordinate hν (by linarith [X.XNbar_nonneg])

end ChargedSheet

/-! ## Witnesses -/

section Witnesses

lemma exp_sq_mul (a : ℝ) : exp a ^ 2 * exp (-2 * a) = 1 := by
  rw [sq, ← Real.exp_add, ← Real.exp_add, show a + a + -2 * a = 0 by ring, Real.exp_zero]

/-! ### A non-radial charge on a moving break -/

/-- The electric density `ρ_E = 2 + x₃/2`, i.e. `2 + cos θ/2` on the sky. -/
def wG (x : V3) : ℝ := 2 + x 2 / 2

/-- `P = ρ_E/r²` on the moving sheet. -/
def wP (p : ℝ × V3) : ℝ := wG p.2 * exp (-2 * wℓ p)

lemma continuous_wP : Continuous wP := by
  have h2 : Continuous wℓ := contDiff_wℓ.continuous
  unfold wP wG
  fun_prop

lemma wP_flux (p : ℝ × V3) : exp (wℓ p) ^ 2 * wP p = wG p.2 := by
  rw [wP, mul_left_comm, exp_sq_mul, mul_one]

/-- The moving sheet with the Maxwell energy `e = P²`. -/
def chargedMovingSheet : SmoothBalanceSheet :=
  { movingSheet with
    e := fun p => wP p ^ 2
    he := continuous_wP.fun_pow 2 }

/-- **A non-radial charged sheet**: the moving break `T = 1 + x₃/4`, `u = 1 + x₃/8`,
`w = (e₃ - x₃x)/10`, `ν = 1`, electric density `ρ_E = 2 + x₃/2`, `B_M = 0`, `e = P²`. -/
def chargedMoving : ChargedSheet where
  toSmoothBalanceSheet := chargedMovingSheet
  P := wP
  B _ := 0
  hP := continuous_wP
  hB := continuous_const
  gaussE θ φ s _ := by
    show HasDerivAt (fun s => exp (wℓ (s, nVec θ φ)) ^ 2 * wP (s, nVec θ φ)) 0 s
    simp only [wP_flux]
    exact hasDerivAt_const s _
  gaussB θ φ s _ := by simpa using hasDerivAt_const s (0 : ℝ)
  energy s θ φ := by
    show wP (s, nVec θ φ) ^ 2 + (0 : ℝ) ^ 2 ≤ wP (s, nVec θ φ) ^ 2
    simp
  hp0nn _ _ := le_rfl

lemma chargedMoving_Gc (θ φ : ℝ) : chargedMoving.Gc θ φ = wG (nVec θ φ) :=
  wP_flux (0, nVec θ φ)

lemma chargedMoving_Hbar : chargedMoving.Hbar = 0 := by
  simp [ChargedSheet.Hbar, ChargedSheet.Hc, chargedMoving]

lemma chargedMoving_ua (θ φ : ℝ) : chargedMoving.ua (nVec θ φ) = wu (nVec θ φ) :=
  movingSheet_ua θ φ

lemma chargedMoving_Qc : 3 / 2 ≤ chargedMoving.Qc := by
  have hG : 3 / 2 ≤ chargedMoving.Gbar := by
    have hc : Continuous fun ω : ℝ × ℝ => chargedMoving.Gc ω.1 ω.2 := chargedMoving.C2_Gc
    have h := integral_mono (integrable_const (3 / 2 : ℝ)) (integrable_skyProb hc.continuousOn)
      fun ω => by
        show (3 / 2 : ℝ) ≤ chargedMoving.Gc ω.1 ω.2
        rw [chargedMoving_Gc, wG, nVec_two]
        linarith [neg_one_le_cos ω.1]
    rwa [integral_const_sky] at h
  rw [ChargedSheet.Qc, chargedMoving_Hbar, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  exact hG.trans (le_abs_self _)

lemma chargedMoving_aC : chargedMoving.aC ≤ 9 / 8 := by
  have h1 := chargedMoving.aC_sq_le
  have h2 : ∫ ω, chargedMoving.ua (nVec ω.1 ω.2) ^ 2 ∂skyProb ≤ ∫ _ω : ℝ × ℝ, (9 / 8 : ℝ) ^ 2
      ∂skyProb :=
    integral_mono chargedMoving.iU2 (integrable_const _) fun ω => by
      show chargedMoving.ua (nVec ω.1 ω.2) ^ 2 ≤ (9 / 8 : ℝ) ^ 2
      rw [chargedMoving_ua, wu, nVec_two]
      have := cos_le_one ω.1
      have := neg_one_le_cos ω.1
      nlinarith
  rw [integral_const_sky] at h2
  nlinarith [chargedMoving.aC_nonneg]

/-- **Non-vacuity of the coordinate `thm:charge` on a non-radial sheet**: a genuinely moving break
(`T(0, 0) = 5/4`, `T(π, 0) = 3/4`), an angularly varying initial radius `r_i = u = 1 + cos θ/8`,
a nonzero tangent connection one-form, a non-radial electric density `ρ_E = 2 + cos θ/2`, and
`ν = 1`; the charge exceeds the area radius, and `𝓔_ch ≥ m_{ν,Q}(a∘)` holds with every constraint
derived. -/
theorem exists_nonradial_charged : ∃ X : ChargedSheet,
    X.ν = 1 ∧ X.T (nVec 0 0) = 5 / 4 ∧ X.T (nVec π 0) = 3 / 4 ∧
    X.ua (nVec 0 0) = 9 / 8 ∧ X.ua (nVec π 0) = 7 / 8 ∧ X.W (0, nVec (π / 2) 0) ≠ 0 ∧
    (∀ θ φ, X.Gc θ φ = 2 + cos θ / 2) ∧ X.aC < X.Qc ∧
    mCharged X.ν X.Qc X.aC ≤ X.Ech := by
  have hQ : chargedMoving.aC < chargedMoving.Qc := by
    linarith [chargedMoving_aC, chargedMoving_Qc]
  refine ⟨chargedMoving, rfl, ?_, ?_, ?_, ?_, ?_, fun θ φ => ?_, hQ,
    chargedMoving.thm_charge_coordinate_of_overcharged zero_le_one hQ.le⟩
  · show wT (nVec 0 0) = 5 / 4
    simp [wT, nVec_two]; norm_num
  · show wT (nVec π 0) = 3 / 4
    simp [wT, nVec_two]; norm_num
  · rw [chargedMoving_ua]; simp [wu, nVec_two]; norm_num
  · rw [chargedMoving_ua]; simp [wu, nVec_two]; norm_num
  · intro h
    have h2 := congrFun h 2
    simp [chargedMoving, chargedMovingSheet, movingSheet, wW, e3, nVec] at h2
  · rw [chargedMoving_Gc, wG, nVec_two]

/-! ### The Reissner–Nordström–AdS equality case -/

/-- `ℓ = log r` with `r = s + 1` for `s ≥ -1/2`. -/
def rnℓ (p : ℝ × V3) : ℝ := Real.log (Fid (p.1 + 1))

lemma contDiff_rnℓ : ContDiff ℝ 2 rnℓ := by
  have h : ContDiff ℝ 2 fun p : ℝ × V3 => Fid (p.1 + 1) :=
    contDiff_Fid.comp (contDiff_fst.add contDiff_const)
  exact h.log fun p => (Fid_pos _).ne'

lemma rn_r {s : ℝ} (hs : -1 / 2 ≤ s) (x : V3) : exp (rnℓ (s, x)) = s + 1 := by
  rw [rnℓ, Fid_eq (by linarith), exp_log (by linarith)]

lemma rn_rdot {s : ℝ} (hs : -1 / 2 < s) (x : V3) : exp (rnℓ (s, x)) * ds rnℓ (s, x) = 1 := by
  have hpos : 1 / 2 < s + 1 := by linarith
  have hd := hasDerivAt_ds (contDiff_rnℓ.differentiable (by norm_num)) s x
  have hlog : HasDerivAt (fun s => Real.log (s + 1)) (1 / (s + 1)) s := by
    have := ((hasDerivAt_id s).add_const (1 : ℝ)).log (show s + 1 ≠ 0 by linarith)
    simpa using this
  have hev : (fun s => rnℓ (s, x)) =ᶠ[𝓝 s] fun s => Real.log (s + 1) := by
    have hc : Tendsto (fun t : ℝ => t + 1) (𝓝 s) (𝓝 (s + 1)) :=
      (continuous_id.add continuous_const).tendsto s
    filter_upwards [hc.eventually (eventually_gt_nhds hpos)] with t ht
    simp only [rnℓ, Fid_eq ht.le]
  rw [hd.unique (hlog.congr_of_eventuallyEq hev), rn_r hs.le]
  field_simp

/-- `P = Q/r²` with `Q = 1/2`. -/
def rnP (p : ℝ × V3) : ℝ := (1 / 2) * exp (-2 * rnℓ p)

lemma continuous_rnP : Continuous rnP := by
  have h2 : Continuous rnℓ := contDiff_rnℓ.continuous
  unfold rnP
  fun_prop

lemma rnP_flux (p : ℝ × V3) : exp (rnℓ p) ^ 2 * rnP p = 1 / 2 := by
  rw [rnP, mul_left_comm, exp_sq_mul, mul_one]

/-- The Reissner–Nordström–AdS null sheet `r = s + 1`, `T ≡ 1`, `w = 0`, `j = 0`, `p₀ = 0`
(a horizon), `ν = 1`, `e = P²`. -/
def rnSheet : SmoothBalanceSheet where
  ν := 1
  T _ := 1
  hT := contDiff_const
  hTpos _ _ := one_pos
  ℓ := rnℓ
  hℓ := contDiff_rnℓ
  W _ := 0
  hW := contDiff_const
  hWtan _ _ _ := zero_dotProduct _
  e p := rnP p ^ 2
  he := continuous_rnP.fun_pow 2
  j _ := 0
  hj _ _ _ := le_rfl
  p0 _ := 0
  hp0 := continuous_const
  focus θ φ s hs := by
    have hconst : (fun s => exp (rnℓ (s, nVec θ φ)) * ds rnℓ (s, nVec θ φ)) =ᶠ[𝓝 s]
        fun _ => (1 : ℝ) := by
      filter_upwards [eventually_gt_nhds (show (-1 / 2 : ℝ) < s by linarith [hs.1])] with t ht
      exact rn_rdot ht _
    simpa using (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hconst
  slope _ _ := rn_rdot (by norm_num) _

/-- **The Reissner–Nordström–AdS charged sheet** (`Q = 1/2`, `B_M = 0`). -/
def rnCharged : ChargedSheet where
  toSmoothBalanceSheet := rnSheet
  P := rnP
  B _ := 0
  hP := continuous_rnP
  hB := continuous_const
  gaussE θ φ s _ := by
    show HasDerivAt (fun s => exp (rnℓ (s, nVec θ φ)) ^ 2 * rnP (s, nVec θ φ)) 0 s
    simp only [rnP_flux]
    exact hasDerivAt_const s _
  gaussB θ φ s _ := by simpa using hasDerivAt_const s (0 : ℝ)
  energy s θ φ := by
    show rnP (s, nVec θ φ) ^ 2 + (0 : ℝ) ^ 2 ≤ rnP (s, nVec θ φ) ^ 2
    simp
  hp0nn _ _ := le_rfl

lemma rn_ua : rnSheet.ua = fun _ => 1 := by
  funext x
  show exp (rnℓ (1, x)) - 1 = 1
  rw [rn_r (by norm_num)]; norm_num

lemma rn_rs {s : ℝ} (hs : -1 / 2 ≤ s) (θ φ : ℝ) : rnCharged.r s θ φ = s + 1 := rn_r hs _

lemma rn_du (θ φ : ℝ) : rnCharged.D.du θ φ = 0 := by
  show mkE2 (fderiv ℝ rnSheet.ua (nVec θ φ) (eθ θ φ)) (fderiv ℝ rnSheet.ua (nVec θ φ) (eφ θ φ)) = 0
  rw [rn_ua]
  simp [mkE2]

lemma rn_Z (θ φ : ℝ) : rnCharged.D.Z θ φ = 0 := by
  have hg : grad rnSheet.ua = fun _ => 0 := by
    funext x; rw [rn_ua]; funext i; simp [grad]
  have hz : rnSheet.Zamb = fun _ => 0 := by
    funext x
    simp only [SmoothBalanceSheet.Zamb, tgrad, hg, tproj]
    simp [rnSheet]
  show mkE2 (rnSheet.Zamb (nVec θ φ) ⬝ᵥ eθ θ φ) (rnSheet.Zamb (nVec θ φ) ⬝ᵥ eφ θ φ) = 0
  rw [hz]
  simp [mkE2]

lemma rn_R1 (θ φ : ℝ) : rnCharged.D.R1 θ φ = 2 := by
  show (1 : ℝ) + rnSheet.ua (nVec θ φ) = 2
  rw [rn_ua]; norm_num

lemma rn_Gc (θ φ : ℝ) : rnCharged.Gc θ φ = 1 / 2 := rnP_flux (0, nVec θ φ)

lemma rn_Hc (θ φ : ℝ) : rnCharged.Hc θ φ = 0 := by
  simp [ChargedSheet.Hc, rnCharged]

lemma rn_e {s : ℝ} (hs : -1 / 2 ≤ s) (θ φ : ℝ) :
    rnCharged.r s θ φ ^ 2 * (rnCharged.wq2 s θ φ + rnCharged.ee s θ φ) =
      1 / 4 * (-(-1 / (s + 1) ^ 2)) := by
  have hr := rn_rs hs θ φ
  have hpos : 0 < s + 1 := by linarith
  have hx : exp (-2 * rnℓ (s, nVec θ φ)) = 1 / (s + 1) ^ 2 := by
    have h := exp_sq_mul (rnℓ (s, nVec θ φ))
    rw [rn_r hs] at h
    rw [eq_div_iff (pow_pos hpos 2).ne', mul_comm]
    exact h
  show rnCharged.r s θ φ ^ 2 * (((0 : V3) ⬝ᵥ (0 : V3)) / rnCharged.r s θ φ ^ 2 +
    ((1 / 2) * exp (-2 * rnℓ (s, nVec θ φ))) ^ 2) = _
  rw [hr, hx, zero_dotProduct]
  field_simp
  ring

lemma rn_Wf (θ φ : ℝ) : rnCharged.D.Wf θ φ = 1 / 8 := by
  show ∫ s in (0:ℝ)..1, rnCharged.r s θ φ ^ 2 * (rnCharged.wq2 s θ φ + rnCharged.ee s θ φ) = _
  have hcongr : EqOn (fun s => rnCharged.r s θ φ ^ 2 * (rnCharged.wq2 s θ φ + rnCharged.ee s θ φ))
      (fun s => 1 / 4 * (-(-1 / (s + 1) ^ 2))) (uIcc 0 1) := fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    exact rn_e (by linarith [hs.1]) θ φ
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hderiv : ∀ s ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun y => -(y + 1)⁻¹) (-(-1 / (s + 1) ^ 2)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact (((hasDerivAt_id' s).add_const 1).inv (by linarith [hs.1])).neg
  have hci : ContinuousOn (fun s : ℝ => -(-1 / (s + 1) ^ 2)) (uIcc 0 1) := by
    refine (continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      fun s hs => ?_).neg
    rw [uIcc_of_le zero_le_one] at hs
    have : 0 < s + 1 := by linarith [hs.1]
    exact pow_ne_zero 2 this.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci.intervalIntegrable]
  norm_num

lemma rn_RHS (θ φ : ℝ) : rnCharged.D.RHS θ φ = 9 / 8 := by
  have e1 : rnCharged.D.r 0 θ φ ^ 2 * rnCharged.D.p 0 θ φ = 0 := by
    have := rnCharged.rp0_eq θ φ
    simp only [rnCharged, rnSheet, mul_zero] at this
    exact this
  have e2 : rnCharged.D.u θ φ = 1 := by
    show rnSheet.ua (nVec θ φ) = 1
    rw [rn_ua]
  simp only [BalanceDatum.RHS, e1, e2, rn_Wf, rn_du, rn_Z, rn_R1]
  norm_num

lemma rn_cosmo : rnCharged.D.cosmo = 1 := by
  have hC : ∀ θ φ, rnCharged.D.COS θ φ = 1 := by
    intro θ φ
    have e2 : rnCharged.D.u θ φ = 1 := by
      show rnSheet.ua (nVec θ φ) = 1
      rw [rn_ua]
    have hz : rnCharged.D.Cc θ φ = 0 := by
      show ∫ s in (0:ℝ)..1, ((s + rnCharged.D.u θ φ) ^ 2 - rnCharged.r s θ φ ^ 2) = 0
      have hcongr : EqOn (fun s => (s + rnCharged.D.u θ φ) ^ 2 - rnCharged.r s θ φ ^ 2)
          (fun _ => (0 : ℝ)) (uIcc 0 1) := fun s hs => by
        rw [uIcc_of_le zero_le_one] at hs
        simp only [e2, rn_rs (by linarith [hs.1] : (-1 / 2 : ℝ) ≤ s), sub_self]
      rw [intervalIntegral.integral_congr hcongr]
      simp
    simp only [BalanceDatum.COS, e2, hz]
    norm_num
  show ∫ ω, rnCharged.D.COS ω.1 ω.2 ∂skyProb = 1
  simp only [hC]
  exact integral_const_sky _

lemma rn_Qc : rnCharged.Qc = 1 / 2 := by
  have hG : rnCharged.Gbar = 1 / 2 := by
    rw [ChargedSheet.Gbar]
    simp only [rn_Gc]
    exact integral_const_sky _
  have hH : rnCharged.Hbar = 0 := by
    rw [ChargedSheet.Hbar]
    simp only [rn_Hc]
    exact integral_const_sky _
  rw [ChargedSheet.Qc, hG, hH]
  rw [show ((1 : ℝ) / 2) ^ 2 + 0 ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma rn_aC : rnCharged.aC = 1 := by
  have : (fun ω : ℝ × ℝ => rnCharged.r 0 ω.1 ω.2 ^ 2) = fun _ => (1 : ℝ) := by
    funext ω; rw [rn_rs (by norm_num)]; norm_num
  show Real.sqrt (∫ ω, rnCharged.r 0 ω.1 ω.2 ^ 2 ∂skyProb) = 1
  rw [this, integral_const_sky, Real.sqrt_one]

/-- **Sharpness of the coordinate `thm:charge`**: the Reissner–Nordström–AdS sheet (`a∘ = 1`,
`Q = 1/2`, `ν = 1`, from the horizon `p₀ = 0`) satisfies every hypothesis and attains
`𝓔_ch = m_{ν,Q}(a∘) = 9/8`. -/
theorem rn_ads_equality : rnCharged.ν = 1 ∧ rnCharged.aC = 1 ∧ rnCharged.Qc = 1 / 2 ∧
    rnCharged.Ech = 9 / 8 ∧ rnCharged.Ech = mCharged rnCharged.ν rnCharged.Qc rnCharged.aC := by
  have hE : rnCharged.Ech = 9 / 8 := by
    have hbal := rnCharged.balance_ch
    have hs : rnCharged.Estar2ch = 5 / 4 := by
      rw [rnCharged.Estar2ch_eq, Estar2_int]
      have h1 : (fun ω : ℝ × ℝ => rnCharged.D.RHS ω.1 ω.2) = fun _ => (9 / 8 : ℝ) := by
        funext ω; exact rn_RHS ω.1 ω.2
      have h2 : (fun ω : ℝ × ℝ => rnCharged.cq ω.1 ω.2 / rnCharged.D.R1 ω.1 ω.2) =
          fun _ => (1 / 8 : ℝ) := by
        funext ω
        rw [ChargedSheet.cq, rn_Gc, rn_Hc, rn_R1]; norm_num
      rw [h1, h2, integral_const_sky, integral_const_sky]; norm_num
    have hν : rnCharged.ν = 1 := rfl
    rw [hs, rn_cosmo, hν] at hbal
    unfold ChargedSheet.Ech
    rw [hbal]; norm_num
  have hm : mCharged 1 (1 / 2) 1 = 9 / 8 := by
    have := mCharged_subextremal (ν := 1) (Q := 1 / 2) (aC := 1) zero_le_one (by norm_num)
      (by norm_num)
    linarith
  refine ⟨rfl, rn_aC, rn_Qc, hE, ?_⟩
  rw [hE, rn_aC, rn_Qc, show rnCharged.ν = 1 from rfl, hm]

end Witnesses

end

end NullPenrose.Characteristic
