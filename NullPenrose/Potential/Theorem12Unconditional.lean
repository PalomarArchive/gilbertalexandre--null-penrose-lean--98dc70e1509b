module

public import NullPenrose.Potential.SphereSchauderBootstrap
public import NullPenrose.Lemma10Uniformity
public import NullPenrose.NonzeroImpactWitness
public import NullPenrose.Fit.MomentIdentity

/-!
# Theorem 12 (`thm:fit`) with no residual hypothesis, for `C²` round-generator data

`SphereSchauderBootstrap.thm_fit_schauder` proves Theorem 12 for the concrete Green operator
from two hypotheses, `FitApriori` (Lemma 10 and seed uniqueness at every fixed point of every
`𝓕_t`) and `SmoothSources` (the fixed-point source is a `C²` Nemytskii function `Ψ(x, b(x))`).
This module proves both for every round-generator datum whose terminal radius is the trace of a
`C²` function `u > 0`, of arbitrary amplitude.

* **Kernels** (§1). `L = χ_a + yχ_a'` agrees with the delay integral on the whole admissible range
  `y ∈ (-a²/4, d_c(a)²)` (`LK_eq_LY`), so the intercept is `C²` in `y = |b|²` there
  (`contDiffOn_cK_two`). The moment identity gives `𝒯⁺(u, a, d) = 1 + L(u - c)` for `u > 0`
  (`T0plus_eq`), hence `∫(k + K)/(LD) = 2`, `∫(k + K)s/(LD) = 2/L - 2c` (`integral_critDens`) and
  the trace source at a maximum, `2(c - u) = 2/L - (∫Ks/(DL) + m)` with `m ≥ 0` (`trace_round`).
* **The smooth cap** (§2). `capY` is `C^∞`, the identity on `[0, (κa)²]` and valued in
  `[0, Y] ⊂ [0, d_c(a)²)` on `[0, ∞)`; `c(a, cap|v|²)` replaces the nonsmooth clamp
  `min(|v|, κa)` (`contDiff_cCap`). The ambient source `S(x, v) = 2(c(a, cap|v|²) - u_t(x))`
  (`Samb`) is `C²`, and its derivative in impact-orthogonal directions is `-2t Du` (`fderiv_Samb_eq`).
* **Fixed points** (§5). At every fixed point of every `𝓕_t` on `closure 𝒪_*` the moment identity
  and `⟨c⟩ = ū = ⟨u_t⟩` force `ζ = 0` and `𝒮 = c - u_t` (`source_eq`), so `2𝒮 = Ψ(x, b(x))`
  (`two_Sc_eq_PsiE`); `fixedPoint_bootstraps_to_C2` makes the continuous fixed point the trace of
  an ambient `C²` tangent field with `div_S = 2(c - u_t)`, `curl_S = 0` (`fixedPoint_field`). The
  Bochner maximum principle with source-derivative bound `2t sup‖Du‖` and the raw `eq:crit2`
  bound (constants `700`, `6000`, `C_E = sup|u|`) give Lemma 10 uniformly in `t`
  (`fixedPoint_confinement`): `|b| ≤ 6t sup‖Du‖`, `a ≤ A_*(ū, 2M₁)`, `Δ_c(a, |b|) ≥ δ_*`.
* **No residual hypothesis** (§6, §7). `fitApriori_C2` (`FitApriori` for every box containing the
  Lemma 10 box; at `t = 0` the Bochner bound is `|b| ≤ 0`), `smoothSources_C2`,
  `thm_fit_fixedPoint_unconditional`, `thm_fit_unconditional_solved` and `thm_fit_unconditional`
  (`⟨c⟩ = ⟨u⟩`, `L(div_S b/2 + u - c) = ζ` with `ζ = 0`, `curl_S b = 0`, `|b| < d_c(a)`),
  `round_penrose_unconditional` (`2𝓔_* ≥ a∘` for every `RoundDatum` with `C²` radius),
  `round_penrose_unconditional_rigidity` and `round_penrose_unconditional_iff` (equality iff
  `u ≡ a∘`, `p₀ = 0`, `C = 0`, and then `w ≡ 0`; `flatE2_eq_of_schwarzschild`).
* **Witness** (§8). `large_amplitude_unconditional_witness`: for `u = 1 + x₃/2` (amplitude `1/2`)
  the fitted field is not identically zero and `2𝓔_* ≥ a∘` holds.

**Scope.** The data are round generators `E = (s + u) Id` with a `C²` terminal radius (the
`RoundDatum` field `huA` asks only `C¹`; the `C²` hypothesis is explicit here), and `G` is the
concrete Green operator. `fitApriori_C2` needs the box of `𝒪_*` to contain the Lemma 10 box
(`A ≥ A_*`, `κ > κ_*`); the unconditional theorems choose such a box. Rigidity holds on the
coordinate rectangle `skyDomain`, as in `round_penrose_greenOp_rigidity`.
-/

@[expose] public section

namespace NullPenrose.Potential.Unconditional

noncomputable section

open Real MeasureTheory Set Filter Topology Function
open NullPenrose.Schwarzschild NullPenrose.DelayAndDegree NullPenrose.SphereCalculus
open NullPenrose.Fit NullPenrose.SphereGreenOperator NullPenrose.Theorem12Fit
open NullPenrose.Potential.Schauder

/-! ## 1. The kernels in the squared impact -/

section Kernels

open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily NullPenrose.SkyDivergence

/-- **`L = χ_a + y χ_a'` on the whole admissible range** `y ∈ (-a²/4, d_c(a)²)`, including
negative `y`: the two integral representations of the delay agree. -/
theorem LK_eq_LY {a y : ℝ} (ha : 0 < a) (hy : y ∈ YD a) : LK a y = LY a y := by
  have hyd : y < dc a ^ 2 := hy.2
  have hpt : ∀ R ∈ Ioi a, chiF a y R + y * chiF' a y R = lDensY a y R := fun R hR => by
    have hR' : a ≤ R := le_of_lt hR
    have hR0 : 0 < R := lt_trans ha hR
    have hq1 : f a R * y / R ^ 2 < 1 := lt_of_le_of_lt (q_le ha hR' le_rfl) (qmax_lt ha hyd)
    have hadd := hq_add hq1
    have hs := sqrt_one_sub_pos hq1
    unfold chiF chiF' lDensY DY QY
    have e : 2 * f a R / R ^ 2 * hq (f a R * y / R ^ 2) +
        y * (2 * f a R ^ 2 / R ^ 4 * hq' (f a R * y / R ^ 2)) =
        2 * f a R / R ^ 2 * (hq (f a R * y / R ^ 2) +
          f a R * y / R ^ 2 * hq' (f a R * y / R ^ 2)) := by
      field_simp
    rw [e, hadd]
    field_simp
  unfold LK chiK chiK' LY
  rw [← MeasureTheory.integral_const_mul, ← integral_add (integrable_chiF ha hyd)
    ((integrable_chiF' ha hyd).const_mul y)]
  exact setIntegral_congr_fun measurableSet_Ioi hpt

/-- **The intercept is `C²` in the squared impact** on the admissible range: `∂_y c = -L/2` and
`L` is `C¹` there. -/
theorem contDiffOn_cK_two {a : ℝ} (ha : 0 < a) : ContDiffOn ℝ 2 (cK a) (YD a) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen (isOpen_YD a)]
  refine ⟨fun y hy => (hasDerivAt_cK ha hy.2).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  refine (((contDiffOn_LY ha).div_const 2).neg).congr fun y hy => ?_
  rw [(hasDerivAt_cK ha hy.2).deriv, LK_eq_LY ha hy]

/-- **The trace moment of a round generator**: `𝒯⁺(u, a, d) = 1 + L(a, d)(u - c(a, d))` for every
subcritical impact and every terminal radius `u > 0` (the moment identity `eq:moment`). -/
theorem T0plus_eq {a d u : ℝ} (h : Subcrit a d) (hu : 0 < u) :
    T0plus u a d = 1 + Lker a d * (u - intercept a d) := by
  have hy0 : 0 ≤ d ^ 2 := sq_nonneg d
  have hy : d ^ 2 < dc a ^ 2 := pow_lt_pow_left₀ h.hd h.hd0 two_ne_zero
  have hsq : Real.sqrt (d ^ 2) = d := Real.sqrt_sq h.hd0
  have e : ∀ s, kK a (d ^ 2) s * (s + u) = (k a (rayY a (d ^ 2) s) +
      Kker a (Real.sqrt (d ^ 2)) (rayY a (d ^ 2) s)) * (s + u) := fun s => by
    simp only [kK, Fit.Kray_eq_Kker]
  have hg := (integrableOn_kK_σ h.ha hy0 hy u hu).congr_fun (fun s _ => e s) measurableSet_Ioi
  have h1 := Fit.integral_roundMoment h.ha hy0 hy hg
  have h2 := sigma_round h.ha hy0 hy u hu
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => e s), h1, hsq] at h2
  linarith

/-- **The two kernel moments**: `∫_a^∞ (k + K)/(LD) dR = 2` and
`∫_a^∞ (k + K) s/(LD) dR = 2/L - 2c`. -/
theorem integral_critDens {a d : ℝ} (h : Subcrit a d) :
    ∫ R in Ioi a, critDens a d R = 2 ∧
      ∫ R in Ioi a, critDens a d R * travel a d R = 2 / Lker a d - 2 * intercept a d := by
  have hL := h.Lker_pos
  have i1 := integrableOn_critDens_travel h
  have i2 := integrableOn_critDens h
  have key : ∀ u : ℝ, T0plus u a d = Lker a d / 2 * ((∫ R in Ioi a, critDens a d R *
      travel a d R) + u * ∫ R in Ioi a, critDens a d R) := by
    intro u
    unfold T0plus Tcof
    have e : ∀ R ∈ Ioi a, (k a R * (travel a d R + u) + Kker a d R * (travel a d R + u)) /
        D a d R = Lker a d * (critDens a d R * travel a d R + u * critDens a d R) :=
      fun R hR => by
        have hD := h.Dpos (le_of_lt hR)
        unfold critDens; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_add i1 (i2.const_mul u), integral_const_mul]
    ring
  have k1 := key 1
  have k2 := key 2
  rw [T0plus_eq h one_pos] at k1
  rw [T0plus_eq h two_pos] at k2
  set A := ∫ R in Ioi a, critDens a d R * travel a d R
  set B := ∫ R in Ioi a, critDens a d R
  set L := Lker a d
  have hB : B = 2 := by
    have : L * (B - 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hL.ne'
    · linarith
  refine ⟨hB, ?_⟩
  rw [hB] at k1
  field_simp
  linarith

/-- The moment `∫ K s/(DL)` is at most the full moment `∫ (k + K) s/(LD)`. -/
theorem momentK_le {a d : ℝ} (h : Subcrit a d) :
    momentK a d ≤ ∫ R in Ioi a, critDens a d R * travel a d R := by
  have hL := h.Lker_pos
  unfold momentK
  refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun R hR => ?_)
    (integrableOn_critDens_travel h) (ae_restrict_of_forall_mem measurableSet_Ioi fun R hR => ?_)
  · have hRa : a ≤ R := le_of_lt hR
    have := h.Kker_nonneg hRa
    have := h.travel_nonneg hRa
    have := h.Dpos hRa
    positivity
  · have hRa : a ≤ R := le_of_lt hR
    have hK := h.Kker_nonneg hRa
    have hs := h.travel_nonneg hRa
    have hD := h.Dpos hRa
    have hk : 0 ≤ k a R := by unfold k; have := h.ha; have : 0 < R := by linarith
                              positivity
    show Kker a d R * travel a d R / (D a d R * Lker a d) ≤ critDens a d R * travel a d R
    unfold critDens
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : Kker a d R * travel a d R ≤ (k a R + Kker a d R) * travel a d R := by nlinarith
    nlinarith [mul_pos hL hD]

/-- **The trace source of a round generator at a fixed point**:
`2(c - u) = 2/L - (∫ K s/(DL) + m)` with `m = ∫ (k + K)s/(LD) - ∫ K s/(DL) + 2u ≥ 0` for `u > 0`. -/
theorem trace_round {a d u : ℝ} (h : Subcrit a d) (hu : 0 < u) :
    2 * (intercept a d - u) = 2 * (1 + (0 : ℂ).re) / Lker a d -
      (momentK a d + ((∫ R in Ioi a, critDens a d R * travel a d R) - momentK a d + 2 * u)) +
        0 ∧
      0 ≤ (∫ R in Ioi a, critDens a d R * travel a d R) - momentK a d + 2 * u := by
  have hA := (integral_critDens h).2
  have hm := momentK_le h
  refine ⟨?_, by linarith⟩
  rw [hA, Complex.zero_re]
  ring

end Kernels

/-! ## 2. A smooth cap of the squared impact -/

/-- **The smooth cap** `y ↦ y - (y - m) χ((y - m)/(Y - m))`: the identity for `y ≤ m`, the
constant `m` for `y ≥ Y`, with values in `[0, Y]` on `[0, ∞)`. Composed with `|v|²` it replaces
the nonsmooth clamp `min(|v|, κ a)` of the homotopy. -/
def capY (m Y y : ℝ) : ℝ := y - (y - m) * Real.smoothTransition ((y - m) / (Y - m))

lemma contDiff_capY (m Y : ℝ) {k : ℕ∞} : ContDiff ℝ k (capY m Y) := by
  unfold capY
  have hs : ContDiff ℝ k Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_id.sub ((contDiff_id.sub contDiff_const).mul
    (hs.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma capY_of_le {m Y y : ℝ} (hmY : m < Y) (hy : y ≤ m) : capY m Y y = y := by
  unfold capY
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, sub_zero]

lemma capY_mem {m Y y : ℝ} (hm : 0 ≤ m) (hmY : m < Y) (hy : 0 ≤ y) :
    0 ≤ capY m Y y ∧ capY m Y y ≤ Y := by
  rcases le_or_gt y m with h | h
  · rw [capY_of_le hmY h]; exact ⟨hy, by linarith⟩
  · have hs0 := Real.smoothTransition.nonneg ((y - m) / (Y - m))
    have hs1 := Real.smoothTransition.le_one ((y - m) / (Y - m))
    unfold capY
    refine ⟨by nlinarith, ?_⟩
    rcases le_or_gt y Y with h' | h'
    · nlinarith
    · rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
      linarith

/-! ## 3. The uniform constants of Lemma 10 -/

/-- **The uniform subcritical gap** `δ_*(ū, M_u, M₁) = Δ_Z(ū, 2M₁, Z_*)` of Lemma 10 for a terminal
radius with `|u| ≤ M_u` and `‖Du‖ ≤ M₁` on the sky (`Z_* = Z_crit(700, 6000, ū, M_u)`). -/
def gapU (ub Mu M1 : ℝ) : ℝ :=
  Lemma10Uniformity.ΔZ ub (2 * M1) (Lemma10Uniformity.Zcrit 700 6000 ub Mu)

lemma gapU_pos (ub Mu M1 : ℝ) : 0 < gapU ub Mu M1 := Lemma10Uniformity.ΔZ_pos _ _ _

lemma gapU_le (ub Mu M1 : ℝ) : gapU ub Mu M1 ≤ 1 / 1000 := min_le_left _ _

/-- The a priori cone slope `κ_* = √(1 - δ_*) d_c(1)`. -/
def kapS (ub Mu M1 : ℝ) : ℝ := Real.sqrt (1 - gapU ub Mu M1) * dc 1

/-- The cone slope of the domain, `κ = √(1 - δ_*/2) d_c(1)`, strictly between `κ_*` and `d_c(1)`. -/
def kapO (ub Mu M1 : ℝ) : ℝ := Real.sqrt (1 - gapU ub Mu M1 / 2) * dc 1

lemma kapS_pos (ub Mu M1 : ℝ) : 0 < kapS ub Mu M1 := by
  have := gapU_le ub Mu M1
  have := dc_pos one_pos
  unfold kapS
  exact mul_pos (Real.sqrt_pos.2 (by linarith)) this

lemma kapS_lt_kapO (ub Mu M1 : ℝ) : kapS ub Mu M1 < kapO ub Mu M1 := by
  have := gapU_pos ub Mu M1
  have := gapU_le ub Mu M1
  unfold kapS kapO
  exact mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by linarith) (by linarith)) (dc_pos one_pos)

lemma kapO_pos (ub Mu M1 : ℝ) : 0 < kapO ub Mu M1 :=
  lt_trans (kapS_pos ub Mu M1) (kapS_lt_kapO ub Mu M1)

lemma kapO_lt (ub Mu M1 : ℝ) : kapO ub Mu M1 < dc 1 := by
  have := gapU_pos ub Mu M1
  have h1 : Real.sqrt (1 - gapU ub Mu M1 / 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  unfold kapO
  have := dc_pos one_pos
  nlinarith

lemma ub_le_amax {ub : ℝ} (hub : 0 < ub) (ME : ℝ) : ub ≤ BochnerFit.amax ub ME := by
  have : 0 ≤ 18 * ME ^ 2 / ub := by positivity
  unfold BochnerFit.amax
  exact le_max_of_le_right (by linarith)

/-! ## 4. The ambient Nemytskii source -/

/-- The capped intercept `v ↦ c(a, cap(|v|²))`, a `C²` function on all of `ℝ³`. -/
def cCap (a m Y : ℝ) (v : V3) : ℝ := NonzeroImpactWitness.cK a (capY m Y (v ⬝ᵥ v))

/-- **The ambient source** `S(x, v) = 2(c(a, cap(|v|²)) - u_t(x))`, `u_t = ū + t(u - ū)`. -/
def Samb (a m Y ub t : ℝ) (uA : V3 → ℝ) (p : V3 × V3) : ℝ :=
  2 * (cCap a m Y p.2 - (ub + t * (uA p.1 - ub)))

section Source

variable {a m Y : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hmY : m < Y) (hY : Y < dc a ^ 2)
include ha hm hmY hY

lemma capY_mem_YD (v : V3) : capY m Y (v ⬝ᵥ v) ∈ RayFamily.YD a := by
  obtain ⟨h0, h1⟩ := capY_mem hm hmY (dot_self_nonneg' v)
  have : 0 < a ^ 2 / 4 := by positivity
  exact ⟨by linarith, lt_of_le_of_lt h1 hY⟩

theorem contDiff_cCap : ContDiff ℝ 2 (cCap a m Y) :=
  (contDiffOn_cK_two ha).comp_contDiff ((contDiff_capY m Y).comp (contDiff_dot_self (k := 2)))
    (capY_mem_YD ha hm hmY hY)

theorem contDiff_Samb {ub t : ℝ} {uA : V3 → ℝ} (huA : ContDiff ℝ 2 uA) :
    ContDiff ℝ 2 (Samb a m Y ub t uA) := by
  unfold Samb
  exact contDiff_const.mul (((contDiff_cCap ha hm hmY hY).comp contDiff_snd).sub
    (contDiff_const.add (contDiff_const.mul ((huA.comp contDiff_fst).sub contDiff_const))))

/-- **The source along an impact-orthogonal line**: if `⟨p₂, q₂⟩ = 0`, the capped intercept is
stationary along `s ↦ p + s q` and only the terminal radius moves:
`d/ds S(p + s q)|₀ = -2t Du(p₁)q₁`. -/
theorem hasDerivAt_Samb_line {ub t : ℝ} {uA : V3 → ℝ} (huA : ContDiff ℝ 2 uA) (p q : V3 × V3)
    (horth : p.2 ⬝ᵥ q.2 = 0) :
    HasDerivAt (fun s : ℝ => Samb a m Y ub t uA (p + s • q))
      (-(2 * t * fderiv ℝ uA p.1 q.1)) 0 := by
  set K : ℝ → ℝ := fun y => NonzeroImpactWitness.cK a (capY m Y y)
  set g : ℝ → ℝ := fun s => (p.2 + s • q.2) ⬝ᵥ (p.2 + s • q.2)
  have hgf : g = fun s => p.2 ⬝ᵥ p.2 + s ^ 2 * (q.2 ⬝ᵥ q.2) := by
    funext s
    simp only [g, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm q.2 p.2, horth]
    ring
  have hg : HasDerivAt g 0 0 := by
    rw [hgf]
    exact (((hasDerivAt_pow 2 (0:ℝ)).mul_const (q.2 ⬝ᵥ q.2)).const_add (p.2 ⬝ᵥ p.2)).congr_deriv
      (by simp)
  have hKd : DifferentiableAt ℝ K (p.2 ⬝ᵥ p.2) := by
    have hc : DifferentiableAt ℝ (NonzeroImpactWitness.cK a) (capY m Y (p.2 ⬝ᵥ p.2)) :=
      ((contDiffOn_cK_two ha).differentiableOn (by norm_num) _
        (capY_mem_YD ha hm hmY hY p.2)).differentiableAt
        ((RayFamily.isOpen_YD a).mem_nhds (capY_mem_YD ha hm hmY hY p.2))
    exact hc.comp _ ((contDiff_capY m Y (k := 1)).differentiable one_ne_zero _)
  have hKg : HasDerivAt (K ∘ g) (deriv K (p.2 ⬝ᵥ p.2) * 0) 0 :=
    hKd.hasDerivAt.comp_of_eq 0 hg (by simp [g])
  have hl : HasDerivAt (fun s : ℝ => p.1 + s • q.1) q.1 0 :=
    ((hasDerivAt_id (0:ℝ)).smul_const q.1).const_add p.1 |>.congr_deriv (by simp)
  have hU : HasDerivAt (uA ∘ fun s : ℝ => p.1 + s • q.1) (fderiv ℝ uA p.1 q.1) 0 :=
    ((huA.differentiable (by norm_num)) p.1).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h := (((hKg.sub ((hU.sub_const ub).const_mul t |>.const_add ub)).const_mul 2))
  refine h.congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  rfl

/-- The derivative of the source in impact-orthogonal directions. -/
theorem fderiv_Samb_eq {ub t : ℝ} {uA : V3 → ℝ} (huA : ContDiff ℝ 2 uA) (p q : V3 × V3)
    (horth : p.2 ⬝ᵥ q.2 = 0) :
    fderiv ℝ (Samb a m Y ub t uA) p q = -(2 * t * fderiv ℝ uA p.1 q.1) := by
  have hd : DifferentiableAt ℝ (Samb a m Y ub t uA) p :=
    (contDiff_Samb ha hm hmY hY huA).differentiable (by norm_num) p
  have hl : HasDerivAt (fun s : ℝ => p + s • q) q 0 :=
    ((hasDerivAt_id (0:ℝ)).smul_const q).const_add p |>.congr_deriv (by simp)
  have h1 : HasDerivAt (Samb a m Y ub t uA ∘ fun s : ℝ => p + s • q)
      (fderiv ℝ (Samb a m Y ub t uA) p q) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h1.unique (hasDerivAt_Samb_line ha hm hmY hY huA p q horth)

end Source

/-! ## 5. Fixed points of the fitting homotopy for `C²` terminal radii -/

/-- A unit vector has sup norm at most `1`. -/
lemma norm_le_one_of_dot {e : V3} (he : e ⬝ᵥ e = 1) : ‖e‖ ≤ 1 := by
  have h : e 0 * e 0 + e 1 * e 1 + e 2 * e 2 = 1 := by rwa [dot3] at he
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
  fin_cases i <;> simp <;>
    nlinarith [mul_self_nonneg (e 0), mul_self_nonneg (e 1), mul_self_nonneg (e 2)]

/-- Every sky point is a coordinate point `n(θ, φ)`. -/
lemma exists_skyPt_eq (x : Sph) : ∃ ω : ℝ × ℝ, skyPt ω = x := by
  obtain ⟨θ, φ, h⟩ := exists_nVec_eq (ofLp_dot_self x)
  exact ⟨(θ, φ), sph_ext h⟩

lemma pt_skyPt (ω : ℝ × ℝ) : pt (skyPt ω) = nVec ω.1 ω.2 := rfl

/-- The `C²` ambient trace of `u` as a continuous function on the sky. -/
def uSky {uA : V3 → ℝ} (huA : ContDiff ℝ 2 uA) : SF := ⟨fun x => uA (pt x),
  huA.continuous.comp continuous_pt⟩

section FixedPoint

variable (X : FitData) {uA : V3 → ℝ} (huA : ContDiff ℝ 2 uA)
  (hpos : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < uA x) (hu : ∀ x : Sph, X.u x = uA (pt x))

/-- `u_t` as a continuous function on the sky. -/
def utS (t : ℝ) : SF :=
  ⟨fun x => X.ut t x, X.continuous_ut.comp (continuous_const.prodMk continuous_id)⟩

lemma utS_apply (t : ℝ) (x : Sph) : utS X t x = X.ut t x := rfl

lemma avg_utS (t : ℝ) : avg (utS X t) = X.ub := by
  have e : utS X t = ContinuousMap.const Sph X.ub + t • (X.u - ContinuousMap.const Sph X.ub) := by
    ext x; simp [utS, FitData.ut]
  rw [e, avg_add, avg_smul, avg_sub, avg_const, X.havg]; ring

include hpos hu in
lemma ut_pos {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : Sph) : 0 < X.ut t x := by
  have h1 : 0 < X.u x := by rw [hu]; exact hpos _ (ofLp_dot_self x)
  have hut : X.ut t x = X.ub * (1 - t) + t * X.u x := by unfold FitData.ut; ring
  rw [hut]
  rcases ht.2.lt_or_eq with h | h
  · have := mul_pos X.hub (by linarith : 0 < 1 - t)
    nlinarith [mul_nonneg ht.1 h1.le]
  · rw [h]; simpa using h1

include hpos hu in
lemma abs_ut_le_of {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {Mu : ℝ} (hMu : ∀ x ∈ S2, |uA x| ≤ Mu)
    (x : Sph) : |X.ut t x| ≤ Mu := by
  have hux : ∀ y : Sph, X.u y ≤ Mu := fun y => by
    rw [hu]; exact (le_abs_self _).trans (hMu _ (ofLp_dot_self y))
  have hub : X.ub ≤ Mu := by rw [← X.havg]; exact avg_le_of_le hux
  rw [abs_of_pos (ut_pos X hpos hu ht x)]
  unfold FitData.ut
  nlinarith [hux x, mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hub),
    mul_nonneg ht.1 (sub_nonneg.2 (hux x))]

/-- The lower cap level `m = (κa)²`. -/
def capLo (a : ℝ) : ℝ := (X.κ * a) ^ 2

/-- The upper cap level `Y = ((κ + d_c(1))a/2)²`. -/
def capHi (a : ℝ) : ℝ := ((X.κ + dc 1) / 2 * a) ^ 2

lemma cap_params {a : ℝ} (ha : 0 < a) :
    0 ≤ capLo X a ∧ capLo X a < capHi X a ∧ capHi X a < dc a ^ 2 := by
  have hk := X.hκ0
  have hk1 := X.hκ
  refine ⟨sq_nonneg _, ?_, ?_⟩
  · unfold capLo capHi
    exact pow_lt_pow_left₀ (by nlinarith) (mul_pos hk ha).le two_ne_zero
  · unfold capHi
    rw [dc_eq_mul a]
    exact pow_lt_pow_left₀ (by nlinarith) (mul_pos (by linarith) ha).le two_ne_zero

/-- The ambient source of the fixed point at scale `a` and time `t`. -/
abbrev SA (uA : V3 → ℝ) (t a : ℝ) : V3 × V3 → ℝ :=
  Samb a (capLo X a) (capHi X a) X.ub t uA

/-- The ambient source in `E3` coordinates. -/
def PsiE (uA : V3 → ℝ) (t a : ℝ) (q : Fit.E3 × Fit.E3) : ℝ :=
  SA X uA t a (WithLp.ofLp q.1, WithLp.ofLp q.2)

include huA in
theorem contDiff_PsiE {t a : ℝ} (ha : 0 < a) : ContDiff ℝ 2 (PsiE X uA t a) := by
  obtain ⟨hm, hmY, hY⟩ := cap_params X ha
  exact (contDiff_Samb ha hm hmY hY huA).comp ((PiLp.contDiff_ofLp.comp contDiff_fst).prodMk
    (PiLp.contDiff_ofLp.comp contDiff_snd))

include hpos hu in
/-- **At every fixed point the fitting constant vanishes and the source is `c - u_t`.** By the
moment identity `𝒯⁺ = 1 + L(u_t - c)` the source is `𝒮 = ζ/L + c - u_t`; since `⟨c⟩ = ū = ⟨u_t⟩`,
`⟨𝒮⟩ = 0` forces `ζ⟨1/L⟩ = 0`. -/
theorem source_eq {t a : ℝ} {b : Fld} (ht : t ∈ Icc (0:ℝ) 1) (hp : (a, b) ∈ closure X.O)
    (hfix : X.Hom greenOp t (a, b) = (a, b)) :
    X.zeta (t, a, b) = 0 ∧ ∀ x, X.Sc (t, a, b) x = intercept a ‖b x‖ - X.ut t x := by
  obtain ⟨hc, -, hzeta, -, ec, -, eQT, eS⟩ := X.fixed_point_eqs hp hfix
  have hT : ∀ x, T0plus (X.ut t x) a ‖b x‖ =
      1 + Lker a ‖b x‖ * (X.ut t x - intercept a ‖b x‖) := fun x =>
    T0plus_eq (X.subcrit_of_closure hp x) (ut_pos X hpos hu ht x)
  have hQT : X.QTc (t, a, b) = utS X t - X.Cc (t, a, b) := by
    ext x
    have hL := (X.subcrit_of_closure hp x).Lker_pos
    rw [eQT, hT, ContinuousMap.sub_apply, ec, utS_apply]
    field_simp
    ring
  have hz : X.zeta (t, a, b) = 0 := by
    have h0 : avg (X.QTc (t, a, b)) = 0 := by rw [hQT, avg_sub, avg_utS, hc, sub_self]
    have hp0 := X.avg_ILc_pos (t, a, b)
    rw [h0] at hzeta
    rcases mul_eq_zero.1 hzeta with h | h
    · exact h
    · linarith
  refine ⟨hz, fun x => ?_⟩
  have hL := (X.subcrit_of_closure hp x).Lker_pos
  rw [eS, hz, hT]
  field_simp
  ring

include hpos hu in
/-- **The source of a fixed point is a `C²` Nemytskii source** `2𝒮(x) = Ψ(x, b(x))`. -/
theorem two_Sc_eq_PsiE {t a : ℝ} {b : Fld} (ht : t ∈ Icc (0:ℝ) 1) (hp : (a, b) ∈ closure X.O)
    (hfix : X.Hom greenOp t (a, b) = (a, b)) (y : Sph) :
    2 * X.Sc (t, a, b) y = PsiE X uA t a ((y : Fit.E3), b y) := by
  obtain ⟨h1, -, h3⟩ := closure_Ostar_subset hp
  have ha : 0 < a := by linarith [X.hub]
  obtain ⟨hm, hmY, hY⟩ := cap_params X ha
  have hby : ‖b y‖ ^ 2 ≤ capLo X a := by
    unfold capLo
    exact pow_le_pow_left₀ (norm_nonneg _) ((b.norm_coe_le_norm y).trans h3) 2
  have hsub := X.subcrit_of_closure hp y
  have hlt : ‖b y‖ ^ 2 < dc a ^ 2 := pow_lt_pow_left₀ hsub.hd (norm_nonneg _) two_ne_zero
  rw [(source_eq X hpos hu ht hp hfix).2 y]
  simp only [PsiE, SA, Samb, cCap, dot_ofLp, capY_of_le hmY hby]
  rw [NonzeroImpactWitness.cK_eq ha (sq_nonneg _) hlt, Real.sqrt_sq (norm_nonneg _),
    show uA (WithLp.ofLp (y : Fit.E3)) = X.u y from (hu y).symm]
  unfold FitData.ut
  ring

include huA hpos hu in
/-- **Every continuous fixed point of every `𝓕_t` on `closure 𝒪_*` is the trace of an ambient `C²`
tangent field** `B` with `|B|² ≤ (κa)²` on the sky, `div_S B(x) = S(x, B(x))` for the `C²` source
`S` of `Samb`, i.e. `div_S B = 2(c(a, |B|) - u_t)`, and `curl_S B = 0`. -/
theorem fixedPoint_field {t a : ℝ} {b : Fld} (ht : t ∈ Icc (0:ℝ) 1) (hp : (a, b) ∈ closure X.O)
    (hfix : X.Hom greenOp t (a, b) = (a, b)) :
    ∃ B : V3 → V3, ContDiff ℝ 2 B ∧ (∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0) ∧
      (∀ x : Sph, B (pt x) = WithLp.ofLp (b x)) ∧
      (∀ x ∈ S2, B x ⬝ᵥ B x ≤ capLo X a) ∧
      (∀ x ∈ S2, divA B x = SA X uA t a (x, B x)) ∧
      (∀ x ∈ S2, divA B x =
        2 * (intercept a (Real.sqrt (B x ⬝ᵥ B x)) - (X.ub + t * (uA x - X.ub)))) ∧
      ∀ x ∈ S2, curlA B x = 0 := by
  obtain ⟨h1, -, h3⟩ := closure_Ostar_subset hp
  have ha : 0 < a := by linarith [X.hub]
  obtain ⟨hm, hmY, hY⟩ := cap_params X ha
  set s : SF := (2 : ℝ) • X.Sc (t, a, b)
  have hs : ∀ y : Sph, s y = PsiE X uA t a ((y : Fit.E3), b y) := fun y => by
    rw [ContinuousMap.smul_apply, smul_eq_mul]
    exact two_Sc_eq_PsiE X hpos hu ht hp hfix y
  have hb := NullPenrose.Potential.fixedPoint_eq_greenOp X hfix
  obtain ⟨-, hB, htan, htr, hdiv, hcurl⟩ := fixedPoint_bootstraps_to_C2 (contDiff_PsiE X huA ha) hs hb
  have havg : avg s = 0 := NullPenrose.Potential.avg_two_Sc X
  have hBpt : ∀ x : Sph, greenV s (pt x) = WithLp.ofLp (b x) := fun x => by rw [← htr x]
  have hcap : ∀ x ∈ S2, greenV s x ⬝ᵥ greenV s x ≤ capLo X a := fun x hx => by
    obtain ⟨θ, φ, rfl⟩ := exists_nVec_eq hx
    rw [← pt_skyPt (θ, φ), hBpt, dot_ofLp]
    unfold capLo
    exact pow_le_pow_left₀ (norm_nonneg _) ((b.norm_coe_le_norm _).trans h3) 2
  have hdivA : ∀ x ∈ S2, divA (greenV s) x = SA X uA t a (x, greenV s x) := fun x hx => by
    obtain ⟨θ, φ, rfl⟩ := exists_nVec_eq hx
    rw [← divS_eq_divA, hdiv, havg, sub_zero, hs, ← pt_skyPt (θ, φ), hBpt]
    rfl
  refine ⟨greenV s, hB, htan, hBpt, hcap, hdivA, fun x hx => ?_, fun x hx => ?_⟩
  · have hc := hcap x hx
    have h0 := dot_self_nonneg' (greenV s x)
    rw [hdivA x hx]
    simp only [SA, Samb, cCap, capY_of_le hmY hc]
    rw [NonzeroImpactWitness.cK_eq ha h0 (by linarith)]
  · obtain ⟨θ, φ, rfl⟩ := exists_nVec_eq hx
    rw [← curlS_eq_curlA, hcurl]

/-- The squared Lemma-10 gap bound `Δ_c(a, d) ≥ δ_*` is the cone bound `d ≤ κ_* a`. -/
lemma le_kapS_of_gap {ub Mu M1 a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d)
    (h : gapU ub Mu M1 ≤ Δc a d) : d ≤ kapS ub Mu M1 * a := by
  have hdc := dc_pos ha
  have hg := gapU_le ub Mu M1
  have h2 : d ^ 2 ≤ (1 - gapU ub Mu M1) * dc a ^ 2 := by
    unfold Δc at h
    have : d ^ 2 / dc a ^ 2 ≤ 1 - gapU ub Mu M1 := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd0).symm
    _ ≤ Real.sqrt ((1 - gapU ub Mu M1) * dc a ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt (1 - gapU ub Mu M1) * dc a := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hdc.le]
    _ = kapS ub Mu M1 * a := by unfold kapS; rw [dc_eq_mul a]; ring

include huA hpos hu in
/-- **Lemma 10 at every fixed point of every `𝓕_t`, unconditionally.** For a `C²` terminal radius
with `|u| ≤ M_u` and `‖Du‖ ≤ M₁` on the sky, every fixed point `(a, b)` of `𝓕_t` (`t ∈ [0, 1]`) in
`closure 𝒪_*` obeys the Bochner bound `|b| ≤ 6tM₁`, the scale bound `a ≤ A_*(ū, 2M₁)` and the
uniform gap `Δ_c(a, |b|) ≥ δ_*(ū, M_u, M₁)` on the whole sky. -/
theorem fixedPoint_confinement {t a : ℝ} {b : Fld} (ht : t ∈ Icc (0:ℝ) 1)
    (hp : (a, b) ∈ closure X.O) (hfix : X.Hom greenOp t (a, b) = (a, b)) {Mu M1 : ℝ}
    (hMu : ∀ x ∈ S2, |uA x| ≤ Mu) (hM1 : ∀ x ∈ S2, ‖fderiv ℝ uA x‖ ≤ M1) :
    (∀ x : Sph, ‖b x‖ ≤ 3 * (2 * t * M1)) ∧ a ≤ BochnerFit.amax X.ub (2 * M1) ∧
      ∀ x : Sph, gapU X.ub Mu M1 ≤ Δc a ‖b x‖ := by
  obtain ⟨h1, -, -⟩ := closure_Ostar_subset hp
  have ha : 0 < a := by linarith [X.hub]
  obtain ⟨hm, hmY, hY⟩ := cap_params X ha
  obtain ⟨B, hB, htan, hBpt, -, hdivA, hdivA', hcurlA⟩ := fixedPoint_field X huA hpos hu ht hp hfix
  obtain ⟨hc, -, hzeta, -, ec, eIL, eQT, -⟩ := X.fixed_point_eqs hp hfix
  have hz := (source_eq X hpos hu ht hp hfix).1
  have hM10 : 0 ≤ M1 := le_trans (norm_nonneg _) (hM1 _ north_mem_S2)
  have hMu0 : 0 ≤ Mu := le_trans (abs_nonneg _) (hMu _ north_mem_S2)
  have hutle := abs_ut_le_of X hpos hu ht hMu
  -- the source-derivative bound of the Bochner identity
  have hSd : ∀ q, DifferentiableAt ℝ (SA X uA t a) q := fun q =>
    (contDiff_Samb ha hm hmY hY huA).differentiable (by norm_num) q
  have hCE : ∀ x ∈ S2, ∀ e₁ e₂ : V3, Frame e₁ e₂ x → ∀ d : ℝ, 0 ≤ d →
      |fderiv ℝ (SA X uA t a) (x, d • e₁) (e₁, -d • x)| +
        |fderiv ℝ (fun _ : V3 × V3 => (0:ℝ)) (x, d • e₁) (e₂, 0)| +
        |fderiv ℝ (SA X uA t a) (x, d • e₁) (0, d • e₂)| +
        |fderiv ℝ (fun _ : V3 × V3 => (0:ℝ)) (x, d • e₁) (0, d • e₂)| ≤ 2 * t * M1 := by
    intro x hx e₁ e₂ F d hd
    have o1 : (d • e₁) ⬝ᵥ (-d • x) = 0 := by
      rw [smul_dotProduct, dotProduct_smul, F.hux]; simp
    have o2 : (d • e₁) ⬝ᵥ (d • e₂) = 0 := by
      rw [smul_dotProduct, dotProduct_smul, F.huv]; simp
    have e1 : fderiv ℝ (SA X uA t a) (x, d • e₁) (e₁, -d • x) = -(2 * t * fderiv ℝ uA x e₁) :=
      fderiv_Samb_eq ha hm hmY hY huA (x, d • e₁) (e₁, -d • x) o1
    have e2 : fderiv ℝ (SA X uA t a) (x, d • e₁) (0, d • e₂) = 0 := by
      have := fderiv_Samb_eq ha hm hmY hY huA (ub := X.ub) (t := t) (x, d • e₁) (0, d • e₂) o2
      rw [this]; simp
    have e3 : ∀ p q : V3 × V3, fderiv ℝ (fun _ : V3 × V3 => (0:ℝ)) p q = 0 := fun p q => by simp
    have hle : |fderiv ℝ uA x e₁| ≤ M1 := by
      have h := (fderiv ℝ uA x).le_opNorm e₁
      rw [Real.norm_eq_abs] at h
      have h1 := hM1 x hx
      have h2 := norm_le_one_of_dot F.hu
      have h3 := norm_nonneg (fderiv ℝ uA x)
      have h4 := norm_nonneg e₁
      exact h.trans (by nlinarith)
    rw [e1, e2, e3, e3, abs_zero, add_zero, add_zero, add_zero, abs_neg, abs_mul,
      abs_of_nonneg (by linarith [ht.1] : (0:ℝ) ≤ 2 * t)]
    exact mul_le_mul_of_nonneg_left hle (by linarith [ht.1])
  obtain ⟨n₀, hn₀, hmax, e₁, e₂, -, -, hBM⟩ :=
    SharpnessAndBochner.exists_bochnerMax_of_fixed_point hB htan hSd
      (fun _ => differentiableAt_const _) hdivA (fun x hx => hcurlA x hx) hCE
  set dmax := Real.sqrt (B n₀ ⬝ᵥ B n₀)
  have hdmax : dmax ≤ 3 * (2 * t * M1) := BochnerFit.bochner_d_le hBM
  have hbx : ∀ x : Sph, ‖b x‖ = Real.sqrt (B (pt x) ⬝ᵥ B (pt x)) := fun x => by
    rw [hBpt, dot_ofLp, Real.sqrt_sq (norm_nonneg _)]
  have hbmax : ∀ x : Sph, ‖b x‖ ≤ dmax := fun x => by
    rw [hbx]; exact Real.sqrt_le_sqrt (hmax _ (ofLp_dot_self x))
  set x₀ : Sph := ⟨WithLp.toLp 2 n₀, mem_sphere_zero_iff_norm.2 (norm_toLp_eq_one hn₀)⟩
  have hx₀ : pt x₀ = n₀ := rfl
  have hsubmax : Subcrit a dmax := by
    have h := X.subcrit_of_closure hp x₀
    rwa [hbx, hx₀] at h
  have hUn₀ : 0 < X.ub + t * (uA n₀ - X.ub) := by
    have := ut_pos X hpos hu ht x₀
    unfold FitData.ut at this
    rwa [hu, hx₀] at this
  obtain ⟨htrace, hmk⟩ := trace_round hsubmax hUn₀
  have hF := hdivA' n₀ hn₀
  rw [htrace] at hF
  have hBM' : BochnerFit.BochnerMax dmax (divA B n₀) (curlA B n₀) _ _ _ _ (2 * M1) :=
    ⟨hBM.hd, hBM.boch, hBM.hM.trans (by nlinarith [ht.2])⟩
  -- the sky integrals as sky means of the fixed-point kernels
  have ec' : (fun ω : ℝ × ℝ => intercept a ‖b (skyPt ω)‖) =
      fun ω => X.Cc (t, a, b) (skyPt ω) := funext fun ω => (ec _).symm
  have eIL' : (fun ω : ℝ × ℝ => 1 / Lker a ‖b (skyPt ω)‖) =
      fun ω => X.ILc (t, a, b) (skyPt ω) := funext fun ω => (eIL _).symm
  have eT : (fun ω : ℝ × ℝ => (((T0plus (X.ut t (skyPt ω)) a ‖b (skyPt ω)‖ : ℝ) : ℂ) - 1) /
      (Lker a ‖b (skyPt ω)‖ : ℂ)) = fun ω => ((X.QTc (t, a, b) (skyPt ω) : ℝ) : ℂ) :=
    funext fun ω => by rw [eQT]; push_cast; rfl
  have hmeas : Measurable fun ω : ℝ × ℝ => intercept a ‖b (skyPt ω)‖ := by
    rw [ec']; exact ((X.Cc (t, a, b)).continuous.comp continuous_skyPt).measurable
  have hintc : Integrable (fun ω : ℝ × ℝ => intercept a ‖b (skyPt ω)‖) skyProb := by
    rw [ec']; exact integrable_comp_skyPt _
  have hintL : Integrable (fun ω : ℝ × ℝ => 1 / Lker a ‖b (skyPt ω)‖) skyProb := by
    rw [eIL']; exact integrable_comp_skyPt _
  have hintT : Integrable (fun ω : ℝ × ℝ =>
      (((T0plus (X.ut t (skyPt ω)) a ‖b (skyPt ω)‖ : ℝ) : ℂ) - 1) /
        (Lker a ‖b (skyPt ω)‖ : ℂ)) skyProb := by
    rw [eT]; exact (integrable_comp_skyPt (X.QTc (t, a, b))).ofReal (𝕜 := ℂ)
  have hfit : ∫ ω : ℝ × ℝ, intercept a ‖b (skyPt ω)‖ ∂skyProb = X.ub := by
    rw [ec']; exact hc
  have hhom : ((∫ ω : ℝ × ℝ, 1 / Lker a ‖b (skyPt ω)‖ ∂skyProb : ℝ) : ℂ) * 0 =
      ∫ ω : ℝ × ℝ, (((T0plus (X.ut t (skyPt ω)) a ‖b (skyPt ω)‖ : ℝ) : ℂ) - 1) /
        (Lker a ‖b (skyPt ω)‖ : ℂ) ∂skyProb := by
    rw [mul_zero, eT, integral_complex_ofReal]
    have h0 : avg (X.QTc (t, a, b)) = 0 := by rw [← hzeta, hz, zero_mul]
    have h0' : ∫ ω : ℝ × ℝ, X.QTc (t, a, b) (skyPt ω) ∂skyProb = 0 := h0
    rw [h0', Complex.ofReal_zero]
  let R : Lemma10Uniformity.RawFitData (ℝ × ℝ) skyProb := {
      a := a, ubar := X.ub, ME := 2 * M1, C₁ := 700, C₂ := 6000, CE := Mu,
      d := fun ω => ‖b (skyPt ω)‖, ζ := 0,
      Tplus := fun ω => ((T0plus (X.ut t (skyPt ω)) a ‖b (skyPt ω)‖ : ℝ) : ℂ),
      dmax := dmax, F := divA B n₀, C := curlA B n₀, nF := _, mC := _, Fθ := _, Cθ := _,
      mkm := _, err := 0,
      sub := fun ω => X.subcrit_of_closure hp (skyPt ω),
      hu := X.hub, hC₁ := by norm_num, hC₂ := by norm_num, hCE := hMu0, meas_c := hmeas,
      int_c := hintc, int_invL := hintL, int_T := hintT, fit := hfit, homotopy := hhom,
      crit2 := fun ω => (kernel_moment_of_crit2 (X.subcrit_of_closure hp (skyPt ω))
        (e₁ := fun _ => X.ut t (skyPt ω)) (e₂ := fun _ => X.ut t (skyPt ω))
        aestronglyMeasurable_const aestronglyMeasurable_const
        (fun _ _ => hutle (skyPt ω)) (fun _ _ => hutle (skyPt ω))).2,
      hmax := fun ω => hbmax (skyPt ω), sub_max := hsubmax, bochner := hBM',
      trace := hF, hmk := hmk, herr := by rw [abs_zero]; linarith }
  have hconf : X.ub ≤ a ∧ a ≤ BochnerFit.amax X.ub (2 * M1) ∧
      ‖(0 : ℂ)‖ ≤ Lemma10Uniformity.Zcrit 700 6000 X.ub Mu ∧
      (∀ ω : ℝ × ℝ, ‖b (skyPt ω)‖ ≤ 3 * (2 * M1)) ∧
      ∀ ω : ℝ × ℝ, Lemma10Uniformity.ΔZ X.ub (2 * M1) (Lemma10Uniformity.Zcrit 700 6000 X.ub Mu) ≤
        Δc a ‖b (skyPt ω)‖ := R.confinement
  refine ⟨fun x => (hbmax x).trans hdmax, hconf.2.1, fun x => ?_⟩
  obtain ⟨ω, rfl⟩ := exists_skyPt_eq x
  exact hconf.2.2.2.2 ω

end FixedPoint

/-! ## 6. `FitApriori` with no hypothesis, and Theorem 12 -/

section Apriori

variable (X : FitData) {uA : V3 → ℝ} (huA : ContDiff ℝ 2 uA)
  (hpos : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < uA x) (hu : ∀ x : Sph, X.u x = uA (pt x))

include huA hpos hu in
/-- **`FitApriori` is a theorem for `C²` data.** If the terminal radius of the data is the trace
of a `C²` ambient function `u > 0` with `|u| ≤ M_u`, `‖Du‖ ≤ M₁` on the sky, and the box of `𝒪_*`
contains the Lemma 10 box (`A ≥ A_*(ū, 2M₁)`, `κ > κ_* = √(1 - δ_*) d_c(1)`), then every fixed
point of every `𝓕_t` in `closure 𝒪_*` has `a ≤ A` and `max |b| ≤ κ_* a`, and `(ū, 0)` is the only
fixed point of `𝓕_0` in `𝒪_*`. -/
def fitApriori_C2 {Mu M1 : ℝ} (hMu : ∀ x ∈ S2, |uA x| ≤ Mu)
    (hM1 : ∀ x ∈ S2, ‖fderiv ℝ uA x‖ ≤ M1) (hA : BochnerFit.amax X.ub (2 * M1) ≤ X.A)
    (hκ : kapS X.ub Mu M1 < X.κ) : FitApriori X greenOp where
  κs := kapS X.ub Mu M1
  hκs0 := (kapS_pos _ _ _).le
  hκs := hκ
  upper := fun t ht p hp hfix => by
    obtain ⟨a, b⟩ := p
    obtain ⟨-, haA, hgap⟩ := fixedPoint_confinement X huA hpos hu ht hp hfix hMu hM1
    have ha : 0 < a := by have := (closure_Ostar_subset hp).1; linarith [X.hub]
    refine ⟨haA.trans hA, (ContinuousMap.norm_le _ (mul_pos (kapS_pos _ _ _) ha).le).2
      fun x => ?_⟩
    exact le_kapS_of_gap ha (norm_nonneg _) (hgap x)
  uniq := fun p hp hfix => by
    obtain ⟨a, b⟩ := p
    have hcl : (a, b) ∈ closure X.O := subset_closure hp
    obtain ⟨hb0, -, -⟩ := fixedPoint_confinement X huA hpos hu (t := 0) ⟨le_rfl, zero_le_one⟩
      hcl hfix hMu hM1
    have hb : b = 0 := ContinuousMap.ext fun x => by
      have := hb0 x
      simp only [mul_zero, zero_mul] at this
      simpa using norm_le_zero_iff.1 this
    subst hb
    obtain ⟨hc, -, -, -, ec, -⟩ := X.fixed_point_eqs hcl hfix
    have hC : X.Cc (0, a, 0) = ContinuousMap.const Sph a := by
      ext x; rw [ec]; simp [intercept_zero]
    rw [hC, avg_const] at hc
    rw [hc]

include huA hpos hu in
/-- **`SmoothSources` is a theorem for `C²` data**: the source of every fixed point of `𝓕_1` in
`𝒪_*` is `2𝒮 = Ψ(x, b(x))` for the `C²` function `Ψ = PsiE` (the clamp replaced by the smooth cap,
`ζ = 0`). -/
theorem smoothSources_C2 : SmoothSources X := fun a b hp hfix =>
  ⟨PsiE X uA 1 a, contDiff_PsiE X huA (by linarith [hp.1, X.hub]),
    fun x => two_Sc_eq_PsiE X hpos hu ⟨zero_le_one, le_rfl⟩ (subset_closure hp) hfix x⟩

end Apriori

/-- A `C²` function has bounds `|u| ≤ M_u` and `‖Du‖ ≤ M₁` on the compact sky. -/
lemma exists_C2_bounds {uA : V3 → ℝ} (huA : ContDiff ℝ 2 uA) :
    ∃ Mu M1 : ℝ, (∀ x ∈ S2, |uA x| ≤ Mu) ∧ ∀ x ∈ S2, ‖fderiv ℝ uA x‖ ≤ M1 := by
  obtain ⟨Mu, hMu⟩ := isCompact_S2.exists_bound_of_continuousOn huA.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := isCompact_S2.exists_bound_of_continuousOn
    (huA.continuous_fderiv (by norm_num)).continuousOn
  exact ⟨Mu, M1, fun x hx => by simpa [Real.norm_eq_abs] using hMu x hx, fun x hx => hM1 x hx⟩

/-- **The fit data of a `C²` terminal radius** with the box of Lemma 10:
`A = A_*(ū, 2M₁)` and `κ = √(1 - δ_*/2) d_c(1)`. -/
def fitDataC2 {uA : V3 → ℝ} (huA : ContDiff ℝ 2 uA) (hpos : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < uA x)
    (Mu M1 : ℝ) : FitData where
  ub := avg (uSky huA)
  A := BochnerFit.amax (avg (uSky huA)) (2 * M1)
  κ := kapO (avg (uSky huA)) Mu M1
  u := uSky huA
  hub := avg_pos fun x => hpos _ (ofLp_dot_self x)
  hA := ub_le_amax (avg_pos fun x => hpos _ (ofLp_dot_self x)) _
  hκ0 := kapO_pos _ _ _
  hκ := kapO_lt _ _ _
  havg := rfl

/-- **Theorem 12 (`thm:fit`), fixed-point form, with no residual hypothesis.** For every `C²`
terminal radius `u > 0` the fitting homotopy `𝓕_1` of the concrete Green operator has a fixed
point in `𝒪_*`. -/
theorem thm_fit_fixedPoint_unconditional {uA : V3 → ℝ} (huA : ContDiff ℝ 2 uA)
    (hpos : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < uA x) :
    ∃ Mu M1 : ℝ, ∃ a : ℝ, ∃ b : Fld, (a, b) ∈ (fitDataC2 huA hpos Mu M1).O ∧
      (fitDataC2 huA hpos Mu M1).Hom greenOp 1 (a, b) = (a, b) := by
  obtain ⟨Mu, M1, hMu, hM1⟩ := exists_C2_bounds huA
  exact ⟨Mu, M1, thm_fit_greenOp _ (fitApriori_C2 _ huA hpos (fun _ => rfl) hMu hM1 le_rfl
    (kapS_lt_kapO _ _ _))⟩

/-- **Theorem 12 (`thm:fit`), solved form, with no residual hypothesis.** For every `C²` function
`u` positive on the sky there are `a > 0` and an ambient `C²` tangent field `b` with
`|b| < d_c(a)` on the sky, `⟨c(a, |b|)⟩ = ⟨u⟩`, and `div_S b = 2(c(a, |b|) - u)`, `curl_S b = 0`
at every point of the sky: the fitting equations `eq:fit` with `ζ = 0`. No `G`, `FitApriori`,
`SmoothSources`, `RegularFixedPoints`, `EllipticRegularity` or smallness is assumed. -/
theorem thm_fit_unconditional_solved {uA : V3 → ℝ} (huA : ContDiff ℝ 2 uA)
    (hpos : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < uA x) :
    ∃ a : ℝ, ∃ bA : V3 → V3, 0 < a ∧ ContDiff ℝ 2 bA ∧
      (∀ x : V3, x ⬝ᵥ x = 1 → bA x ⬝ᵥ x = 0) ∧
      (∀ x ∈ S2, Real.sqrt (bA x ⬝ᵥ bA x) < dc a) ∧
      ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS bA ω.1 ω.2)) ∂skyProb =
        ∫ ω : ℝ × ℝ, uA (nVec ω.1 ω.2) ∂skyProb ∧
      (∀ x ∈ S2, divA bA x = 2 * (intercept a (Real.sqrt (bA x ⬝ᵥ bA x)) - uA x)) ∧
      ∀ x ∈ S2, curlA bA x = 0 := by
  obtain ⟨Mu, M1, hMu, hM1⟩ := exists_C2_bounds huA
  set X := fitDataC2 huA hpos Mu M1
  have hu : ∀ x : Sph, X.u x = uA (pt x) := fun _ => rfl
  obtain ⟨a, b, hp, hfix⟩ := thm_fit_greenOp X
    (fitApriori_C2 X huA hpos hu hMu hM1 le_rfl (kapS_lt_kapO _ _ _))
  have hcl := subset_closure hp
  have ha : 0 < a := by linarith [hp.1, X.hub]
  obtain ⟨B, hB, htan, hBpt, hcap, -, hdivA', hcurlA⟩ :=
    fixedPoint_field X huA hpos hu ⟨zero_le_one, le_rfl⟩ hcl hfix
  obtain ⟨hc, -, -, -, ec, -⟩ := X.fixed_point_eqs hcl hfix
  obtain ⟨-, hmY, hY⟩ := cap_params X ha
  refine ⟨a, B, ha, hB, htan, fun x hx => ?_, ?_, fun x hx => ?_, hcurlA⟩
  · exact (Real.sqrt_lt' (dc_pos ha)).2 (lt_of_le_of_lt (hcap x hx) (hmY.trans hY))
  · have e : (fun ω : ℝ × ℝ => intercept a (Real.sqrt (sqS B ω.1 ω.2))) =
        fun ω => X.Cc (1, a, b) (skyPt ω) := funext fun ω => by
      rw [ec]
      unfold sqS
      rw [← pt_skyPt ω, hBpt, dot_ofLp, Real.sqrt_sq (norm_nonneg _)]
    rw [e]
    exact hc
  · rw [hdivA' x hx]; ring

/-- **Theorem 12 (`thm:fit`), `eq:fit` form, with no residual hypothesis.** There are `a > 0`, an
ambient `C²` tangent field `b` with `|b| < d_c(a)` and `ζ ∈ ℝ` with `⟨c(a, |b|)⟩ = ⟨u⟩`,
`L(a, |b|)(div_S b/2 + u - c(a, |b|)) = ζ` and `curl_S b = 0` on the whole sky (and `ζ = 0`). -/
theorem thm_fit_unconditional {uA : V3 → ℝ} (huA : ContDiff ℝ 2 uA)
    (hpos : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < uA x) :
    ∃ a : ℝ, ∃ bA : V3 → V3, ∃ ζ : ℝ, 0 < a ∧ ContDiff ℝ 2 bA ∧
      (∀ x : V3, x ⬝ᵥ x = 1 → bA x ⬝ᵥ x = 0) ∧
      (∀ θ φ : ℝ, Real.sqrt (sqS bA θ φ) < dc a) ∧
      ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS bA ω.1 ω.2)) ∂skyProb =
        ∫ ω : ℝ × ℝ, uA (nVec ω.1 ω.2) ∂skyProb ∧
      (∀ θ φ : ℝ, Lker a (Real.sqrt (sqS bA θ φ)) *
        (divS bA θ φ / 2 + uA (nVec θ φ) - intercept a (Real.sqrt (sqS bA θ φ))) = ζ) ∧
      ∀ θ φ : ℝ, curlS bA θ φ = 0 := by
  obtain ⟨a, B, ha, hB, htan, hsub, hfit, hdiv, hcurl⟩ := thm_fit_unconditional_solved huA hpos
  refine ⟨a, B, 0, ha, hB, htan, fun θ φ => hsub _ (nVec_dot_self θ φ), hfit,
    fun θ φ => ?_, fun θ φ => ?_⟩
  · rw [divS_eq_divA, hdiv _ (nVec_dot_self θ φ)]
    unfold sqS
    ring
  · rw [curlS_eq_curlA, hcurl _ (nVec_dot_self θ φ)]

/-! ## 7. Round-generator Penrose inequality and rigidity with no residual hypothesis -/

/-- The round datum with the same generators and the box of Lemma 10. -/
def boxDatum (Dt : RoundDatum) (Mu M1 : ℝ) : RoundDatum :=
  { Dt with
    A := BochnerFit.amax (∫ ω, Dt.uA (nVec ω.1 ω.2) ∂skyProb) (2 * M1)
    κ := kapO (∫ ω, Dt.uA (nVec ω.1 ω.2) ∂skyProb) Mu M1
    hκ0 := kapO_pos _ _ _
    hκ := kapO_lt _ _ _
    hA := ub_le_amax (avg_pos Dt.uS_pos) _ }

/-- **`2𝓔_* ≥ a∘` for every round-generator cone with `C²` terminal radius**, with no `RoundFit`,
no a priori bound, no regularity hypothesis and no smallness. -/
theorem round_penrose_unconditional (Dt : RoundDatum) (h2 : ContDiff ℝ 2 Dt.uA) :
    Dt.aCirc ≤ Dt.flatE2 := by
  obtain ⟨Mu, M1, hMu, hM1⟩ := exists_C2_bounds h2
  have hu : ∀ x : Sph, (boxDatum Dt Mu M1).toFitData.u x = Dt.uA (pt x) := fun _ => rfl
  exact round_penrose_schauder (boxDatum Dt Mu M1)
    (fitApriori_C2 _ h2 Dt.huApos hu hMu hM1 le_rfl (kapS_lt_kapO _ _ _))
    (smoothSources_C2 _ h2 Dt.huApos hu)

/-- **Schwarzschild rigidity of the equality case, unconditionally**: `2𝓔_* = a∘` forces
`u ≡ a∘`, `p₀ = 0` and `C = 0` on the sky. -/
theorem round_penrose_unconditional_rigidity (Dt : RoundDatum) (h2 : ContDiff ℝ 2 Dt.uA)
    (heq : Dt.flatE2 = Dt.aCirc) :
    (∀ ω : ℝ × ℝ, Dt.uA (nVec ω.1 ω.2) = Dt.aCirc) ∧ (∀ ω ∈ skyDomain, Dt.p0 ω = 0) ∧
      ∀ ω ∈ skyDomain, Dt.Cv ω = 0 := by
  obtain ⟨Mu, M1, hMu, hM1⟩ := exists_C2_bounds h2
  have hu : ∀ x : Sph, (boxDatum Dt Mu M1).toFitData.u x = Dt.uA (pt x) := fun _ => rfl
  exact round_penrose_schauder_rigidity (boxDatum Dt Mu M1)
    (fitApriori_C2 _ h2 Dt.huApos hu hMu hM1 le_rfl (kapS_lt_kapO _ _ _))
    (smoothSources_C2 _ h2 Dt.huApos hu) heq

/-- A differentiable function constant on the sphere has vanishing tangential derivatives: along
the great circle `gc x e` it is constant. -/
lemma fderiv_eq_zero_of_const_on_S2 {u : V3 → ℝ} (hu : ContDiff ℝ 1 u) {c : ℝ}
    (hc : ∀ x ∈ S2, u x = c) {x e : V3} (hx : x ∈ S2) (he : e ⬝ᵥ e = 1) (hxe : x ⬝ᵥ e = 0) :
    fderiv ℝ u x e = 0 := by
  have h1 : HasDerivAt (u ∘ gc x e) (fderiv ℝ u x e) 0 :=
    ((hu.differentiable one_ne_zero) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_gc_zero x e) (gc_zero x e).symm
  have h2 : HasDerivAt (u ∘ gc x e) 0 0 :=
    (hasDerivAt_const (0:ℝ) c).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hc _ (gc_unit hx he hxe t))
  exact h1.unique h2

/-- For Schwarzschild data (`u ≡ a∘`, `C = 0` on the sky) the flat current density vanishes. -/
theorem flatW_eq_zero_of_schwarzschild (Dt : RoundDatum)
    (hu : ∀ ω : ℝ × ℝ, Dt.uA (nVec ω.1 ω.2) = Dt.aCirc) {ω : ℝ × ℝ} (hC : Dt.Cv ω = 0)
    (s : ℝ) : Dt.flatW ω s = 0 := by
  have hconst : ∀ x ∈ S2, Dt.uA x = Dt.aCirc := fun x hx => by
    obtain ⟨θ, φ, rfl⟩ := exists_nVec_eq hx
    exact hu (θ, φ)
  have F := frameS (θ := ω.1) (φ := ω.2)
  have hn : nVec ω.1 ω.2 ∈ S2 := nVec_dot_self ω.1 ω.2
  have hθ := fderiv_eq_zero_of_const_on_S2 Dt.huA hconst hn F.hu
    (by rw [dotProduct_comm]; exact F.hux)
  have hφ := fderiv_eq_zero_of_const_on_S2 Dt.huA hconst hn F.hv
    (by rw [dotProduct_comm]; exact F.hvx)
  have hg : SkyTransport.gradS Dt.uA ω.1 ω.2 = 0 := by
    unfold SkyTransport.gradS; rw [hθ, hφ, zero_smul, zero_smul, add_zero]
  unfold RoundDatum.flatW
  rw [hC, hg, smul_zero, zero_add, smul_zero]

/-- **The equality case is attained by Schwarzschild data**: if `u ≡ a∘`, `p₀ = 0` and `C = 0` on
the sky, then `2𝓔_* = a∘`. -/
theorem flatE2_eq_of_schwarzschild (Dt : RoundDatum)
    (hu : ∀ ω : ℝ × ℝ, Dt.uA (nVec ω.1 ω.2) = Dt.aCirc) (hp : ∀ ω ∈ skyDomain, Dt.p0 ω = 0)
    (hC : ∀ ω ∈ skyDomain, Dt.Cv ω = 0) : Dt.flatE2 = Dt.aCirc := by
  have hae : ∀ᵐ ω ∂skyProb, ω ∈ skyDomain := by
    unfold skyProb
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc))
  have hpt : ∀ ω ∈ skyDomain, Dt.uA (nVec ω.1 ω.2) + Dt.uA (nVec ω.1 ω.2) ^ 2 * Dt.p0 ω +
      ∫ s in Ioi (0:ℝ), Dt.flatW ω s ⬝ᵥ Dt.flatW ω s = Dt.aCirc := fun ω hω => by
    simp only [hu ω, hp ω hω, flatW_eq_zero_of_schwarzschild Dt hu (hC ω hω), dotProduct_zero,
      integral_zero, mul_zero, add_zero]
  unfold RoundDatum.flatE2
  rw [integral_congr_ae (hae.mono hpt), integral_const, probReal_univ, one_smul]

/-- **Round-generator Penrose with complete rigidity, unconditionally**: for every round-generator
cone with `C²` terminal radius, `2𝓔_* = a∘` holds **if and only if** the data are Schwarzschild:
`u ≡ a∘`, `p₀ = 0`, `C = 0` on the sky; the flat current then vanishes, `w ≡ 0`. -/
theorem round_penrose_unconditional_iff (Dt : RoundDatum) (h2 : ContDiff ℝ 2 Dt.uA) :
    Dt.flatE2 = Dt.aCirc ↔ (∀ ω : ℝ × ℝ, Dt.uA (nVec ω.1 ω.2) = Dt.aCirc) ∧
      (∀ ω ∈ skyDomain, Dt.p0 ω = 0) ∧ (∀ ω ∈ skyDomain, Dt.Cv ω = 0) ∧
      ∀ ω ∈ skyDomain, ∀ s, Dt.flatW ω s = 0 := by
  constructor
  · intro heq
    obtain ⟨hu, hp, hC⟩ := round_penrose_unconditional_rigidity Dt h2 heq
    exact ⟨hu, hp, hC, fun ω hω s => flatW_eq_zero_of_schwarzschild Dt hu (hC ω hω) s⟩
  · rintro ⟨hu, hp, hC, -⟩
    exact flatE2_eq_of_schwarzschild Dt hu hp hC

/-! ## 8. A large-amplitude witness -/

/-- The terminal radius `u(x) = 1 + x₃/2`: amplitude `1/2`, far from any perturbative regime. -/
def uBig (x : V3) : ℝ := 1 + x 2 / 2

lemma contDiff_uBig : ContDiff ℝ 2 uBig := by unfold uBig; fun_prop

lemma uBig_pos (x : V3) (hx : x ⬝ᵥ x = 1) : 0 < uBig x := by
  have h : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by rwa [dot3] at hx
  have h2 : x 2 * x 2 ≤ 1 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
  have h3 := (abs_le.1 ((abs_le_one_iff_mul_self_le_one).2 h2)).1
  unfold uBig
  linarith

/-- The large-amplitude round datum: `u = 1 + x₃/2`, no currents, no transverse expansion. -/
def bigDatum : RoundDatum where
  uA := uBig
  huA := contDiff_uBig.of_le (by norm_num)
  huApos := uBig_pos
  Cv := fun _ => 0
  hCv := continuous_const
  p0 := fun _ => 0
  hp0 := fun _ => le_rfl
  hp0c := continuousOn_const
  A := ∫ ω, uBig (nVec ω.1 ω.2) ∂skyProb
  κ := dc 1 / 2
  hκ0 := by have := dc_pos one_pos; positivity
  hκ := by have := dc_pos one_pos; linarith
  hA := le_rfl

/-- **The large-amplitude witness.** For `u = 1 + x₃/2` Theorem 12 produces a fitted triple whose
field is not identically zero (a zero field would force `u ≡ a` on the sky), and the round-
generator Penrose inequality `2𝓔_* ≥ a∘` holds, both with no hypothesis. -/
theorem large_amplitude_unconditional_witness :
    (∃ a : ℝ, ∃ bA : V3 → V3, 0 < a ∧ ContDiff ℝ 2 bA ∧
      (∀ x : V3, x ⬝ᵥ x = 1 → bA x ⬝ᵥ x = 0) ∧
      (∀ x ∈ S2, Real.sqrt (bA x ⬝ᵥ bA x) < dc a) ∧
      ∫ ω : ℝ × ℝ, intercept a (Real.sqrt (sqS bA ω.1 ω.2)) ∂skyProb =
        ∫ ω : ℝ × ℝ, uBig (nVec ω.1 ω.2) ∂skyProb ∧
      (∀ x ∈ S2, divA bA x = 2 * (intercept a (Real.sqrt (bA x ⬝ᵥ bA x)) - uBig x)) ∧
      (∀ x ∈ S2, curlA bA x = 0) ∧ ∃ x ∈ S2, bA x ≠ 0) ∧
      bigDatum.aCirc ≤ bigDatum.flatE2 := by
  refine ⟨?_, round_penrose_unconditional bigDatum contDiff_uBig⟩
  obtain ⟨a, B, ha, hB, htan, hsub, hfit, hdiv, hcurl⟩ :=
    thm_fit_unconditional_solved contDiff_uBig uBig_pos
  refine ⟨a, B, ha, hB, htan, hsub, hfit, hdiv, hcurl, ?_⟩
  by_contra hz
  push Not at hz
  have htr : ∀ x : Sph, WithLp.toLp 2 (B (pt x)) = greenOp 0 x := fun x => by
    rw [hz _ (ofLp_dot_self x), map_zero]; rfl
  have hdiv0 : ∀ θ φ : ℝ, divA B (nVec θ φ) = 0 := fun θ φ => by
    rw [← divS_eq_divA, divS_eq_of_trace_greenOp (hB.of_le (by norm_num)) htan htr]
    simp [avg]
  have hval : ∀ θ φ : ℝ, uBig (nVec θ φ) = a := fun θ φ => by
    have h := hdiv _ (nVec_dot_self θ φ)
    rw [hdiv0, hz _ (nVec_dot_self θ φ)] at h
    simp only [dotProduct_zero, Real.sqrt_zero, intercept_zero] at h
    linarith
  have hN := hval 0 0
  have hS := hval π 0
  simp only [uBig, nVec, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.cos_zero, Real.cos_pi] at hN hS
  linarith

end

end NullPenrose.Potential.Unconditional
