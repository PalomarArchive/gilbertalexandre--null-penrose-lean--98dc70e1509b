module

public import NullPenrose.ShearedComplete.ExplicitSheared
public import NullPenrose.ShearedComplete.Rigidity

/-!
# A simultaneous witness: shear, nonzero impact and a tangent current

`ShearedSkyTransport.exists_sheared_cones` has one cone with shear at `b = 0` and another at
`b ≠ 0` without shear. Here a single `ExplicitShearedSkyCone` has all of:

* the curl-free impact field `b(x) = (e₃ - x₃x)/4` (`b ≠ 0`, `div b = -cos θ/2`, `|b|² ≤ 1/16`);
* in every direction off the poles the genuinely sheared generator `E = diag(φ, s + u)`,
  `φ = s + u - μ m²`, with amplitude `μ = κ|b|²`, `κ = κ₀/A_p(|b|²)`, `κ₀ = 1/10`, where
  `A_p(y) = ∫ k m² ≥ 1/24` (`Ap_ge`);
* the global tangent initial datum `C = b`, with a nonzero meridional current on the equator;
* both fitting equations: `M⁺ = L(H⁺ + u - c) - κ₀|b|²/2 = ζ` is solved by
  `u = c(|b|²) - div b/2 + (ζ + κ₀|b|²/2)/L(|b|²)`, and `⟨c⟩ = ⟨u⟩` forces
  `ζ = -(κ₀/2)⟨|b|²/L⟩/⟨1/L⟩ < 0`;
* hence `a∘ < 2𝓔_*` strictly, since equality forces `ζ = 0` (`aC_lt_Estar2`).

Every field of `SolvedNonzeroImpactCone` and every per-ray identity is derived
(`ExplicitShearedSkyCone.toSheared`). We also record a round witness whose current is tangent.
-/

@[expose] public section

namespace NullPenrose.ShearedComplete.ShearedWitness

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.RayFamily NullPenrose.SkyTransport
open NullPenrose.ShearedComplete.Diag
open NullPenrose.NonzeroImpactWitness (bε e3 hx Yb cK LY LY_eq cK_eq contDiffOn_cK contDiffOn_LY
  contDiff_hx hx_nVec Yb_nVec Yb_nonneg Yb_le Yb_lt sqS_bε sqS_bε_lt divS_bε curlS_bε htan_bε
  contDiff_bε fderiv_bε nVec_two dc_one_sq)

/-- The impact field `b = (e₃ - x₃x)/4`. -/
abbrev bW : V3 → V3 := bε (1 / 4)

/-- The shear coefficient scale `κ₀ = 1/10`. -/
def κ0 : ℝ := 1 / 10

lemma hε : (1 / 4 : ℝ) ^ 2 < 27 / 4 := by norm_num

lemma y_nonneg (ω : ℝ × ℝ) : 0 ≤ sqS bW ω.1 ω.2 := dot_self_nonneg' _

lemma y_le (ω : ℝ × ℝ) : sqS bW ω.1 ω.2 ≤ 1 / 16 := by
  rw [bW, ← Yb_nVec]; exact le_trans (Yb_le _ _) (by norm_num)

lemma y_lt (ω : ℝ × ℝ) : sqS bW ω.1 ω.2 < dc 1 ^ 2 := sqS_bε_lt hε ω.1 ω.2

lemma isRay (ω : ℝ × ℝ) : IsRay 1 (Real.sqrt (sqS bW ω.1 ω.2)) (rayY 1 (sqS bW ω.1 ω.2)) :=
  RoundRay.isRay_round one_pos (y_nonneg ω) (y_lt ω)

/-! ## 1. The profile moment `A_p` -/

lemma integrableOn_compact {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h0 : ∀ s, 1 < s → f s = 0) : IntegrableOn f (Ioi 0) := by
  have h1 : IntegrableOn f (Ioc 0 1) := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn f (Ioi 1) :=
    integrableOn_zero.congr_fun (fun s hs => (h0 s hs).symm) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

lemma integral_compact {f : ℝ → ℝ} (h0 : ∀ s, 1 < s → f s = 0) :
    ∫ s in Ioi (0:ℝ), f s = ∫ s in (0:ℝ)..1, f s := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun s hs => h0 s (lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩)

lemma pp_eq {s : ℝ} (hs : s ≤ 1) : pp s = (1 - s) ^ 2 := by
  rw [pp, ZeroImpact.hm_of_le hs]

lemma integral_pp : ∫ s in Ioi (0:ℝ), pp s = 1 / 3 := by
  rw [integral_compact fun s hs => pp_tail hs.le]
  rw [intervalIntegral.integral_congr (g := fun s => (1 - s) ^ 2) fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs; exact pp_eq hs.2]
  have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ 2) (1 : ℝ) (a := 0) (b := 1)
  rw [h]; norm_num

/-- **`A_p ≥ 1/24`**: `k_1 ≥ 1/8` on `[0, 1]` (`R ≤ s + 1`). -/
lemma Ap_ge {y : ℝ} (hy0 : 0 ≤ y) (hy : y < dc 1 ^ 2) : 1 / 24 ≤ Ap 1 y := by
  have hr := RoundRay.isRay_round one_pos hy0 hy
  have hR0 := RoundRay.rayY_zero_round one_pos hy0 hy
  have hk := continuousOn_k hr
  have i1 : IntegrableOn (fun s => pp s / 8) (Ioi 0) :=
    integrableOn_compact (continuous_pp.div_const 8).continuousOn fun s hs => by
      rw [pp_tail hs.le, zero_div]
  have i2 : IntegrableOn (fun s => k 1 (rayY 1 y s) * pp s) (Ioi 0) :=
    integrableOn_compact ((hk.mono Icc_subset_Ici_self).mul continuous_pp.continuousOn)
      fun s hs => by rw [pp_tail hs.le, mul_zero]
  have hle := setIntegral_mono_on i1 i2 measurableSet_Ioi fun s (hs : 0 < s) => by
    rcases le_or_gt s 1 with h1 | h1
    · have hR := NonzeroImpactRay.R_le hr hR0 hs.le
      have hRp := hr.R_pos hs.le
      have hk8 : 1 / 8 ≤ k 1 (rayY 1 y s) := by
        unfold k
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : rayY 1 y s ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hRp.le (by linarith) 3
        linarith
      have := pp_nonneg s
      nlinarith
    · rw [pp_tail h1.le]; simp
  rw [MeasureTheory.integral_div, integral_pp] at hle
  unfold Ap
  linarith

lemma Ap_pos (ω : ℝ × ℝ) : 0 < Ap 1 (sqS bW ω.1 ω.2) :=
  lt_of_lt_of_le (by norm_num) (Ap_ge (y_nonneg ω) (y_lt ω))

lemma hYD (ω : ℝ × ℝ) : sqS bW ω.1 ω.2 ∈ YD 1 := YD_of_sub one_pos (y_nonneg ω) (y_lt ω)

lemma hb1 : ContDiff ℝ 1 bW := (contDiff_bε _).of_le (by norm_num)

/-- Continuity of the profile moment for an arbitrary continuous subcritical parameter. -/
lemma continuous_Ap_comp {α : Type*} [TopologicalSpace α] {Y : α → ℝ} (hY : Continuous Y)
    (hdom : ∀ x, Y x ∈ YD 1) : Continuous (fun x => Ap 1 (Y x)) := by
  have hf : Continuous (Function.uncurry fun (ω : α) (s : ℝ) =>
      kapC 1 (Y ω) s * pp s) := by
    have hm : Continuous fun q : α × ℝ => (Y q.1, q.2) :=
      (hY.comp continuous_fst).prodMk continuous_snd
    have hmem : ∀ q : α × ℝ, (Y q.1, q.2) ∈ YD 1 ×ˢ (univ : Set ℝ) :=
      fun q => mk_mem_prod (hdom q.1) (mem_univ _)
    have hc : Continuous fun q : α × ℝ => kapC 1 (Y q.1) q.2 :=
      ContinuousOn.comp_continuous (g := fun p : ℝ × ℝ => kapC 1 p.1 p.2)
        (f := fun q : α × ℝ => (Y q.1, q.2)) (continuousOn_kapC one_pos) hm hmem
    exact hc.mul (continuous_pp.comp continuous_snd)
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 1
  refine h.congr fun ω => ?_
  rw [Ap, integral_compact fun s hs => by rw [pp_tail hs.le, mul_zero]]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  simp only [kapC, kap, max_eq_left hs.1]

/-- The profile moment is continuous on the sky. -/
lemma continuous_Ap : Continuous fun ω : ℝ × ℝ => Ap 1 (sqS bW ω.1 ω.2) :=
  continuous_Ap_comp (continuous_sqS1 hb1) hYD

/-! ## 2. The delay `L(|b|²)` on the sky and the fitted `ζ` -/

/-- `1/L(|b|²)`. -/
def iL (ω : ℝ × ℝ) : ℝ := 1 / Lker 1 (Real.sqrt (sqS bW ω.1 ω.2))

lemma L_ge (ω : ℝ × ℝ) : 1 / 2 ≤ Lker 1 (Real.sqrt (sqS bW ω.1 ω.2)) := by
  have := (isRay ω).subcrit.Lker_ge; norm_num at this ⊢; exact this

lemma L_pos (ω : ℝ × ℝ) : 0 < Lker 1 (Real.sqrt (sqS bW ω.1 ω.2)) :=
  lt_of_lt_of_le (by norm_num) (L_ge ω)

lemma iL_pos (ω : ℝ × ℝ) : 0 < iL ω := one_div_pos.2 (L_pos ω)

lemma iL_le (ω : ℝ × ℝ) : iL ω ≤ 2 := by
  rw [iL, div_le_iff₀ (L_pos ω)]; linarith [L_ge ω]

lemma continuous_L : Continuous fun ω : ℝ × ℝ => Lker 1 (Real.sqrt (sqS bW ω.1 ω.2)) := by
  have h := (contDiffOn_LY one_pos).continuousOn.comp_continuous (continuous_sqS1 hb1) hYD
  refine h.congr fun ω => ?_
  simp only [Function.comp_apply, LY_eq (y_nonneg ω)]

lemma continuous_iL : Continuous iL :=
  continuous_const.div continuous_L fun ω => (L_pos ω).ne'

lemma int_iL : Integrable iL skyProb := integrable_skyProb continuous_iL.continuousOn

lemma int_yiL : Integrable (fun ω : ℝ × ℝ => sqS bW ω.1 ω.2 * iL ω) skyProb :=
  integrable_skyProb ((continuous_sqS1 hb1).mul continuous_iL).continuousOn

/-- The positive mean of a continuous non-negative function positive at an interior point. -/
lemma integral_pos_of {F : ℝ × ℝ → ℝ} (hF : Continuous F) (h0 : ∀ ω, 0 ≤ F ω) {ω₀ : ℝ × ℝ}
    (hω₀ : ω₀ ∈ skyDomain) (hpos : 0 < F ω₀) : 0 < ∫ ω, F ω ∂skyProb := by
  refine lt_of_le_of_ne (integral_nonneg h0) fun h => ?_
  have hae := (integral_eq_zero_iff_of_nonneg h0 (integrable_skyProb hF.continuousOn)).1 h.symm
  have := eqOn_skyDomain_of_ae hF.continuousOn hae ω₀ hω₀
  linarith

lemma pi2_mem : ((π / 2 : ℝ), (0 : ℝ)) ∈ skyDomain :=
  ⟨⟨by positivity, by linarith [pi_pos]⟩, ⟨le_rfl, by positivity⟩⟩

lemma y_pi2 : sqS bW (π / 2) 0 = 1 / 16 := by
  rw [bW, sqS_bε, cos_pi_div_two]; norm_num

lemma int_iL_pos : 0 < ∫ ω, iL ω ∂skyProb :=
  integral_pos_of continuous_iL (fun ω => (iL_pos ω).le) pi2_mem (iL_pos _)

lemma int_yiL_pos : 0 < ∫ ω, sqS bW ω.1 ω.2 * iL ω ∂skyProb := by
  refine integral_pos_of ((continuous_sqS1 hb1).mul continuous_iL)
    (fun ω => mul_nonneg (y_nonneg ω) (iL_pos ω).le) pi2_mem ?_
  show 0 < sqS bW (π / 2) 0 * iL (π / 2, 0)
  rw [y_pi2]; have := iL_pos (π / 2, 0); positivity

/-- **The fitted `ζ = -(κ₀/2)⟨|b|²/L⟩/⟨1/L⟩`.** -/
def ζW : ℝ := -(κ0 / 2) * (∫ ω, sqS bW ω.1 ω.2 * iL ω ∂skyProb) / ∫ ω, iL ω ∂skyProb

lemma ζW_neg : ζW < 0 := by
  unfold ζW κ0
  have := int_yiL_pos; have := int_iL_pos
  rw [div_neg_iff]; right; constructor <;> nlinarith

lemma ζW_ge : -(κ0 / 32) ≤ ζW := by
  have h1 := int_iL_pos
  have hle : ∫ ω, sqS bW ω.1 ω.2 * iL ω ∂skyProb ≤ ∫ ω, 1 / 16 * iL ω ∂skyProb :=
    integral_mono int_yiL (int_iL.const_mul _) fun ω =>
      mul_le_mul_of_nonneg_right (y_le ω) (iL_pos ω).le
  rw [MeasureTheory.integral_const_mul] at hle
  unfold ζW
  rw [le_div_iff₀ h1]
  unfold κ0 at *
  nlinarith

/-- `ζ⟨1/L⟩ + (κ₀/2)⟨|b|²/L⟩ = 0`. -/
lemma ζW_fit : ζW * (∫ ω, iL ω ∂skyProb) + κ0 / 2 * ∫ ω, sqS bW ω.1 ω.2 * iL ω ∂skyProb = 0 := by
  unfold ζW
  field_simp [int_iL_pos.ne']
  ring

/-! ## 3. The terminal radii -/

/-- `u = c(|b|²) - div b/2 + (ζ + κ₀|b|²/2)/L(|b|²)`, extended through `2x₃/(1 + |x|²)`. -/
def uW (x : V3) : ℝ :=
  cK 1 (Yb (1 / 4) x) + 1 / 4 * hx x + (ζW + κ0 / 2 * Yb (1 / 4) x) / LY 1 (Yb (1 / 4) x)

lemma Yb_YD (x : V3) : Yb (1 / 4) x ∈ YD 1 := YD_of_sub one_pos (Yb_nonneg _ x) (Yb_lt hε x)

lemma LY_pos (x : V3) : 0 < LY 1 (Yb (1 / 4) x) := by
  rw [LY_eq (Yb_nonneg _ x)]
  exact (RoundRay.isRay_round one_pos (Yb_nonneg _ x) (Yb_lt hε x)).subcrit.Lker_pos

lemma contDiff_uW : ContDiff ℝ 1 uW := by
  have hY : ContDiff ℝ 1 (Yb (1 / 4)) := by
    unfold Yb; exact contDiff_const.mul (contDiff_const.sub (contDiff_hx.pow 2))
  have hc := (contDiffOn_cK one_pos).comp_contDiff hY fun x => (Yb_lt hε x : Yb _ x ∈ Iio _)
  have hL := (contDiffOn_LY one_pos).comp_contDiff hY Yb_YD
  exact (hc.add (contDiff_const.mul contDiff_hx)).add
    ((contDiff_const.add (contDiff_const.mul hY)).div hL fun x => (LY_pos x).ne')

lemma uW_nVec (θ φ : ℝ) : uW (nVec θ φ) = intercept 1 (Real.sqrt (sqS bW θ φ)) -
    divS bW θ φ / 2 + (ζW + κ0 / 2 * sqS bW θ φ) / Lker 1 (Real.sqrt (sqS bW θ φ)) := by
  have hy0 : 0 ≤ sqS bW θ φ := dot_self_nonneg' _
  rw [uW, Yb_nVec, cK_eq one_pos hy0 (y_lt (θ, φ)), hx_nVec, LY_eq hy0, bW, divS_bε]
  ring

/-- `u ≥ 5/8 - κ₀/16 > 1/2` on the sphere. -/
lemma uW_ge (θ φ : ℝ) : 1 / 2 ≤ uW (nVec θ φ) := by
  have hy0 : 0 ≤ sqS bW θ φ := dot_self_nonneg' _
  have hyle : sqS bW θ φ ≤ 1 / 16 := y_le (θ, φ)
  have hr : IsRay 1 (Real.sqrt (sqS bW θ φ)) (rayY 1 (sqS bW θ φ)) := isRay (θ, φ)
  have hd1 : Real.sqrt (sqS bW θ φ) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hc := hr.subcrit.delay_quadratic hd1
  rw [Real.sq_sqrt hy0] at hc
  have hL : 0 < Lker 1 (Real.sqrt (sqS bW θ φ)) := L_pos (θ, φ)
  have hiL : 1 / Lker 1 (Real.sqrt (sqS bW θ φ)) ≤ 2 := iL_le (θ, φ)
  have hz := ζW_ge
  have hz0 := ζW_neg
  have hκ : κ0 = 1 / 10 := rfl
  have hq : -(κ0 / 16) ≤ (ζW + κ0 / 2 * sqS bW θ φ) / Lker 1 (Real.sqrt (sqS bW θ φ)) := by
    have e : (ζW + κ0 / 2 * sqS bW θ φ) / Lker 1 (Real.sqrt (sqS bW θ φ)) =
        (ζW + κ0 / 2 * sqS bW θ φ) * (1 / Lker 1 (Real.sqrt (sqS bW θ φ))) := by ring
    rw [e]
    have h1 : 0 < 1 / Lker 1 (Real.sqrt (sqS bW θ φ)) := by positivity
    rw [hκ] at hz ⊢
    nlinarith [mul_le_mul_of_nonneg_left hiL (le_of_lt (neg_pos.mpr hz0)),
      mul_nonneg hy0 h1.le]
  rw [uW_nVec, divS_bε]
  have hcos : -1 ≤ cos θ := neg_one_le_cos θ
  linarith

lemma uW_pos (θ φ : ℝ) : 0 < uW (nVec θ φ) := lt_of_lt_of_le (by norm_num) (uW_ge θ φ)

/-! ## 4. The shear coefficient and the frame matrix -/

/-- `κ = κ₀/A_p(|b|²)`, so that `μA_p = κ₀|b|²`. -/
def κW (ω : ℝ × ℝ) : ℝ := κ0 / Ap 1 (sqS bW ω.1 ω.2)

lemma κW_nonneg (ω : ℝ × ℝ) : 0 ≤ κW ω := div_nonneg (by norm_num [κ0]) (Ap_pos ω).le

lemma continuous_κW : Continuous κW :=
  continuous_const.div continuous_Ap fun ω => (Ap_pos ω).ne'

lemma κW_u (ω : ℝ × ℝ) : κW ω * sqS bW ω.1 ω.2 ≤ uW (nVec ω.1 ω.2) / 2 := by
  have hA := Ap_ge (y_nonneg ω) (y_lt ω)
  have hy := y_le ω
  have hy0 := y_nonneg ω
  have hu := uW_ge ω.1 ω.2
  have hκ : κW ω ≤ 24 / 10 := by
    unfold κW κ0
    rw [div_le_iff₀ (Ap_pos ω)]; linarith
  nlinarith [κW_nonneg ω]

lemma Hadapt11 (θ φ : ℝ) : AdaptedFrame.Hadapt bW θ φ 1 1 = -(1 / 4 * cos θ) := by
  rw [AdaptedFrame.Hadapt_apply, bW, fderiv_bε]
  simp only [AdaptedFrame.ehat, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, smul_dotProduct,
    neg_dotProduct, add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, nVec_two,
    eθ_dot_self, eφ_dot_self, eθ_dot_eφ, nVec_dot_eθ, nVec_dot_eφ, dotProduct_comm (eφ θ φ)
      (eθ θ φ)]
  have hc := sin_sq_add_cos_sq (AdaptedFrame.ψ (bε (1 / 4)) θ φ)
  linear_combination (-(1 / 4 * cos θ)) * hc

lemma continuous_Λ : Continuous fun ω : ℝ × ℝ => κW ω * AdaptedFrame.Hadapt bW ω.1 ω.2 1 1 := by
  simp only [Hadapt11]
  exact continuous_κW.mul ((continuous_const.mul (continuous_cos.comp continuous_fst)).neg)

/-! ## 5. The witness cone -/

lemma fit_mean_W : ∫ ω, intercept 1 (Real.sqrt (sqS bW ω.1 ω.2)) ∂skyProb =
    ∫ ω, uW (nVec ω.1 ω.2) ∂skyProb := by
  have hc := SkyDivergence.continuous_intercept_sky one_pos (contDiff_bε (1 / 4))
    (sqS_bε_lt hε)
  have i1 := integrable_skyProb hc.continuousOn
  have i2 := (integrable_skyProb (continuous_divS hb1).continuousOn).div_const 2
  have i3 := int_iL.const_mul ζW
  have i4 := int_yiL.const_mul (κ0 / 2)
  have e : ∫ ω, uW (nVec ω.1 ω.2) ∂skyProb = ∫ ω, (intercept 1 (Real.sqrt (sqS bW ω.1 ω.2)) -
      divS bW ω.1 ω.2 / 2 + (ζW * iL ω + κ0 / 2 * (sqS bW ω.1 ω.2 * iL ω))) ∂skyProb :=
    integral_congr_ae (Eventually.of_forall fun ω => by
      dsimp only; rw [uW_nVec, iL]; ring)
  have i12 : Integrable (fun ω : ℝ × ℝ => intercept 1 (Real.sqrt (sqS bW ω.1 ω.2)) -
      divS bW ω.1 ω.2 / 2) skyProb := i1.sub i2
  have i34 : Integrable (fun ω : ℝ × ℝ => ζW * iL ω + κ0 / 2 * (sqS bW ω.1 ω.2 * iL ω))
      skyProb := i3.add i4
  rw [e, integral_add i12 i34, integral_sub i1 i2, integral_add i3 i4,
    MeasureTheory.integral_div, integral_divS_skyProb hb1 (htan_bε _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ζW_fit]
  ring

lemma fit_plus_W (ω : ℝ × ℝ) : (skyShearRay 1 one_pos bW (fun θ φ => y_lt (θ, φ)) uW uW_pos κW
    κW_nonneg κW_u ω).ζr = (ζW : ℂ) := by
  refine (ζr_sRay _ _ _ _ _ _ _).trans ?_
  rw [AdaptedFrame.plus_Hadapt, plus_Hframe, uW_nVec, curlS_bε]
  have hL := (L_pos ω).ne'
  have hLc : (Lker 1 (Real.sqrt (sqS bW ω.1 ω.2)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL
  have hA := (Ap_pos ω).ne'
  have e : κW ω * sqS bW ω.1 ω.2 * Ap 1 (sqS bW ω.1 ω.2) / 2 = κ0 / 2 * sqS bW ω.1 ω.2 := by
    unfold κW; field_simp
  rw [e]
  push_cast
  field_simp
  ring

/-- **The simultaneous witness**: `b = (e₃ - x₃x)/4`, sheared generators of amplitude
`κ₀|b|²/A_p`, tangent datum `C = b`, `u` and `ζ = ζ_W < 0` solving `eq:fit`. -/
def witness : ExplicitShearedSkyCone where
  a := 1
  ha := one_pos
  b := bW
  hb := contDiff_bε _
  htan := htan_bε _
  hsub := fun θ φ => y_lt (θ, φ)
  u := uW
  hu := contDiff_uW
  hupos := uW_pos
  κ := κW
  hκ0 := κW_nonneg
  hκc := continuous_κW
  hκu := κW_u
  hΛc := continuous_Λ
  Cv := fun ω => bW (nVec ω.1 ω.2)
  hCv := hb1.continuous.comp continuous_nVec
  p0 := fun _ => 0
  hp0 := fun _ => le_rfl
  hp0c := continuousOn_const
  ζ := (ζW : ℂ)
  fit_mean := fit_mean_W
  fit_plus := fit_plus_W

/-! ## 6. Its properties -/

lemma witness_b_ne : ∃ x : V3, x ⬝ᵥ x = 1 ∧ witness.b x ≠ 0 := by
  refine ⟨![1, 0, 0], by rw [dot3]; simp, fun h => ?_⟩
  have := congrFun h 2
  simp [witness, bW, bε, e3] at this

lemma witness_ζ_ne : witness.ζ ≠ 0 := by
  show (ζW : ℂ) ≠ 0
  exact Complex.ofReal_ne_zero.2 ζW_neg.ne

lemma witness_Cv (ω : ℝ × ℝ) : witness.Cv ω = bW (nVec ω.1 ω.2) := rfl

lemma witness_Cv_tangent (ω : ℝ × ℝ) : witness.Cv ω ⬝ᵥ nVec ω.1 ω.2 = 0 :=
  htan_bε _ _ (nVec_dot_self _ _)

lemma witness_u : witness.u = uW := rfl
lemma witness_b : witness.b = bW := rfl
lemma witness_κ : witness.κ = κW := rfl

/-- The generator on the equator is genuinely sheared: `β(0) = -μ/2 ≠ 0`. -/
lemma witness_shear : (witness.ray (π / 2, 0)).X.β 0 ≠ 0 := by
  have hD := witness.isDiag (π / 2, 0)
  rw [hD.hβ, ph_zero, Complex.ofReal_ne_zero]
  intro h
  have hμ : witness.κ (π / 2, 0) * sqS witness.b (π / 2, (0:ℝ)).1 (π / 2, (0:ℝ)).2 = 0 := by
    linarith
  have e : witness.κ (π / 2, 0) * sqS witness.b (π / 2, (0:ℝ)).1 (π / 2, (0:ℝ)).2 =
      κW (π / 2, 0) * (1 / 16) := by
    show κW (π / 2, 0) * sqS bW (π / 2) 0 = _
    rw [y_pi2]
  have hκ : 0 < κW (π / 2, 0) := div_pos (by norm_num [κ0]) (Ap_pos _)
  rw [e] at hμ
  linarith

lemma gradS_dot_n (u : V3 → ℝ) (θ φ : ℝ) : gradS u θ φ ⬝ᵥ nVec θ φ = 0 := by
  simp only [gradS, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (eθ θ φ),
    dotProduct_comm (eφ θ φ), nVec_dot_eθ, nVec_dot_eφ, mul_zero, add_zero]

/-- **The current is tangent to the sphere.** -/
lemma witness_w_tangent (s : ℝ) (ω : ℝ × ℝ) : witness.w s ω ⬝ᵥ nVec ω.1 ω.2 = 0 := by
  have h3 : bW (nVec ω.1 ω.2) ⬝ᵥ nVec ω.1 ω.2 = 0 := htan_bε _ _ (nVec_dot_self _ _)
  simp only [ExplicitShearedSkyCone.w, wv, wn, ExplicitShearedSkyCone.Λ, smul_dotProduct,
    add_dotProduct, smul_eq_mul, witness_Cv, witness_u, witness_b, h3, gradS_dot_n]
  ring

lemma uW_const_φ (θ φ : ℝ) : uW (nVec θ φ) = uW (nVec θ 0) := by
  rw [uW_nVec, uW_nVec, bW, sqS_bε, sqS_bε, divS_bε, divS_bε]

/-- `u` is zonal: its derivative along `e_φ` vanishes. -/
lemma fderiv_uW_eφ (θ φ : ℝ) : fderiv ℝ uW (nVec θ φ) (sin θ • eφ θ φ) = 0 := by
  have hd : HasDerivAt (fun φ' => uW (nVec θ φ')) (fderiv ℝ uW (nVec θ φ) (sin θ • eφ θ φ)) φ :=
    ((contDiff_uW.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt φ
      (hasDerivAt_nVec_φ (θ := θ) (φ := φ))
  have hc : HasDerivAt (fun φ' => uW (nVec θ φ')) 0 φ := by
    have e : (fun φ' => uW (nVec θ φ')) = fun _ => uW (nVec θ 0) :=
      funext fun φ' => uW_const_φ θ φ'
    rw [e]; exact hasDerivAt_const _ _
  exact hd.unique hc

lemma eφ_two (θ φ : ℝ) : eφ θ φ 2 = 0 := by simp [eφ]

lemma bW_dot_eθ (θ φ : ℝ) : bW (nVec θ φ) ⬝ᵥ eθ θ φ = -sin θ / 4 := by
  have hθ : eθ θ φ 2 = -sin θ := by simp [eθ]
  simp only [bW, bε, smul_dotProduct, sub_dotProduct, NonzeroImpactWitness.e3_dot, hθ,
    nVec_dot_eθ, smul_eq_mul]
  ring

lemma bW_dot_eφ (θ φ : ℝ) : bW (nVec θ φ) ⬝ᵥ eφ θ φ = 0 := by
  simp only [bW, bε, smul_dotProduct, sub_dotProduct, NonzeroImpactWitness.e3_dot, eφ_two,
    nVec_dot_eφ, smul_eq_mul]
  ring

lemma uW_deriv_θ (θ φ : ℝ) :
    HasDerivAt (fun t => uW (nVec t φ)) (fderiv ℝ uW (nVec θ φ) (eθ θ φ)) θ :=
  ((contDiff_uW.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_nVec_θ (θ := θ) (φ := φ))

/-- Equatorial reflection cancels the even terms in the fitted delay. -/
lemma gradS_uW_equator (φ : ℝ) : gradS uW (π / 2) φ ⬝ᵥ eθ (π / 2) φ = -(1 / 4) := by
  have he : (fun t => uW (nVec t φ) - uW (nVec (π - t) φ)) = fun t => cos t / 2 := by
    funext t
    rw [uW_nVec, uW_nVec, bW, sqS_bε, sqS_bε, divS_bε, divS_bε, cos_pi_sub, neg_sq]
    ring
  have h := (uW_deriv_θ (π / 2) φ).sub
    ((uW_deriv_θ (π - π / 2) φ).comp (π / 2) ((hasDerivAt_id' (π / 2)).const_sub π))
  have h' : HasDerivAt (fun t => uW (nVec t φ) - uW (nVec (π - t) φ)) _ (π / 2) := h
  rw [he, show π - π / 2 = π / 2 by ring] at h'
  have heq := h'.unique ((hasDerivAt_cos (π / 2)).div_const 2)
  rw [sin_pi_div_two] at heq
  simp only [gradS, add_dotProduct, smul_dotProduct, smul_eq_mul, eθ_dot_self,
    dotProduct_comm (eφ _ _) (eθ _ _), eθ_dot_eφ]
  linarith

/-- The physical initial current has a strictly negative meridional component at the equator. -/
lemma witness_w_ne : witness.w 0 (π / 2, 0) ≠ 0 := by
  have hd := witness.isDiag (π / 2, 0)
  have hp := hd.φ_pos (le_refl 0)
  have hr := hd.rφ_pos (le_refl 0)
  have hl : witness.Λ (π / 2, 0) = 0 := by
    simp [ExplicitShearedSkyCone.Λ, witness_b, Hadapt11]
  intro h
  have h1 := congrArg (fun v => v ⬝ᵥ eθ (π / 2) 0) h
  simp only [ExplicitShearedSkyCone.w, wv, wn, hl, smul_zero, add_zero,
    add_dotProduct, smul_dotProduct, smul_eq_mul, witness_Cv, witness_u,
    bW_dot_eθ, gradS_uW_equator, sin_pi_div_two, zero_dotProduct] at h1
  have he := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hr.ne')
  linarith

/-- **A simultaneous sheared nonzero-impact witness.** There is an explicit sheared cone with
a nonzero impact field, genuinely sheared generators, a nonzero tangent current, both fitting
equations solved (with `ζ ≠ 0`), every per-ray identity derived, and `a∘ < 2𝓔_*` strictly. -/
theorem exists_explicit_sheared_cone : ∃ C : ExplicitShearedSkyCone,
    (∃ x : V3, x ⬝ᵥ x = 1 ∧ C.b x ≠ 0) ∧ (∃ ω, (C.ray ω).X.β 0 ≠ 0) ∧
    (∀ s ω, C.w s ω ⬝ᵥ nVec ω.1 ω.2 = 0) ∧ (∃ s ω, C.w s ω ≠ 0) ∧ C.ζ ≠ 0 ∧
    C.toSolved.toFitted.aC < C.toSolved.toFitted.Estar2 :=
  ⟨witness, witness_b_ne, ⟨_, witness_shear⟩, witness_w_tangent, ⟨_, _, witness_w_ne⟩,
    witness_ζ_ne, witness.aC_lt_Estar2 witness_ζ_ne⟩

/-- **The solved form**: a `SolvedNonzeroImpactCone` (every field derived) with `b ≠ 0`, a
genuinely sheared generator, a nonzero tangent current and `a∘ < 2𝓔_*`. -/
theorem exists_sheared_nonzero_impact_cone : ∃ C : NonzeroImpactFull.SolvedNonzeroImpactCone,
    (∃ x : V3, x ⬝ᵥ x = 1 ∧ C.b x ≠ 0) ∧ (∃ ω, (C.ray ω).X.β 0 ≠ 0) ∧ C.ζ ≠ 0 ∧
    C.toFitted.aC < C.toFitted.Estar2 :=
  ⟨witness.toSolved, witness_b_ne, ⟨_, witness_shear⟩, witness_ζ_ne,
    witness.aC_lt_Estar2 witness_ζ_ne⟩

/-! ## 7. A round witness with a tangent current -/

/-- The same global initial datum on the round cone. -/
def roundTangentCone : RoundSkyCone :=
  { NonzeroImpactWitness.witnessCone with
    Cv := fun ω => bW (nVec ω.1 ω.2)
    hCv := hb1.continuous.comp continuous_nVec }

/-- A round solved cone with a global tangent current nonzero on the equator. -/
theorem exists_round_tangent_current : ∃ C : RoundSkyCone,
    (∃ x : V3, x ⬝ᵥ x = 1 ∧ C.b x ≠ 0) ∧ (∀ ω, C.Cv ω ⬝ᵥ nVec ω.1 ω.2 = 0) ∧
    (∃ ω, C.Cv ω ≠ 0) ∧ (∃ F : V3 → V3, ContDiff ℝ 2 F ∧ ∀ ω, C.Cv ω = F (nVec ω.1 ω.2)) ∧
    C.ζ = 0 ∧ C.toSolved.toFitted.aC ≤ C.toSolved.toFitted.Estar2 := by
  refine ⟨roundTangentCone, ⟨![1, 0, 0], by rw [dot3]; simp, fun h => ?_⟩,
    witness_Cv_tangent, ⟨(π / 2, 0), ?_⟩, ⟨bW, contDiff_bε _, fun _ => rfl⟩,
    rfl, roundTangentCone.energy_ge⟩
  · have := congrFun h 2
    simp [roundTangentCone, NonzeroImpactWitness.witnessCone, bε, e3] at this
  · intro h
    have hy := y_pi2
    rw [sqS, show bW (nVec (π / 2) 0) = 0 from h, zero_dotProduct] at hy
    norm_num at hy

end

end NullPenrose.ShearedComplete.ShearedWitness
