module

public import NullPenrose.Characteristic.RoundMomentum

/-!
# Continuing the actual generator current to infinity

The cut data determine the integration constant of the round comparison.
`flatW_eq_level` identifies the resulting field with the connection on the finite
piece. `flatW_eq_appended` gives its continuation and `currentPrice_eq` identifies
the entire convergent radial integral with the finite integral and the graph cost.
The current, area and initial pressure all come from the same cylinder.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential.Unconditional

/-- The quadratic density of `A/(s+u)² − U/(s+u)` is genuinely integrable. -/
lemma appended_integrable (A U : V3) {T u : ℝ} (h : 0 < T + u) :
    IntegrableOn (fun s =>
      (((s + u) ^ 2)⁻¹ • A - (1 / (s + u)) • U) ⬝ᵥ
        (((s + u) ^ 2)⁻¹ • A - (1 / (s + u)) • U)) (Ioi T) := by
  have h₄ := (FiniteInequality.integral_Ioi_shift_inv_pow 2 h).1.const_mul (A ⬝ᵥ A)
  have h₃ := (FiniteInequality.integral_Ioi_shift_inv_pow 1 h).1.const_mul (2 * (A ⬝ᵥ U))
  have h₂ := (FiniteInequality.integral_Ioi_shift_inv_pow 0 h).1.const_mul (U ⬝ᵥ U)
  refine IntegrableOn.congr_fun ((h₄.sub h₃).add h₂) (fun s hs => ?_) measurableSet_Ioi
  have hs' : 0 < s + u := by have : T < s := hs; linarith
  simp only [Pi.add_apply, Pi.sub_apply, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm U A]
  field_simp
  ring

/-- Integrating the three powers gives a closed expression in the conserved
vector and the derivative of the first radius. -/
lemma appended_price (A U : V3) {u : ℝ} (hu : 0 < u) :
    ∫ s in Ioi (0 : ℝ),
      (((s + u) ^ 2)⁻¹ • A - (1 / (s + u)) • U) ⬝ᵥ
        (((s + u) ^ 2)⁻¹ • A - (1 / (s + u)) • U) =
        U ⬝ᵥ U / u - A ⬝ᵥ U / u ^ 2 + A ⬝ᵥ A / (3 * u ^ 3) := by
  have h : 0 < 0 + u := by simpa
  have h₄ := FiniteInequality.integral_Ioi_shift_inv_pow 2 h
  have h₃ := FiniteInequality.integral_Ioi_shift_inv_pow 1 h
  have h₂ := FiniteInequality.integral_Ioi_shift_inv_pow 0 h
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      (((s + u) ^ 2)⁻¹ • A - (1 / (s + u)) • U) ⬝ᵥ
        (((s + u) ^ 2)⁻¹ • A - (1 / (s + u)) • U) =
      (A ⬝ᵥ A * (1 / (s + u) ^ (2 + 2)) - 2 * (A ⬝ᵥ U) * (1 / (s + u) ^ (1 + 2)) +
        U ⬝ᵥ U * (1 / (s + u) ^ (0 + 2))) := by
    intro s hs
    have hs' := add_pos (show 0 < s from hs) hu
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm U A]
    field_simp
    ring
  have i₄ := h₄.1.const_mul (A ⬝ᵥ A)
  have i₃ := h₃.1.const_mul (2 * (A ⬝ᵥ U))
  have i₂ := h₂.1.const_mul (U ⬝ᵥ U)
  have he := integral_add (i₄.sub i₃) i₂
  simp only [Pi.sub_apply] at he
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, he, integral_sub i₄ i₃,
    integral_const_mul, integral_const_mul, integral_const_mul, h₄.2, h₃.2, h₂.2]
  push_cast
  field_simp
  ring

/-- Computing the Euclidean norm of a tangent combination in the moving frame
uses no polar denominators. -/
lemma tangential_sq {p q : V3} {θ φ : ℝ} (hp : p ⬝ᵥ nVec θ φ = 0)
    (hq : q ⬝ᵥ nVec θ φ = 0) (a b : ℝ) :
    (a • p - b • q) ⬝ᵥ (a • p - b • q) =
      ‖a • mkE2 (p ⬝ᵥ eθ θ φ) (p ⬝ᵥ eφ θ φ) -
        b • mkE2 (q ⬝ᵥ eθ θ φ) (q ⬝ᵥ eφ θ φ)‖ ^ 2 := by
  rw [(frameS θ φ).dot_eq, smul_mkE2, smul_mkE2, mkE2_sub, norm_sq_mkE2]
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hp, hq]
  ring

namespace SmoothBalanceSheet

variable (S : SmoothBalanceSheet)

/-- The constant `A = R₁²Z` transported from the last cut. -/
def transported (x : V3) : V3 := S.R1a x ^ 2 • S.Zamb x

lemma transported_cont : Continuous S.transported :=
  (S.hR1a.continuous.pow 2).smul S.hZamb.continuous

/-- The round comparison uses the actual cut flux, expressed in the convention
`w = (C + (u−s)∇u)/(s+u)²`. The initial expansion is accounted for separately. -/
def roundData : RoundDatum where
  uA := S.ua
  huA := S.hua.of_le (by norm_num)
  huApos x hx := by
    obtain ⟨ω, _, rfl⟩ := exists_skyDomain_nVec hx
    exact S.ua_pos _ _
  Cv ω := S.transported (nVec ω.1 ω.2) -
    (2 * S.ua (nVec ω.1 ω.2)) • tgrad S.ua (nVec ω.1 ω.2)
  hCv := (S.transported_cont.comp continuous_nVec).sub
    ((continuous_const.mul (S.hua.continuous.comp continuous_nVec)).smul
      ((contDiff_tgrad S.hua).continuous.comp continuous_nVec))
  p0 _ := 0
  hp0 _ := le_rfl
  hp0c := continuousOn_const
  A := ∫ ω, S.ua (nVec ω.1 ω.2) ∂skyProb
  κ := dc 1 / 2
  hκ0 := half_pos (dc_pos one_pos)
  hκ := half_lt_self (dc_pos one_pos)
  hA := le_rfl

lemma aCirc_eq (hj : S.NoNullFlux) : S.roundData.aCirc = S.aC := by
  unfold aC
  simp only [S.ri_eq_ua hj]
  rfl

lemma flatW_eq_appended (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    S.roundData.flatW ω s =
      ((s + S.ua (nVec ω.1 ω.2)) ^ 2)⁻¹ • S.transported (nVec ω.1 ω.2) -
      (1 / (s + S.ua (nVec ω.1 ω.2))) • tgrad S.ua (nVec ω.1 ω.2) := by
  have h := (add_pos_of_nonneg_of_pos hs (S.ua_pos ω.1 ω.2)).ne'
  simp only [RoundDatum.flatW, roundData, ← tgrad_eq_gradS]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

/-- No jump of the level current occurs at the moving break in the shear-free
case. The solution of momentum agrees with `flatW` up to both endpoints. -/
theorem flatW_eq_level (hj : S.NoNullFlux) (hm : S.Momentum) (ω : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    S.roundData.flatW ω s = S.W (s, nVec ω.1 ω.2) := by
  have h := S.conserved hj hm ω.1 ω.2 hs
  change S.r s ω.1 ω.2 ^ 2 • S.W (s, nVec ω.1 ω.2) +
      (s + S.ua (nVec ω.1 ω.2)) • tgrad S.ua (nVec ω.1 ω.2) =
    S.transported (nVec ω.1 ω.2) at h
  rw [S.r_eq_add hj ω.1 ω.2 hs] at h
  rw [S.flatW_eq_appended ω hs.1, ← h]
  have hn := (add_pos_of_nonneg_of_pos hs.1 (S.ua_pos ω.1 ω.2)).ne'
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

/-- Pointwise price on the appended ray. -/
def currentSq (ω : ℝ × ℝ) (s : ℝ) : ℝ :=
  S.roundData.flatW ω s ⬝ᵥ S.roundData.flatW ω s

lemma currentSq_integrable (ω : ℝ × ℝ) : IntegrableOn (S.currentSq ω) (Ioi 0) := by
  have hu : 0 < 0 + S.ua (nVec ω.1 ω.2) := by rw [zero_add]; exact S.ua_pos _ _
  refine (appended_integrable (S.transported (nVec ω.1 ω.2))
    (tgrad S.ua (nVec ω.1 ω.2)) hu).congr_fun (fun s hs => ?_) measurableSet_Ioi
  rw [currentSq, S.flatW_eq_appended ω (le_of_lt hs)]

lemma currentSq_frame (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    S.currentSq ω s =
      ‖((S.toDatum.T ω.1 ω.2 + S.toDatum.u ω.1 ω.2) ^ 2 / (s + S.toDatum.u ω.1 ω.2) ^ 2) •
        S.toDatum.Z ω.1 ω.2 - (1 / (s + S.toDatum.u ω.1 ω.2)) • S.toDatum.du ω.1 ω.2‖ ^ 2 := by
  rw [currentSq, S.flatW_eq_appended ω hs, transported, smul_smul, ← S.T_add_ua,
    inv_mul_eq_div, tangential_sq (S.Zamb_tan ω.1 ω.2) (show
      tgrad S.ua (nVec ω.1 ω.2) ⬝ᵥ nVec ω.1 ω.2 = 0 from tproj_tangent (nVec_unit ω.1 ω.2) _),
    tgrad_dot_eθ, tgrad_dot_eφ]
  rfl

/-- The current price on a complete generator. -/
def currentPrice (θ φ : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), S.currentSq (θ, φ) s

lemma currentPrice_closed (θ φ : ℝ) :
    let x := nVec θ φ
    let A := S.transported x
    let U := tgrad S.ua x
    S.currentPrice θ φ =
      U ⬝ᵥ U / S.ua x - A ⬝ᵥ U / S.ua x ^ 2 + A ⬝ᵥ A / (3 * S.ua x ^ 3) := by
  dsimp only
  rw [← appended_price _ _ (S.ua_pos θ φ)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  rw [currentSq, S.flatW_eq_appended (θ, φ) (le_of_lt hs)]

/-- Matter cost on the original sheet only. -/
def matter (θ φ : ℝ) : ℝ := ∫ s in (0 : ℝ)..S.T (nVec θ φ), S.r s θ φ ^ 2 * S.ee s θ φ

lemma C2_matter : C2 S.matter :=
  C2_moving (G := fun s θ φ => S.r s θ φ ^ 2 * S.ee s θ φ) ((S.C3_r.pow 2).mul S.C3_ee)
    S.toDatum.hTc

lemma currentPrice_eq (hj : S.NoNullFlux) (hm : S.Momentum) (θ φ : ℝ) :
    S.currentPrice θ φ = S.toDatum.Wf θ φ - S.matter θ φ +
      (‖S.toDatum.du θ φ‖ ^ 2 / S.toDatum.R1 θ φ -
       inner ℝ (S.toDatum.Z θ φ) (S.toDatum.du θ φ) +
       S.toDatum.R1 θ φ * ‖S.toDatum.Z θ φ‖ ^ 2 / 3) := by
  have hT := (S.hTpos θ φ).le
  have hi := S.currentSq_integrable (θ, φ)
  have hi₁ : IntegrableOn (S.currentSq (θ, φ)) (Ioc 0 (S.T (nVec θ φ))) :=
    hi.mono_set Ioc_subset_Ioi_self
  have hi₂ := hi.mono_set (Ioi_subset_Ioi hT)
  rw [currentPrice, ← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi hi₁ hi₂]
  congr 1
  · have iW : IntervalIntegrable
        (fun s => S.r s θ φ ^ 2 * (S.wq2 s θ φ + S.ee s θ φ)) volume 0 (S.T (nVec θ φ)) :=
      (((S.C3_r.slice θ φ).pow 2).mul ((S.C3_wq2.slice θ φ).add (S.C3_ee.slice θ φ))).intervalIntegrable _ _
    have iM : IntervalIntegrable (fun s => S.r s θ φ ^ 2 * S.ee s θ φ)
        volume 0 (S.T (nVec θ φ)) :=
      (((S.C3_r.slice θ φ).pow 2).mul (S.C3_ee.slice θ φ)).intervalIntegrable _ _
    change _ = (∫ s in (0 : ℝ)..S.T (nVec θ φ),
      S.r s θ φ ^ 2 * (S.wq2 s θ φ + S.ee s θ φ)) - S.matter θ φ
    rw [matter, ← intervalIntegral.integral_sub iW iM, intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    simp only [currentSq, S.flatW_eq_level hj hm (θ, φ) ⟨hs.1.le, hs.2⟩, wq2]
    field_simp [S.r_ne _ _ _]
    ring
  · have he := FiniteInequality.terminal_cost (S.toDatum.Z θ φ)
      (S.toDatum.du θ φ) (S.toDatum.hR1 θ φ)
    refine Eq.trans ?_ he
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs =>
      S.currentSq_frame (θ, φ) (hT.trans (le_of_lt hs))

lemma C2_currentPrice (hj : S.NoNullFlux) (hm : S.Momentum) : C2 S.currentPrice := by
  have he := funext fun θ => funext fun φ => S.currentPrice_eq hj hm θ φ
  rw [he]
  exact (S.toDatum.C2_Wf.sub S.C2_matter).add S.toDatum.C2_tail

lemma flatE2_eq : S.roundData.flatE2 =
    ∫ ω, (S.ua (nVec ω.1 ω.2) + S.currentPrice ω.1 ω.2) ∂skyProb := by
  unfold RoundDatum.flatE2
  simp only [roundData, mul_zero, add_zero]
  rfl

/-- The flat bound follows from Theorem 12 for the continued current, with no
fit or compactness hypotheses on the cylinder. -/
theorem current_comparison (hj : S.NoNullFlux) :
    S.aC ≤ ∫ ω, (S.ua (nVec ω.1 ω.2) + S.currentPrice ω.1 ω.2) ∂skyProb := by
  have h := round_penrose_unconditional S.roundData S.hua
  rw [S.aCirc_eq hj] at h
  exact h.trans_eq S.flatE2_eq

end SmoothBalanceSheet

end

end NullPenrose.Characteristic
