module

public import NullPenrose.Characteristic.ChargedSheet
public import NullPenrose.Characteristic.CapFamily

/-!
# Coordinate `thm:charge` on non-radial sheets and the general-`N` resolution

**Part A** (`ChargedSheet`): on every `ChargedSheet` (a smooth balance sheet with a moving break,
angularly varying `r`, focusing and a connection one-form, carrying a Maxwell field with
angularly varying ray densities `ρ_E = r²P`, `ρ_B = r²B_M` and no transverse current) the charged
balance `balance_ch`, the master inequality `master`, **`eq:flatprice`** (`flatprice`) and
**`thm:charge`** `𝓔_ch ≥ m_{ν,Q}(a∘)` (`thm_charge_coordinate`, unconditionally when `Q ≥ a∘` or
`⟨u⟩ ≥ a∘`) are derived; `exists_nonradial_charged` and `rn_ads_equality` are the witnesses.

**Part B** (this file): **`prop:chresolution` for every finite set of test functions**
(`prop_chresolution_smooth`, and `prop_chresolution_smooth_general_N` for all polynomials of
degree `≤ N`, i.e. all spherical harmonics through degree `N`). On the cylinder of
`prop:chresolution` with first cut `r = u(x)` and charge `G(x)`, the doubled uncorrected energy
density at `r = R₀` is `chDensity = u + νu³ - Δ_S u + |∇_S u|²/u + G²(1/u - 1/R₀)` and the
electric reading is `P = G/R₀²`. Fix `0 < Q < a₀ < R₀`, `ν ≥ 0` and `C¹` test functions
`φ₁, …, φ_K`. Tchakaloff quadrature (`ZonalCaps.exists_sky_quadrature`) gives distinct centers
`c` with weights `w_c ≥ 0`, `∑ w_c = 1`, integrating every `φ_k` exactly. With the smooth
logarithmic caps `κ_δ(x·c)` (`k = ∑_c κ_δ(x·c)`), `u = (s + (√U - s)k)²`, `U = R₀(1 - δ⁸)`, and
the inner bumps `G = ∑_c (Q w_c/m_δ) β_δ(x·c)`:

* `u`, `G` are `C^∞`, `0 < u < R₀` on the sky, `G ≥ 0` is supported where `u = U`, `⟨G⟩ = Q`;
* the outer value `s` is fixed by the intermediate value theorem so that
  `⟨chDensity⟩ = a₊ + νa₊³` **exactly**, the doubled energy of the radial reading;
* every moment converges to its radial value: `⟨G φ_k⟩ → Q⟨φ_k⟩` and
  `⟨chDensity φ_k⟩ → (a₊ + νa₊³)⟨φ_k⟩` (`Δ_S u` is moved onto `φ_k` by
  `ZonalCaps.sky_ibp`, and `⟨|∇_S u|²⟩ = O(1/|log δ|)`);
* `a∘ = ⟨u²⟩^{1/2} → a₊`.

The finite-test argument allows arbitrary positive quadrature. The equal-weight specialization
in `ExactResolution` gives simultaneous equality through degree `N` at each sufficiently small
scale.
-/

@[expose] public section

namespace NullPenrose.Characteristic.ChargedResolution

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.Characteristic.ZonalCaps NullPenrose.Characteristic.CapFamily

/-! ## 1. The energy density and elementary inequalities -/

/-- **The doubled uncorrected energy density** at the last cut `r = R₀` of the cylinder with first
cut `r = u` and charge density `G`: `u + νu³ - Δ_S u + |∇_S u|²/u + G²(1/u - 1/R₀)`. -/
def chDensity (ν R₀ : ℝ) (u G : V3 → ℝ) (θ φ : ℝ) : ℝ :=
  u (nVec θ φ) + ν * u (nVec θ φ) ^ 3 - lapS u θ φ +
    tgrad u (nVec θ φ) ⬝ᵥ tgrad u (nVec θ φ) / u (nVec θ φ) +
    G (nVec θ φ) ^ 2 * (1 / u (nVec θ φ) - 1 / R₀)

lemma int_cont {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Integrable F skyProb :=
  integrable_skyProb hF.continuousOn

lemma integral_const_sky (c : ℝ) : ∫ _ω : ℝ × ℝ, c ∂skyProb = c := by simp

/-- `a^(n+1) - b^(n+1) ≤ (n + 1) S^n (a - b)` for `0 ≤ b ≤ a ≤ S`. -/
lemma pow_succ_sub_le {a b S : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (haS : a ≤ S) (n : ℕ) :
    a ^ (n + 1) - b ^ (n + 1) ≤ (n + 1) * S ^ n * (a - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 ≤ a := hb.trans hba
    have h1 : a ^ (n + 1) ≤ S ^ (n + 1) := pow_le_pow_left₀ ha haS _
    have h2 : 0 ≤ a ^ (n + 1) - b ^ (n + 1) := sub_nonneg.2 (pow_le_pow_left₀ hb hba _)
    have hab : 0 ≤ a - b := sub_nonneg.2 hba
    have hbS : b ≤ S := hba.trans haS
    have e : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) =
        a ^ (n + 1) * (a - b) + b * (a ^ (n + 1) - b ^ (n + 1)) := by ring
    rw [e]
    have k1 : a ^ (n + 1) * (a - b) ≤ S ^ (n + 1) * (a - b) := mul_le_mul_of_nonneg_right h1 hab
    have k2 : b * (a ^ (n + 1) - b ^ (n + 1)) ≤ S * ((n + 1) * S ^ n * (a - b)) :=
      mul_le_mul hbS ih h2 (hb.trans hbS)
    have e2 : S ^ (n + 1) * (a - b) + S * ((n + 1) * S ^ n * (a - b)) =
        ((n + 1 : ℕ) + 1 : ℝ) * S ^ (n + 1) * (a - b) := by push_cast; ring
    linarith

/-- `0 ≤ (s + dk)^(n+1) - s^(n+1) ≤ (n + 1) S^(n+1) k` for `s, d ≥ 0`, `s + d = S`, `k ∈ [0, 1]`. -/
lemma affine_pow_sub {s d k S : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hS : s + d = S) (n : ℕ) :
    0 ≤ (s + d * k) ^ (n + 1) - s ^ (n + 1) ∧
      (s + d * k) ^ (n + 1) - s ^ (n + 1) ≤ (n + 1) * S ^ (n + 1) * k := by
  have hdk : 0 ≤ d * k := mul_nonneg hd hk0
  have hle : s + d * k ≤ S := by nlinarith
  refine ⟨sub_nonneg.2 (pow_le_pow_left₀ hs (by linarith) _), ?_⟩
  have h := pow_succ_sub_le hs (by linarith : s ≤ s + d * k) hle n
  have hSn : 0 ≤ S ^ n := pow_nonneg (by linarith) _
  have hdS : d * k ≤ S * k := mul_le_mul_of_nonneg_right (by linarith) hk0
  calc _ ≤ (n + 1) * S ^ n * (s + d * k - s) := h
    _ = (n + 1) * S ^ n * (d * k) := by ring
    _ ≤ (n + 1) * S ^ n * (S * k) := mul_le_mul_of_nonneg_left hdS (by positivity)
    _ = (n + 1) * S ^ (n + 1) * k := by ring

/-- **Cauchy–Schwarz on the sky**: `⟨a·b⟩² ≤ ⟨|a|²⟩⟨|b|²⟩`. -/
lemma integral_dot_sq_le {a b : ℝ × ℝ → V3} (ha : Continuous a) (hb : Continuous b) :
    (∫ ω, a ω ⬝ᵥ b ω ∂skyProb) ^ 2 ≤
      (∫ ω, a ω ⬝ᵥ a ω ∂skyProb) * ∫ ω, b ω ⬝ᵥ b ω ∂skyProb := by
  set A := ∫ ω, a ω ⬝ᵥ a ω ∂skyProb
  set B := ∫ ω, b ω ⬝ᵥ b ω ∂skyProb
  set C := ∫ ω, a ω ⬝ᵥ b ω ∂skyProb
  have iA : Integrable (fun ω => a ω ⬝ᵥ a ω) skyProb := int_cont (ha.dotProduct ha)
  have iB : Integrable (fun ω => b ω ⬝ᵥ b ω) skyProb := int_cont (hb.dotProduct hb)
  have iC : Integrable (fun ω => a ω ⬝ᵥ b ω) skyProb := int_cont (ha.dotProduct hb)
  have key : ∀ τ : ℝ, 0 ≤ A * (τ * τ) + 2 * C * τ + B := fun τ => by
    have h0 : 0 ≤ ∫ ω, (τ • a ω + b ω) ⬝ᵥ (τ • a ω + b ω) ∂skyProb :=
      integral_nonneg fun ω => CapFamily.dot_self_nonneg' _
    have e : ∀ ω, (τ • a ω + b ω) ⬝ᵥ (τ • a ω + b ω) =
        (τ * τ) * (a ω ⬝ᵥ a ω) + (2 * τ) * (a ω ⬝ᵥ b ω) + b ω ⬝ᵥ b ω := fun ω => by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (b ω) (a ω)]
      ring
    simp_rw [e] at h0
    rw [integral_add ((iA.const_mul _).fun_add (iC.const_mul _)) iB,
      integral_add (iA.const_mul _) (iC.const_mul _), integral_const_mul,
      integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith

/-- A continuous ambient function is bounded on the sky. -/
lemma mul_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a| * |b| ≤ 1 := by
  nlinarith [abs_nonneg a, abs_nonneg b]

lemma exists_bound_sky {f : V3 → ℝ} (hf : Continuous f) :
    ∃ B, 0 ≤ B ∧ ∀ θ φ, |f (nVec θ φ)| ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V3) 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun θ φ => (hC _ ?_).trans (le_max_left _ _)⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;> simp [nVec, abs_mul] <;>
    first
    | exact mul_abs_le_one (abs_sin_le_one _) (abs_cos_le_one _)
    | exact mul_abs_le_one (abs_sin_le_one _) (abs_sin_le_one _)
    | exact abs_cos_le_one _

/-! ## 2. The cap construction -/

/-- The inner value `U = R₀(1 - δ⁸)` of `u`. -/
def resU (R₀ δ : ℝ) : ℝ := R₀ * (1 - δ ^ 8)

/-- `S = √U`. -/
def resS (R₀ δ : ℝ) : ℝ := Real.sqrt (resU R₀ δ)

/-- The first cut `u = (s + (S - s)k)²`, `k = ∑_c κ_δ(x·c)`. -/
def resu (t : Finset V3) (R₀ δ s : ℝ) (x : V3) : ℝ := (s + (resS R₀ δ - s) * capk δ t x) ^ 2

/-- The bump heights `g_c = Q w_c/m_δ`. -/
def resg (Q : ℝ) (w : V3 → ℝ) (δ : ℝ) (c : V3) : ℝ := Q * w c / capM δ

/-- The charge `G = ∑_c g_c β_δ(x·c)`. -/
def resG (t : Finset V3) (w : V3 → ℝ) (Q δ : ℝ) : V3 → ℝ := capG δ t (resg Q w δ)

/-- The moments `⟨(s + (S - s)k)ⁿ⟩`. -/
def resM (t : Finset V3) (R₀ δ s : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (s + (resS R₀ δ - s) * capk δ t (nVec ω.1 ω.2)) ^ n ∂skyProb

/-- The Dirichlet energy `⟨|∇_S k|²⟩`. -/
def resEk (t : Finset V3) (δ : ℝ) : ℝ :=
  ∫ ω, tgrad (capk δ t) (nVec ω.1 ω.2) ⬝ᵥ tgrad (capk δ t) (nVec ω.1 ω.2) ∂skyProb

/-- `⟨G²⟩`. -/
def resG2 (t : Finset V3) (w : V3 → ℝ) (Q δ : ℝ) : ℝ :=
  ∫ ω, resG t w Q δ (nVec ω.1 ω.2) ^ 2 ∂skyProb

/-- The inner-cap charge coefficient `1/U - 1/R₀`. -/
def resC (R₀ δ : ℝ) : ℝ := 1 / resU R₀ δ - 1 / R₀

/-- **The mean doubled energy density as a function of the outer parameter `s`.** -/
def resΨ (ν R₀ Q : ℝ) (t : Finset V3) (w : V3 → ℝ) (δ s : ℝ) : ℝ :=
  resM t R₀ δ s 2 + ν * resM t R₀ δ s 6 + 4 * (resS R₀ δ - s) ^ 2 * resEk t δ +
    resC R₀ δ * resG2 t w Q δ

/-- The error bound
`(2R₀ + 6νR₀³)#t δ/2 + 4R₀ #t² Ek δ + 16 #t Q² δ⁶/R₀`. -/
def resBnd (ν Q R₀ : ℝ) (M : ℕ) (δ : ℝ) : ℝ :=
  (2 * R₀ + 6 * ν * R₀ ^ 3) * (M * (δ / 2)) + 4 * R₀ * (M * (M * capE δ)) +
    16 * M * Q ^ 2 * δ ^ 6 / R₀

variable {t : Finset V3} {w : V3 → ℝ} {ν Q R₀ δ s : ℝ}

/-- The binomial expansion of the moments, which are therefore polynomial in `s`. -/
lemma resM_eq (hk : Continuous (capk δ t)) (n : ℕ) :
    resM t R₀ δ s n = ∑ m ∈ Finset.range (n + 1), s ^ m * (resS R₀ δ - s) ^ (n - m) *
      (n.choose m) * ∫ ω, capk δ t (nVec ω.1 ω.2) ^ (n - m) ∂skyProb := by
  unfold resM
  have e : ∀ ω : ℝ × ℝ, (s + (resS R₀ δ - s) * capk δ t (nVec ω.1 ω.2)) ^ n =
      ∑ m ∈ Finset.range (n + 1), s ^ m * (resS R₀ δ - s) ^ (n - m) * (n.choose m) *
        capk δ t (nVec ω.1 ω.2) ^ (n - m) := fun ω => by
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ => by rw [mul_pow]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun m _ =>
    (integrable_comp (f := fun x => capk δ t x ^ (n - m)) (hk.pow _)).const_mul _]
  exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _

lemma continuous_resΨ (h0 : 0 < δ) (h1 : δ < 1) :
    Continuous (resΨ ν R₀ Q t w δ) := by
  have hk : Continuous (capk δ t) := (contDiff_capk (t := t) h0 h1 (n := 0)).continuous
  have hM : ∀ n, Continuous fun s => resM t R₀ δ s n := fun n => by
    simp_rw [resM_eq hk n]
    fun_prop
  unfold resΨ
  have := hM 2
  have := hM 6
  fun_prop

/-- Facts at a good scale `δ`. -/
structure Good (t : Finset V3) (R₀ δ : ℝ) : Prop where
  sep : Sep t δ
  hR : 0 < R₀
  h8 : δ ^ 8 ≤ 1 / 2

namespace Good

variable (G : Good t R₀ δ)
include G

lemma U_pos : 0 < resU R₀ δ := by
  unfold resU; have := G.h8; have := G.hR; nlinarith

lemma U_lt : resU R₀ δ < R₀ := by
  unfold resU; have := G.sep.pos; have := G.hR; have : 0 < δ ^ 8 := by positivity
  nlinarith

lemma S_pos : 0 < resS R₀ δ := Real.sqrt_pos.2 G.U_pos

lemma S_sq : resS R₀ δ ^ 2 = resU R₀ δ := Real.sq_sqrt G.U_pos.le

lemma C_nonneg : 0 ≤ resC R₀ δ := by
  unfold resC; rw [sub_nonneg]; exact one_div_le_one_div_of_le G.U_pos G.U_lt.le

lemma C_le : resC R₀ δ ≤ 2 * δ ^ 8 / R₀ := by
  have hR := G.hR
  have h8 := G.h8
  have hU := G.U_pos
  unfold resC resU at *
  have h1 : (0:ℝ) < 1 - δ ^ 8 := by linarith
  rw [div_sub_div _ _ (by positivity) hR.ne', div_le_div_iff₀ (by positivity) hR]
  have : 0 ≤ δ ^ 8 := by positivity
  nlinarith [mul_nonneg (mul_nonneg this hR.le) (show (0:ℝ) ≤ 1 - 2 * δ ^ 8 by linarith)]

end Good

/-- The pointwise form of the energy density of the construction. -/
lemma chDensity_eq (G : Good t R₀ δ) (hs : 0 < s) (hsS : s ≤ resS R₀ δ) (θ φ : ℝ) :
    chDensity ν R₀ (resu t R₀ δ s) (resG t w Q δ) θ φ =
      (s + (resS R₀ δ - s) * capk δ t (nVec θ φ)) ^ 2 +
        ν * (s + (resS R₀ δ - s) * capk δ t (nVec θ φ)) ^ 6 +
        4 * (resS R₀ δ - s) ^ 2 *
          (tgrad (capk δ t) (nVec θ φ) ⬝ᵥ tgrad (capk δ t) (nVec θ φ)) +
        resC R₀ δ * resG t w Q δ (nVec θ φ) ^ 2 - lapS (resu t R₀ δ s) θ φ := by
  have H := G.sep
  set x := nVec θ φ
  have hx : x ⬝ᵥ x = 1 := nVec_unit θ φ
  set d := resS R₀ δ - s
  set k := capk δ t x
  have hk0 : 0 ≤ k := capk_nonneg x
  have hk1 : k ≤ 1 := capk_le_one H hx
  have hd : 0 ≤ d := by simp only [d]; linarith
  have hpos : 0 < s + d * k := by nlinarith
  have hkd : Differentiable ℝ (capk δ t) :=
    (contDiff_capk (t := t) H.pos H.lt_one (n := 1)).differentiable (by norm_num)
  have hgrad : tgrad (resu t R₀ δ s) x = (2 * (s + d * k) * d) • tgrad (capk δ t) x := by
    rw [tgrad, show resu t R₀ δ s = fun y => (s + d * capk δ t y) ^ 2 from rfl,
      grad_affine_sq hkd s d x, tproj_smul]
    rfl
  have hu : resu t R₀ δ s x = (s + d * k) ^ 2 := rfl
  have hGterm : resG t w Q δ x ^ 2 * (1 / resu t R₀ δ s x - 1 / R₀) =
      resC R₀ δ * resG t w Q δ x ^ 2 := by
    by_cases hk : capk δ t x = 1
    · rw [hu, show k = 1 from hk, mul_one, show s + d = resS R₀ δ by simp only [d]; ring, G.S_sq,
        resC]
      ring
    · have hG0 : resG t w Q δ x = 0 := capG_eq_zero_of_ne hk H hx
      rw [hG0]; ring
  unfold chDensity
  rw [hGterm, hgrad, hu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- `⟨G⟩ = Q`. -/
lemma smean_resG (G : Good t R₀ δ) (hw1 : ∑ c ∈ t, w c = 1) :
    ∫ ω, resG t w Q δ (nVec ω.1 ω.2) ∂skyProb = Q := by
  have hm := capM_pos G.sep.pos G.sep.lt_one
  rw [resG, smean_capG G.sep]
  simp only [resg]
  rw [← Finset.sum_div, ← Finset.mul_sum, hw1]
  field_simp

/-! ## 3. The mean energy, the error bound and its limit -/

/-- The energy density without its Laplacian: `(s + dk)² + ν(s + dk)⁶ + 4d²|∇_S k|² + C G²`. -/
def resE0 (ν R₀ Q : ℝ) (t : Finset V3) (w : V3 → ℝ) (δ s θ φ : ℝ) : ℝ :=
  (s + (resS R₀ δ - s) * capk δ t (nVec θ φ)) ^ 2 +
    ν * (s + (resS R₀ δ - s) * capk δ t (nVec θ φ)) ^ 6 +
    4 * (resS R₀ δ - s) ^ 2 * (tgrad (capk δ t) (nVec θ φ) ⬝ᵥ tgrad (capk δ t) (nVec θ φ)) +
    resC R₀ δ * resG t w Q δ (nVec θ φ) ^ 2

lemma chDensity_eq' (G : Good t R₀ δ) (hs : 0 < s) (hsS : s ≤ resS R₀ δ) (θ φ : ℝ) :
    chDensity ν R₀ (resu t R₀ δ s) (resG t w Q δ) θ φ =
      resE0 ν R₀ Q t w δ s θ φ - lapS (resu t R₀ δ s) θ φ :=
  chDensity_eq G hs hsS θ φ

lemma contDiff_resu (h0 : 0 < δ) (h1 : δ < 1) {n : ℕ∞} : ContDiff ℝ n (resu t R₀ δ s) := by
  show ContDiff ℝ n fun x => (s + (resS R₀ δ - s) * capk δ t x) ^ 2
  exact (contDiff_const.add (contDiff_const.mul (contDiff_capk h0 h1))).pow 2

lemma continuous_resE0 (h0 : 0 < δ) (h1 : δ < 1) :
    Continuous fun ω : ℝ × ℝ => resE0 ν R₀ Q t w δ s ω.1 ω.2 := by
  have hk : ContDiff ℝ 1 (capk δ t) := contDiff_capk h0 h1
  have hkc := hk.continuous.comp continuous_nVec
  have hE := continuous_tgrad_sky hk
  have hG : Continuous (resG t w Q δ) := (contDiff_capG (t := t) (δ := δ) _ (n := 0)).continuous
  have hGc := hG.comp continuous_nVec
  unfold resE0
  have hEE : Continuous fun ω : ℝ × ℝ =>
      tgrad (capk δ t) (nVec ω.1 ω.2) ⬝ᵥ tgrad (capk δ t) (nVec ω.1 ω.2) := hE.dotProduct hE
  fun_prop

/-- **The mean of the energy density without its Laplacian is `Ψ(s)`.** -/
lemma mean_resE0 (h0 : 0 < δ) (h1 : δ < 1) :
    ∫ ω, resE0 ν R₀ Q t w δ s ω.1 ω.2 ∂skyProb = resΨ ν R₀ Q t w δ s := by
  have hk : ContDiff ℝ 1 (capk δ t) := contDiff_capk h0 h1
  have hkc : Continuous (capk δ t) := hk.continuous
  have hE := continuous_tgrad_sky hk
  have hG : Continuous (resG t w Q δ) := (contDiff_capG (t := t) (δ := δ) _ (n := 0)).continuous
  have iA : Integrable (fun ω : ℝ × ℝ => (s + (resS R₀ δ - s) * capk δ t (nVec ω.1 ω.2)) ^ 2)
      skyProb := integrable_comp (f := fun x => (s + (resS R₀ δ - s) * capk δ t x) ^ 2)
        (by fun_prop)
  have iB : Integrable (fun ω : ℝ × ℝ => (s + (resS R₀ δ - s) * capk δ t (nVec ω.1 ω.2)) ^ 6)
      skyProb := integrable_comp (f := fun x => (s + (resS R₀ δ - s) * capk δ t x) ^ 6)
        (by fun_prop)
  have iE : Integrable (fun ω : ℝ × ℝ =>
      tgrad (capk δ t) (nVec ω.1 ω.2) ⬝ᵥ tgrad (capk δ t) (nVec ω.1 ω.2)) skyProb :=
    int_cont (hE.dotProduct hE)
  have iG : Integrable (fun ω : ℝ × ℝ => resG t w Q δ (nVec ω.1 ω.2) ^ 2) skyProb :=
    integrable_comp (f := fun x => resG t w Q δ x ^ 2) (hG.pow 2)
  unfold resE0
  rw [integral_add (((iA.fun_add (iB.const_mul ν))).fun_add (iE.const_mul _)) (iG.const_mul _),
    integral_add (iA.fun_add (iB.const_mul ν)) (iE.const_mul _), integral_add iA (iB.const_mul ν),
    integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-- **The mean doubled energy density is `Ψ(s)`** (`⟨Δ_S u⟩ = 0`). -/
lemma mean_chDensity (G : Good t R₀ δ) (hs : 0 < s) (hsS : s ≤ resS R₀ δ) :
    ∫ ω, chDensity ν R₀ (resu t R₀ δ s) (resG t w Q δ) ω.1 ω.2 ∂skyProb =
      resΨ ν R₀ Q t w δ s := by
  have h0 := G.sep.pos
  have h1 := G.sep.lt_one
  have hu : ContDiff ℝ 2 (resu t R₀ δ s) := contDiff_resu h0 h1
  simp_rw [chDensity_eq' G hs hsS]
  rw [integral_sub (int_cont (continuous_resE0 h0 h1)) (int_cont (continuous_lapS hu)),
    mean_resE0 h0 h1, mean_lapS hu, sub_zero]

lemma mean_capk_bounds (G : Good t R₀ δ) :
    0 ≤ ∫ ω, capk δ t (nVec ω.1 ω.2) ∂skyProb ∧
      ∫ ω, capk δ t (nVec ω.1 ω.2) ∂skyProb ≤ t.card * (δ / 2) :=
  ⟨integral_nonneg fun _ => capk_nonneg _, smean_capk_le G.sep⟩

lemma resM_sub (G : Good t R₀ δ) (hs : 0 ≤ s) (hsS : s ≤ resS R₀ δ) (n : ℕ) :
    0 ≤ resM t R₀ δ s (n + 1) - s ^ (n + 1) ∧
      resM t R₀ δ s (n + 1) - s ^ (n + 1) ≤
        (n + 1) * resS R₀ δ ^ (n + 1) * ∫ ω, capk δ t (nVec ω.1 ω.2) ∂skyProb := by
  have H := G.sep
  have hk : Continuous (capk δ t) := (contDiff_capk (t := t) H.pos H.lt_one (n := 0)).continuous
  set d := resS R₀ δ - s
  have hd : 0 ≤ d := by simp only [d]; linarith
  have hint : Integrable (fun ω : ℝ × ℝ =>
      (s + d * capk δ t (nVec ω.1 ω.2)) ^ (n + 1) - s ^ (n + 1)) skyProb :=
    integrable_comp (f := fun x => (s + d * capk δ t x) ^ (n + 1) - s ^ (n + 1)) (by fun_prop)
  have e : resM t R₀ δ s (n + 1) - s ^ (n + 1) =
      ∫ ω, ((s + d * capk δ t (nVec ω.1 ω.2)) ^ (n + 1) - s ^ (n + 1)) ∂skyProb := by
    rw [integral_sub (integrable_comp (f := fun x => (s + d * capk δ t x) ^ (n + 1))
      (by fun_prop)) (integrable_const _), integral_const_sky]
    rfl
  have hpt : ∀ ω : ℝ × ℝ, 0 ≤ (s + d * capk δ t (nVec ω.1 ω.2)) ^ (n + 1) - s ^ (n + 1) ∧
      (s + d * capk δ t (nVec ω.1 ω.2)) ^ (n + 1) - s ^ (n + 1) ≤
        (n + 1) * resS R₀ δ ^ (n + 1) * capk δ t (nVec ω.1 ω.2) := fun ω =>
    affine_pow_sub hs hd (capk_nonneg _) (capk_le_one H (nVec_unit _ _)) (by simp only [d]; ring) n
  refine ⟨by rw [e]; exact integral_nonneg fun ω => (hpt ω).1, ?_⟩
  rw [e, ← integral_const_mul]
  exact integral_mono hint ((integrable_comp hk).const_mul _) fun ω => (hpt ω).2

lemma sum_sq_le_one (hw0 : ∀ c ∈ t, 0 ≤ w c) (hw1 : ∑ c ∈ t, w c = 1) :
    ∑ c ∈ t, w c ^ 2 ≤ 1 := by
  rw [← hw1]
  refine Finset.sum_le_sum fun c hc => ?_
  have h1 : w c ≤ 1 := hw1 ▸ Finset.single_le_sum hw0 hc
  nlinarith [hw0 c hc]

lemma resG2_bounds (G : Good t R₀ δ) (hw0 : ∀ c ∈ t, 0 ≤ w c) (hw1 : ∑ c ∈ t, w c = 1) :
    0 ≤ resG2 t w Q δ ∧ resG2 t w Q δ ≤ t.card * (8 * Q ^ 2 / δ ^ 2) := by
  have h0 := G.sep.pos
  have hm := capM_pos h0 G.sep.lt_one
  have hm8 := capM_ge h0 G.sep.lt_one
  refine ⟨integral_nonneg fun _ => sq_nonneg _, (smean_capG_sq_le G.sep _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have e : (∑ c ∈ t, resg Q w δ c ^ 2) * capM δ = Q ^ 2 * (∑ c ∈ t, w c ^ 2) / capM δ := by
    simp only [resg, div_pow, mul_pow]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    field_simp
  rw [e]
  have hs := sum_sq_le_one hw0 hw1
  have hs0 : 0 ≤ ∑ c ∈ t, w c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  calc Q ^ 2 * (∑ c ∈ t, w c ^ 2) / capM δ ≤ Q ^ 2 / capM δ := by
        apply div_le_div_of_nonneg_right _ hm.le
        nlinarith [sq_nonneg Q]
    _ ≤ Q ^ 2 / (δ ^ 2 / 8) := div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity) hm8
    _ = 8 * Q ^ 2 / δ ^ 2 := by field_simp

lemma resEk_bounds (G : Good t R₀ δ) :
    0 ≤ resEk t δ ∧ resEk t δ ≤ t.card * (t.card * capE δ) :=
  ⟨integral_nonneg fun _ => CapFamily.dot_self_nonneg' _, smean_tgrad_capk_le G.sep⟩

/-- **The uniform error bound**: `0 ≤ Ψ(s) - (s² + νs⁶) ≤ Bnd(δ)` for `0 ≤ s ≤ S`. -/
lemma resΨ_err (G : Good t R₀ δ) (hν : 0 ≤ ν) (hw0 : ∀ c ∈ t, 0 ≤ w c)
    (hw1 : ∑ c ∈ t, w c = 1) (hs : 0 ≤ s) (hsS : s ≤ resS R₀ δ) :
    0 ≤ resΨ ν R₀ Q t w δ s - (s ^ 2 + ν * s ^ 6) ∧
      resΨ ν R₀ Q t w δ s - (s ^ 2 + ν * s ^ 6) ≤ resBnd ν Q R₀ t.card δ := by
  have hR := G.hR
  obtain ⟨m2a, m2b⟩ := resM_sub G hs hsS 1
  obtain ⟨m6a, m6b⟩ := resM_sub G hs hsS 5
  obtain ⟨ka, kb⟩ := mean_capk_bounds G
  obtain ⟨ea, eb⟩ := resEk_bounds G
  obtain ⟨ga, gb⟩ := resG2_bounds (Q := Q) G hw0 hw1
  have hC0 := G.C_nonneg
  have hC1 := G.C_le
  have hS0 := G.S_pos
  have hS2 := G.S_sq
  have hU := G.U_lt
  have hU0 := G.U_pos
  set S := resS R₀ δ
  set d := S - s
  have hd : 0 ≤ d := by simp only [d]; linarith
  have hdS : d ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hd (by simp only [d]; linarith) 2
  have e : resΨ ν R₀ Q t w δ s - (s ^ 2 + ν * s ^ 6) =
      (resM t R₀ δ s 2 - s ^ 2) + ν * (resM t R₀ δ s 6 - s ^ 6) + 4 * d ^ 2 * resEk t δ +
        resC R₀ δ * resG2 t w Q δ := by unfold resΨ; ring
  rw [e]
  norm_num at m2a m2b m6a m6b
  refine ⟨by positivity, ?_⟩
  set κm := ∫ ω, capk δ t (nVec ω.1 ω.2) ∂skyProb
  have hS6 : S ^ 6 ≤ R₀ ^ 3 := by
    rw [show S ^ 6 = (S ^ 2) ^ 3 by ring, hS2]
    exact pow_le_pow_left₀ hU0.le hU.le 3
  have t1 : resM t R₀ δ s 2 - s ^ 2 ≤ 2 * R₀ * (t.card * (δ / 2)) := by
    calc _ ≤ 2 * S ^ 2 * κm := by linarith
      _ ≤ 2 * R₀ * (t.card * (δ / 2)) := by rw [hS2]; nlinarith
  have t2 : ν * (resM t R₀ δ s 6 - s ^ 6) ≤ ν * (6 * R₀ ^ 3 * (t.card * (δ / 2))) := by
    refine mul_le_mul_of_nonneg_left ?_ hν
    calc _ ≤ 6 * S ^ 6 * κm := by linarith
      _ ≤ 6 * R₀ ^ 3 * (t.card * (δ / 2)) := by
          apply mul_le_mul (by linarith) kb ka (by positivity)
  have t3 : 4 * d ^ 2 * resEk t δ ≤ 4 * R₀ * (t.card * (t.card * capE δ)) := by
    have : d ^ 2 ≤ R₀ := by rw [← hS2] at hU; linarith
    apply mul_le_mul (by linarith) eb ea (by positivity)
  have t4 : resC R₀ δ * resG2 t w Q δ ≤ 16 * t.card * Q ^ 2 * δ ^ 6 / R₀ := by
    have h0 := G.sep.pos
    calc _ ≤ 2 * δ ^ 8 / R₀ * (t.card * (8 * Q ^ 2 / δ ^ 2)) :=
          mul_le_mul hC1 gb ga (by positivity)
      _ = 16 * t.card * Q ^ 2 * δ ^ 6 / R₀ := by field_simp; ring
  unfold resBnd
  nlinarith

lemma tendsto_capE : Tendsto capE (𝓝[>] 0) (𝓝 0) := by
  have h := NullPenrose.ChargedPenrose.tendsto_log_cutoff_energy
  have h2 : Tendsto (fun δ : ℝ => 2 * capB ^ 2 * Real.log 3 * (1 / -Real.log δ) ^ 2 +
      4 * capB ^ 2 * (1 / -Real.log δ)) (𝓝[>] 0)
      (𝓝 (2 * capB ^ 2 * Real.log 3 * 0 ^ 2 + 4 * capB ^ 2 * 0)) :=
    ((h.pow 2).const_mul _).add (h.const_mul _)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ
  have hL := capL_pos hδ.1 hδ.2
  unfold capE capL at *
  field_simp
  ring

lemma tendsto_resBnd (M : ℕ) : Tendsto (resBnd ν Q R₀ M) (𝓝[>] 0) (𝓝 0) := by
  have t1 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := ((((t1.div_const 2).const_mul (M : ℝ)).const_mul (2 * R₀ + 6 * ν * R₀ ^ 3)).add
    (((tendsto_capE.const_mul (M : ℝ)).const_mul (M : ℝ)).const_mul (4 * R₀))).add
    (((t1.pow 6).const_mul (16 * M * Q ^ 2)).div_const R₀)
  simp only [zero_div, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h
  refine h.congr fun δ => ?_
  unfold resBnd; ring

/-! ## 4. Moments -/

lemma tgrad_resu (h0 : 0 < δ) (h1 : δ < 1) (x : V3) :
    tgrad (resu t R₀ δ s) x = (2 * (s + (resS R₀ δ - s) * capk δ t x) * (resS R₀ δ - s)) •
      tgrad (capk δ t) x := by
  have hkd : Differentiable ℝ (capk δ t) :=
    (contDiff_capk (t := t) h0 h1 (n := 1)).differentiable (by norm_num)
  rw [tgrad, show resu t R₀ δ s = fun y => (s + (resS R₀ δ - s) * capk δ t y) ^ 2 from rfl,
    grad_affine_sq hkd s _ x, tproj_smul]
  rfl

/-- `|∇_S u|² ≤ 4R₀²|∇_S k|²`. -/
lemma tgrad_resu_sq_le (G : Good t R₀ δ) (hs : 0 ≤ s) (hsS : s ≤ resS R₀ δ) (θ φ : ℝ) :
    tgrad (resu t R₀ δ s) (nVec θ φ) ⬝ᵥ tgrad (resu t R₀ δ s) (nVec θ φ) ≤
      4 * R₀ ^ 2 * (tgrad (capk δ t) (nVec θ φ) ⬝ᵥ tgrad (capk δ t) (nVec θ φ)) := by
  have H := G.sep
  rw [tgrad_resu H.pos H.lt_one, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (CapFamily.dot_self_nonneg' _)
  have hk0 := capk_nonneg (δ := δ) (t := t) (nVec θ φ)
  have hk1 := capk_le_one H (nVec_unit θ φ)
  set S := resS R₀ δ
  set k := capk δ t (nVec θ φ)
  have hd : 0 ≤ S - s := by linarith
  have ha : 0 ≤ s + (S - s) * k := by positivity
  have hb : s + (S - s) * k ≤ S := by nlinarith
  have hS4 : S ^ 4 ≤ R₀ ^ 2 := by
    rw [show S ^ 4 = (S ^ 2) ^ 2 by ring, G.S_sq]
    exact pow_le_pow_left₀ G.U_pos.le G.U_lt.le 2
  have h1 : (s + (S - s) * k) * (S - s) ≤ S * S := mul_le_mul hb (by linarith) hd G.S_pos.le
  have h2 : 0 ≤ (s + (S - s) * k) * (S - s) := mul_nonneg ha hd
  have h3 : ((s + (S - s) * k) * (S - s)) ^ 2 ≤ (S * S) ^ 2 := pow_le_pow_left₀ h2 h1 2
  nlinarith

lemma resE0_sub_nonneg (G : Good t R₀ δ) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hsS : s ≤ resS R₀ δ)
    (θ φ : ℝ) : 0 ≤ resE0 ν R₀ Q t w δ s θ φ - (s ^ 2 + ν * s ^ 6) := by
  have H := G.sep
  have hk0 := capk_nonneg (δ := δ) (t := t) (nVec θ φ)
  have hk1 := capk_le_one H (nVec_unit θ φ)
  have hd : 0 ≤ resS R₀ δ - s := by linarith
  have a2 := (affine_pow_sub hs hd hk0 hk1 (S := resS R₀ δ) (by ring) 1).1
  have a6 := (affine_pow_sub hs hd hk0 hk1 (S := resS R₀ δ) (by ring) 5).1
  have hE := CapFamily.dot_self_nonneg' (tgrad (capk δ t) (nVec θ φ))
  have hC := G.C_nonneg
  unfold resE0
  norm_num at a2 a6
  have : 0 ≤ ν * ((s + (resS R₀ δ - s) * capk δ t (nVec θ φ)) ^ 6 - s ^ 6) :=
    mul_nonneg hν (by linarith)
  nlinarith [sq_nonneg (resG t w Q δ (nVec θ φ)), sq_nonneg (resS R₀ δ - s),
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg (resS R₀ δ - s))) hE,
    mul_nonneg hC (sq_nonneg (resG t w Q δ (nVec θ φ)))]

/-- **The moment estimate**: for a `C¹` test function `f` with `|f| ≤ B` on the sky,
`|⟨chDensity f⟩ - X⟨f⟩| ≤ 2B Bnd(δ) + (⟨|∇_S f|²⟩ 4R₀² #t² Ek δ)^{1/2}` when `Ψ(s) = X`. -/
lemma moment_err (G : Good t R₀ δ) (hν : 0 ≤ ν) (hw0 : ∀ c ∈ t, 0 ≤ w c)
    (hw1 : ∑ c ∈ t, w c = 1) (hs : 0 < s) (hsS : s ≤ resS R₀ δ) {X : ℝ}
    (hΨ : resΨ ν R₀ Q t w δ s = X) {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ θ φ, |f (nVec θ φ)| ≤ B) :
    |∫ ω, chDensity ν R₀ (resu t R₀ δ s) (resG t w Q δ) ω.1 ω.2 * f (nVec ω.1 ω.2) ∂skyProb -
        X * smean f| ≤
      2 * B * resBnd ν Q R₀ t.card δ +
        Real.sqrt ((∫ ω, tgrad f (nVec ω.1 ω.2) ⬝ᵥ tgrad f (nVec ω.1 ω.2) ∂skyProb) *
          (4 * R₀ ^ 2 * (t.card * (t.card * capE δ)))) := by
  have h0 := G.sep.pos
  have h1 := G.sep.lt_one
  have hu2 : ContDiff ℝ 2 (resu t R₀ δ s) := contDiff_resu h0 h1
  have hfs : Continuous fun ω : ℝ × ℝ => f (nVec ω.1 ω.2) := hf.continuous.comp continuous_nVec
  have hn : Continuous fun ω : ℝ × ℝ => nVec ω.1 ω.2 := continuous_nVec
  have hfc : Continuous f := hf.continuous
  have hE0 := continuous_resE0 (ν := ν) (R₀ := R₀) (Q := Q) (t := t) (w := w) (s := s) h0 h1
  have hL : Continuous fun ω : ℝ × ℝ => lapS (resu t R₀ δ s) ω.1 ω.2 := continuous_lapS hu2
  have htf := continuous_tgrad_sky hf
  have htu := continuous_tgrad_sky (hu2.of_le (by norm_num))
  have htk := continuous_tgrad_sky (contDiff_capk (t := t) h0 h1 (n := 1))
  obtain ⟨hΔ0, hΔ1⟩ := resΨ_err (Q := Q) G hν hw0 hw1 hs.le hsS
  set Δ := resΨ ν R₀ Q t w δ s - (s ^ 2 + ν * s ^ 6)
  -- the decomposition
  have I1 : Integrable (fun ω : ℝ × ℝ =>
      (resE0 ν R₀ Q t w δ s ω.1 ω.2 - X) * f (nVec ω.1 ω.2)) skyProb := int_cont (by fun_prop)
  have I2 : Integrable (fun ω : ℝ × ℝ => X * f (nVec ω.1 ω.2)) skyProb := int_cont (by fun_prop)
  have I3 : Integrable (fun ω : ℝ × ℝ =>
      f (nVec ω.1 ω.2) * lapS (resu t R₀ δ s) ω.1 ω.2) skyProb := int_cont (by fun_prop)
  have e1 : ∫ ω, chDensity ν R₀ (resu t R₀ δ s) (resG t w Q δ) ω.1 ω.2 * f (nVec ω.1 ω.2)
        ∂skyProb - X * smean f =
      (∫ ω, (resE0 ν R₀ Q t w δ s ω.1 ω.2 - X) * f (nVec ω.1 ω.2) ∂skyProb) +
        ∫ ω, tgrad f (nVec ω.1 ω.2) ⬝ᵥ tgrad (resu t R₀ δ s) (nVec ω.1 ω.2) ∂skyProb := by
    have e : ∀ ω : ℝ × ℝ,
        chDensity ν R₀ (resu t R₀ δ s) (resG t w Q δ) ω.1 ω.2 * f (nVec ω.1 ω.2) =
          (resE0 ν R₀ Q t w δ s ω.1 ω.2 - X) * f (nVec ω.1 ω.2) + X * f (nVec ω.1 ω.2) -
            f (nVec ω.1 ω.2) * lapS (resu t R₀ δ s) ω.1 ω.2 := fun ω => by
      rw [chDensity_eq' G hs hsS]; ring
    simp_rw [e]
    rw [integral_sub (I1.fun_add I2) I3, integral_add I1 I2, integral_const_mul,
      sky_ibp hf hu2, smean]
    ring
  -- the bulk term
  have b1 : |∫ ω, (resE0 ν R₀ Q t w δ s ω.1 ω.2 - X) * f (nVec ω.1 ω.2) ∂skyProb| ≤
      2 * B * resBnd ν Q R₀ t.card δ := by
    have hcX : |s ^ 2 + ν * s ^ 6 - X| = Δ := by
      rw [← hΨ, abs_sub_comm]; exact abs_of_nonneg hΔ0
    have hpt : ∀ ω : ℝ × ℝ, ‖(resE0 ν R₀ Q t w δ s ω.1 ω.2 - X) * f (nVec ω.1 ω.2)‖ ≤
        B * ((resE0 ν R₀ Q t w δ s ω.1 ω.2 - (s ^ 2 + ν * s ^ 6)) + Δ) := by
      intro ω
      have hA := resE0_sub_nonneg (Q := Q) (w := w) G hν hs.le hsS ω.1 ω.2
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul (hB ω.1 ω.2) ?_ (abs_nonneg _) hB0
      have hc : resE0 ν R₀ Q t w δ s ω.1 ω.2 - X =
          (resE0 ν R₀ Q t w δ s ω.1 ω.2 - (s ^ 2 + ν * s ^ 6)) + (s ^ 2 + ν * s ^ 6 - X) := by
        ring
      rw [hc]
      calc _ ≤ |resE0 ν R₀ Q t w δ s ω.1 ω.2 - (s ^ 2 + ν * s ^ 6)| +
            |s ^ 2 + ν * s ^ 6 - X| := abs_add_le _ _
        _ = _ := by rw [abs_of_nonneg hA, hcX]
    have IA : Integrable (fun ω : ℝ × ℝ =>
        resE0 ν R₀ Q t w δ s ω.1 ω.2 - (s ^ 2 + ν * s ^ 6)) skyProb := int_cont (by fun_prop)
    have hIA : ∫ ω, (resE0 ν R₀ Q t w δ s ω.1 ω.2 - (s ^ 2 + ν * s ^ 6)) ∂skyProb = Δ := by
      rw [integral_sub (int_cont hE0) (integrable_const _), integral_const_sky,
        mean_resE0 h0 h1]
    have hI := norm_integral_le_of_norm_le ((IA.fun_add (integrable_const Δ)).const_mul B)
      (Eventually.of_forall hpt)
    rw [integral_const_mul, integral_add IA (integrable_const _), integral_const_sky, hIA,
      Real.norm_eq_abs] at hI
    calc _ ≤ B * (Δ + Δ) := hI
      _ ≤ 2 * B * resBnd ν Q R₀ t.card δ := by nlinarith
  -- the Laplacian term, by Cauchy–Schwarz
  have b2 : |∫ ω, tgrad f (nVec ω.1 ω.2) ⬝ᵥ tgrad (resu t R₀ δ s) (nVec ω.1 ω.2) ∂skyProb| ≤
      Real.sqrt ((∫ ω, tgrad f (nVec ω.1 ω.2) ⬝ᵥ tgrad f (nVec ω.1 ω.2) ∂skyProb) *
        (4 * R₀ ^ 2 * (t.card * (t.card * capE δ)))) := by
    have hcs := integral_dot_sq_le htf htu
    have hgu : ∫ ω, tgrad (resu t R₀ δ s) (nVec ω.1 ω.2) ⬝ᵥ tgrad (resu t R₀ δ s) (nVec ω.1 ω.2)
        ∂skyProb ≤ 4 * R₀ ^ 2 * (t.card * (t.card * capE δ)) := by
      calc _ ≤ ∫ ω, 4 * R₀ ^ 2 * (tgrad (capk δ t) (nVec ω.1 ω.2) ⬝ᵥ
            tgrad (capk δ t) (nVec ω.1 ω.2)) ∂skyProb :=
            integral_mono (int_cont (htu.dotProduct htu))
              ((int_cont (htk.dotProduct htk)).const_mul _)
              fun ω => tgrad_resu_sq_le G hs.le hsS ω.1 ω.2
        _ = 4 * R₀ ^ 2 * resEk t δ := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (resEk_bounds G).2 (by positivity)
    refine Real.abs_le_sqrt (hcs.trans ?_)
    exact mul_le_mul_of_nonneg_left hgu
      (integral_nonneg fun _ => CapFamily.dot_self_nonneg' _)
  rw [e1]
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

/-- The charge moments as weighted bump averages. -/
lemma smean_resG_mul (f : V3 → ℝ) (hf : Continuous f) :
    smean (fun x => resG t w Q δ x * f x) =
      ∑ c ∈ t, Q * w c * ((∫ ω, capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * f (nVec ω.1 ω.2) ∂skyProb) /
        capM δ) := by
  unfold smean resG capG
  simp_rw [Finset.sum_mul]
  have hterm : ∀ c ∈ t, Integrable (fun ω : ℝ × ℝ =>
      resg Q w δ c * capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * f (nVec ω.1 ω.2)) skyProb := fun c _ =>
    integrable_comp (f := fun x => resg Q w δ c * capβ δ (x ⬝ᵥ c) * f x)
      ((continuous_const.mul (continuous_capβ.comp (continuous_dotc c))).mul hf)
  rw [integral_finsetSum _ hterm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [mul_assoc (resg Q w δ c)]
  rw [integral_const_mul, resg]
  ring

/-! ## 5. `prop:chresolution` for every finite set of test functions -/

/-- Calibrate a prescribed positive quadrature to the exact mean reading. -/
theorem calibrate_quadrature {ν Q a₀ R₀ : ℝ} (hν : 0 ≤ ν) (hQ : 0 < Q) (hQa : Q < a₀)
    (haR : a₀ < R₀) {K : ℕ} (φ : Fin K → V3 → ℝ) (hφ : ∀ k, ContDiff ℝ 1 (φ k))
    (hunit : ∀ c ∈ t, c ⬝ᵥ c = 1) (hw0 : ∀ c ∈ t, 0 ≤ w c)
    (hw1 : ∑ c ∈ t, w c = 1) (hquad : ∀ k, ∑ c ∈ t, w c * φ k c = smean (φ k)) :
    ∃ aplus ∈ Ioo a₀ R₀,
      aplus + ν * aplus ^ 3 = a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R₀) ∧
      ∃ u G : ℝ → V3 → ℝ,
        (∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ s, Good t R₀ δ ∧ 0 < s ∧ s ≤ resS R₀ δ ∧
          u δ = resu t R₀ δ s ∧ G δ = resG t w Q δ) ∧
        (∀ᶠ δ in 𝓝[>] (0:ℝ),
          ContDiff ℝ (⊤ : ℕ∞) (u δ) ∧ ContDiff ℝ (⊤ : ℕ∞) (G δ) ∧
          Continuous (fun ω : ℝ × ℝ => chDensity ν R₀ (u δ) (G δ) ω.1 ω.2) ∧
          (∀ x : V3, x ⬝ᵥ x = 1 → 0 < u δ x ∧ u δ x < R₀ ∧ 0 ≤ G δ x ∧
            (G δ x ≠ 0 → u δ x = R₀ * (1 - δ ^ 8))) ∧
          smean (G δ) = Q ∧
          ∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 ∂skyProb = aplus + ν * aplus ^ 3) ∧
        (∀ k, Tendsto (fun δ => smean fun x => G δ x * φ k x) (𝓝[>] 0)
          (𝓝 (Q * smean (φ k)))) ∧
        (∀ k, Tendsto (fun δ => ∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 *
          φ k (nVec ω.1 ω.2) ∂skyProb) (𝓝[>] 0) (𝓝 ((aplus + ν * aplus ^ 3) * smean (φ k)))) ∧
        Tendsto (fun δ => Real.sqrt (smean fun x => u δ x ^ 2)) (𝓝[>] 0) (𝓝 aplus) := by
  obtain ⟨xa, ⟨hx, hxeq⟩, -⟩ := NullPenrose.ChargedPenrose.exists_unique_aplus hν hQ hQa haR
  refine ⟨xa, hx, hxeq, ?_⟩
  have ha0 : 0 < a₀ := hQ.trans hQa
  have hR : 0 < R₀ := ha0.trans haR
  have hxa0 : 0 < xa := ha0.trans hx.1
  set X := xa + ν * xa ^ 3 with hXdef
  have hX : 0 < X := by positivity
  have hXR : X < R₀ + ν * R₀ ^ 3 := by
    have h3 : xa ^ 3 < R₀ ^ 3 := pow_lt_pow_left₀ hx.2 hxa0.le (by norm_num)
    have := mul_le_mul_of_nonneg_left h3.le hν
    linarith [hx.2]
  obtain ⟨D, hD, hsepD⟩ := exists_sep t
  -- good scales
  have hev1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), Good t R₀ δ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min (D / 8) (1 / 2) by positivity)] with δ hδ
    have h0 : 0 < δ := hδ.1
    have hD8 : δ < D / 8 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have h2 : δ < 1 / 2 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    refine ⟨⟨hunit, h0, by linarith, fun c hc c' hc' hne => ?_⟩, hR, ?_⟩
    · have := hsepD c hc c' hc' hne; linarith
    · have := pow_le_pow_left₀ h0.le h2.le 8
      norm_num at this ⊢
      linarith
  have hev2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), resBnd ν Q R₀ t.card δ < X :=
    (tendsto_resBnd t.card).eventually_lt_const hX
  have hev3 : ∀ᶠ δ in 𝓝[>] (0:ℝ), X < resU R₀ δ + ν * resU R₀ δ ^ 3 := by
    have hc : Continuous fun δ : ℝ => resU R₀ δ + ν * resU R₀ δ ^ 3 := by unfold resU; fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have h00 : resU R₀ 0 + ν * resU R₀ 0 ^ 3 = R₀ + ν * R₀ ^ 3 := by simp [resU]
    rw [h00] at h
    exact h.eventually_const_lt hXR
  have hev := hev1.and (hev2.and hev3)
  -- the outer value by the intermediate value theorem
  have hex : ∀ δ : ℝ, ∃ s : ℝ, (Good t R₀ δ ∧ resBnd ν Q R₀ t.card δ < X ∧
      X < resU R₀ δ + ν * resU R₀ δ ^ 3) → s ∈ Ioc 0 (resS R₀ δ) ∧ resΨ ν R₀ Q t w δ s = X := by
    intro δ
    by_cases hg : Good t R₀ δ ∧ resBnd ν Q R₀ t.card δ < X ∧ X < resU R₀ δ + ν * resU R₀ δ ^ 3
    · obtain ⟨G, hb, hU⟩ := hg
      have hS0 := G.S_pos
      have hcont := (continuous_resΨ (ν := ν) (R₀ := R₀) (Q := Q) (t := t) (w := w)
        G.sep.pos G.sep.lt_one).continuousOn (s := Icc 0 (resS R₀ δ))
      have h0 : resΨ ν R₀ Q t w δ 0 < X := by
        have := (resΨ_err (Q := Q) G hν hw0 hw1 le_rfl hS0.le).2
        norm_num at this
        linarith
      have hS : X ≤ resΨ ν R₀ Q t w δ (resS R₀ δ) := by
        have := (resΨ_err (Q := Q) G hν hw0 hw1 hS0.le le_rfl).1
        have hS2 := G.S_sq
        have h6 : resS R₀ δ ^ 6 = resU R₀ δ ^ 3 := by
          rw [show resS R₀ δ ^ 6 = (resS R₀ δ ^ 2) ^ 3 by ring, hS2]
        rw [hS2, h6] at this
        linarith
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Ioc hS0.le hcont ⟨h0, hS⟩
      exact ⟨s, fun _ => ⟨hs, hseq⟩⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose sδ hsδ using hex
  refine ⟨fun δ => resu t R₀ δ (sδ δ), fun δ => resG t w Q δ, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hev] with δ hg
    obtain ⟨hs, -⟩ := hsδ δ hg
    exact ⟨sδ δ, hg.1, hs.1, hs.2, rfl, rfl⟩
  · -- the construction at a good scale
    filter_upwards [hev] with δ hg
    obtain ⟨hs, hseq⟩ := hsδ δ hg
    obtain ⟨G, -, -⟩ := hg
    have H := G.sep
    have hcont : Continuous fun ω : ℝ × ℝ =>
        chDensity ν R₀ (resu t R₀ δ (sδ δ)) (resG t w Q δ) ω.1 ω.2 := by
      have e : (fun ω : ℝ × ℝ => chDensity ν R₀ (resu t R₀ δ (sδ δ)) (resG t w Q δ) ω.1 ω.2) =
          fun ω => resE0 ν R₀ Q t w δ (sδ δ) ω.1 ω.2 - lapS (resu t R₀ δ (sδ δ)) ω.1 ω.2 :=
        funext fun ω => chDensity_eq' G hs.1 hs.2 ω.1 ω.2
      have h1 := continuous_resE0 (ν := ν) (R₀ := R₀) (Q := Q) (t := t) (w := w) (s := sδ δ)
        H.pos H.lt_one
      have h2 : Continuous fun ω : ℝ × ℝ => lapS (resu t R₀ δ (sδ δ)) ω.1 ω.2 :=
        continuous_lapS (contDiff_resu H.pos H.lt_one)
      rw [e]; fun_prop
    refine ⟨contDiff_resu H.pos H.lt_one, contDiff_capG _, hcont, fun x hx => ?_,
      smean_resG G hw1, by rw [mean_chDensity G hs.1 hs.2, hseq]⟩
    have hk0 := capk_nonneg (δ := δ) (t := t) x
    have hk1 := capk_le_one H hx
    have hd : 0 ≤ resS R₀ δ - sδ δ := by linarith [hs.2]
    have hpos : 0 < sδ δ + (resS R₀ δ - sδ δ) * capk δ t x := by nlinarith [hs.1]
    have hle : sδ δ + (resS R₀ δ - sδ δ) * capk δ t x ≤ resS R₀ δ := by nlinarith
    have hu : resu t R₀ δ (sδ δ) x = (sδ δ + (resS R₀ δ - sδ δ) * capk δ t x) ^ 2 := rfl
    refine ⟨by rw [hu]; positivity, ?_, capG_nonneg (fun c hc => ?_) x, fun hG => ?_⟩
    · rw [hu]
      calc _ ≤ resS R₀ δ ^ 2 := pow_le_pow_left₀ hpos.le hle 2
        _ = resU R₀ δ := G.S_sq
        _ < R₀ := G.U_lt
    · have hm := capM_pos H.pos H.lt_one
      have := hw0 c hc
      unfold resg; positivity
    · have hk : capk δ t x = 1 := by
        by_contra hk; exact hG (capG_eq_zero_of_ne hk H hx)
      rw [hu, hk, mul_one, show sδ δ + (resS R₀ δ - sδ δ) = resS R₀ δ by ring, G.S_sq]
      rfl
  · -- the charge moments
    intro k
    have hlim : Tendsto (fun δ => ∑ c ∈ t, Q * w c * ((∫ ω, capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) *
        φ k (nVec ω.1 ω.2) ∂skyProb) / capM δ)) (𝓝[>] 0) (𝓝 (∑ c ∈ t, Q * w c * φ k c)) :=
      tendsto_finsetSum _ fun c hc =>
        (tendsto_bump_moment (hunit c hc) (hφ k).continuous).const_mul _
    have e : ∑ c ∈ t, Q * w c * φ k c = Q * smean (φ k) := by
      rw [← hquad k, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [e] at hlim
    refine hlim.congr' (Eventually.of_forall fun δ => ?_)
    exact (smean_resG_mul (φ k) (hφ k).continuous).symm
  · -- the energy moments
    intro k
    obtain ⟨B, hB0, hB⟩ := exists_bound_sky (hφ k).continuous
    set A := ∫ ω, tgrad (φ k) (nVec ω.1 ω.2) ⬝ᵥ tgrad (φ k) (nVec ω.1 ω.2) ∂skyProb
    have hlim : Tendsto (fun δ => 2 * B * resBnd ν Q R₀ t.card δ +
        Real.sqrt (A * (4 * R₀ ^ 2 * (t.card * (t.card * capE δ))))) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (tendsto_resBnd (ν := ν) (Q := Q) (R₀ := R₀) t.card).const_mul (2 * B)
      have h2 : Tendsto (fun δ => Real.sqrt (A * (4 * R₀ ^ 2 * (t.card * (t.card * capE δ)))))
          (𝓝[>] 0) (𝓝 0) := by
        have := ((((tendsto_capE.const_mul (t.card : ℝ)).const_mul (t.card : ℝ)).const_mul
          (4 * R₀ ^ 2)).const_mul A).sqrt
        simpa using this
      simpa using h1.add h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hev] with δ hg
    obtain ⟨hs, hseq⟩ := hsδ δ hg
    obtain ⟨G, -, -⟩ := hg
    rw [Real.norm_eq_abs]
    exact moment_err G hν hw0 hw1 hs.1 hs.2 hseq (hφ k) hB0 hB
  · -- `a∘ → a₊`
    refine NullPenrose.ChargedPenrose.tendsto_aC_of_caps (v := fun δ => sδ δ ^ 2)
      (err := fun δ => X - (sδ δ ^ 2 + ν * (sδ δ ^ 2) ^ 3)) hν hxa0.le
      (fun δ => sq_nonneg _) (fun δ => by rw [hXdef]; ring) ?_ (fun δ => Real.sqrt_nonneg _) ?_
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (tendsto_resBnd (ν := ν) (Q := Q) (R₀ := R₀) t.card)
      filter_upwards [hev] with δ hg
      obtain ⟨hs, hseq⟩ := hsδ δ hg
      obtain ⟨G, -, -⟩ := hg
      obtain ⟨e0, e1⟩ := resΨ_err (Q := Q) G hν hw0 hw1 hs.1.le hs.2
      rw [hseq] at e0 e1
      rw [sub_zero, Real.norm_eq_abs, show (sδ δ ^ 2) ^ 3 = sδ δ ^ 6 by ring, abs_of_nonneg e0]
      exact e1
    · have hb : Tendsto (fun δ : ℝ => 4 * R₀ ^ 2 * (t.card * (δ / 2))) (𝓝[>] 0) (𝓝 0) := by
        have t1 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have := ((t1.div_const 2).const_mul (t.card : ℝ)).const_mul (4 * R₀ ^ 2)
        simpa using this
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
      filter_upwards [hev] with δ hg
      obtain ⟨hs, hseq⟩ := hsδ δ hg
      obtain ⟨G, -, -⟩ := hg
      have hu4 : smean (fun x => resu t R₀ δ (sδ δ) x ^ 2) = resM t R₀ δ (sδ δ) 4 := by
        unfold smean resM resu; congr 1; funext ω; ring
      have hnn : 0 ≤ smean (fun x => resu t R₀ δ (sδ δ) x ^ 2) :=
        integral_nonneg fun _ => sq_nonneg _
      obtain ⟨m0, m1⟩ := resM_sub G hs.1.le hs.2 3
      have hS4 : resS R₀ δ ^ 4 ≤ R₀ ^ 2 := by
        rw [show resS R₀ δ ^ 4 = (resS R₀ δ ^ 2) ^ 2 by ring, G.S_sq]
        exact pow_le_pow_left₀ G.U_pos.le G.U_lt.le 2
      obtain ⟨ka, kb⟩ := mean_capk_bounds G
      have hprod := mul_le_mul hS4 kb ka (sq_nonneg R₀)
      rw [sub_zero, Real.sq_sqrt hnn, hu4, show (sδ δ ^ 2) ^ 2 = sδ δ ^ (3 + 1) by ring,
        Real.norm_eq_abs, abs_of_nonneg m0]
      norm_num at m1 ⊢
      nlinarith

/-- **`prop:chresolution`, smooth construction for any finite set of `C¹` test functions.**
For `0 < Q < a₀ < R₀`, `ν ≥ 0` and test functions `φ_k`, there are `C^∞` first cuts `u_δ` and
charges `G_δ` (`0 < u_δ < R₀` on the sky, `G_δ ≥ 0` supported where `u_δ = R₀(1 - δ⁸)`) with
`⟨G_δ⟩ = Q` and the exact mean doubled energy `⟨chDensity⟩ = a₊ + νa₊³` of the radial reading,
whose moments against every `φ_k` converge to those of the radial data (`G ≡ Q`,
`chDensity ≡ a₊ + νa₊³`), while `a∘ = ⟨u_δ²⟩^{1/2} → a₊`. -/
theorem prop_chresolution_smooth {ν Q a₀ R₀ : ℝ} (hν : 0 ≤ ν) (hQ : 0 < Q) (hQa : Q < a₀)
    (haR : a₀ < R₀) {K : ℕ} (φ : Fin K → V3 → ℝ) (hφ : ∀ k, ContDiff ℝ 1 (φ k)) :
    ∃ aplus ∈ Ioo a₀ R₀,
      aplus + ν * aplus ^ 3 = a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R₀) ∧
      ∃ u G : ℝ → V3 → ℝ,
        (∀ᶠ δ in 𝓝[>] (0:ℝ),
          ContDiff ℝ (⊤ : ℕ∞) (u δ) ∧ ContDiff ℝ (⊤ : ℕ∞) (G δ) ∧
          Continuous (fun ω : ℝ × ℝ => chDensity ν R₀ (u δ) (G δ) ω.1 ω.2) ∧
          (∀ x : V3, x ⬝ᵥ x = 1 → 0 < u δ x ∧ u δ x < R₀ ∧ 0 ≤ G δ x ∧
            (G δ x ≠ 0 → u δ x = R₀ * (1 - δ ^ 8))) ∧
          smean (G δ) = Q ∧
          ∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 ∂skyProb = aplus + ν * aplus ^ 3) ∧
        (∀ k, Tendsto (fun δ => smean fun x => G δ x * φ k x) (𝓝[>] 0)
          (𝓝 (Q * smean (φ k)))) ∧
        (∀ k, Tendsto (fun δ => ∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 *
          φ k (nVec ω.1 ω.2) ∂skyProb) (𝓝[>] 0) (𝓝 ((aplus + ν * aplus ^ 3) * smean (φ k)))) ∧
        Tendsto (fun δ => Real.sqrt (smean fun x => u δ x ^ 2)) (𝓝[>] 0) (𝓝 aplus) := by
  obtain ⟨t, w, hu, hw, hw1, hq⟩ := exists_sky_quadrature φ fun k => (hφ k).continuous
  obtain ⟨a, ha, he, u, G, -, hp⟩ :=
    calibrate_quadrature hν hQ hQa haR φ hφ hu hw hw1 hq
  exact ⟨a, ha, he, u, G, hp⟩

/-! ## 6. Every `N`: all polynomials of degree `≤ N` -/

lemma integral_mul_poly {h : ℝ × ℝ → ℝ} (hh : Continuous h) (p : MvPolynomial (Fin 3) ℝ) :
    ∫ ω, h ω * MvPolynomial.eval (nVec ω.1 ω.2) p ∂skyProb =
      ∑ m ∈ p.support, p.coeff m * ∫ ω, h ω * ∏ i, nVec ω.1 ω.2 i ^ m i ∂skyProb := by
  have hn : Continuous fun ω : ℝ × ℝ => nVec ω.1 ω.2 := continuous_nVec
  simp_rw [MvPolynomial.eval_eq', Finset.mul_sum]
  rw [integral_finsetSum _ fun m _ => int_cont (by fun_prop)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1; funext ω; ring

/-- **`prop:chresolution` for every `N`** (`prop_chresolution_smooth_general_N`): one smooth cap
family serves all polynomials of degree `≤ N` (all spherical harmonics through degree `N`): the
charge and energy moments against each of them converge to the radial values, with exact
charge `⟨G⟩ = Q`, exact mean energy `a₊ + νa₊³`, and `a∘ → a₊`. -/
theorem prop_chresolution_smooth_general_N {ν Q a₀ R₀ : ℝ} (hν : 0 ≤ ν) (hQ : 0 < Q)
    (hQa : Q < a₀) (haR : a₀ < R₀) (N : ℕ) :
    ∃ aplus ∈ Ioo a₀ R₀,
      aplus + ν * aplus ^ 3 = a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R₀) ∧
      ∃ u G : ℝ → V3 → ℝ,
        (∀ᶠ δ in 𝓝[>] (0:ℝ),
          ContDiff ℝ (⊤ : ℕ∞) (u δ) ∧ ContDiff ℝ (⊤ : ℕ∞) (G δ) ∧
          (∀ x : V3, x ⬝ᵥ x = 1 → 0 < u δ x ∧ u δ x < R₀ ∧ 0 ≤ G δ x ∧
            (G δ x ≠ 0 → u δ x = R₀ * (1 - δ ^ 8))) ∧
          smean (G δ) = Q ∧
          ∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 ∂skyProb = aplus + ν * aplus ^ 3) ∧
        (∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N →
          Tendsto (fun δ => smean fun x => G δ x * MvPolynomial.eval x p) (𝓝[>] 0)
            (𝓝 (Q * smean fun x => MvPolynomial.eval x p)) ∧
          Tendsto (fun δ => ∫ ω, chDensity ν R₀ (u δ) (G δ) ω.1 ω.2 *
            MvPolynomial.eval (nVec ω.1 ω.2) p ∂skyProb) (𝓝[>] 0)
            (𝓝 ((aplus + ν * aplus ^ 3) * smean fun x => MvPolynomial.eval x p))) ∧
        Tendsto (fun δ => Real.sqrt (smean fun x => u δ x ^ 2)) (𝓝[>] 0) (𝓝 aplus) := by
  let e := Fintype.equivFin (Fin 3 → Fin (N + 1))
  let φ : Fin (Fintype.card (Fin 3 → Fin (N + 1))) → V3 → ℝ :=
    fun j x => ∏ i, x i ^ (e.symm j i : ℕ)
  have hφ : ∀ j, ContDiff ℝ 1 (φ j) := fun j => by
    show ContDiff ℝ 1 fun x : V3 => ∏ i, x i ^ (e.symm j i : ℕ)
    fun_prop
  obtain ⟨aplus, hap, hapeq, u, G, hev, hGm, hEm, haC⟩ :=
    prop_chresolution_smooth hν hQ hQa haR φ hφ
  refine ⟨aplus, hap, hapeq, u, G,
    hev.mono fun δ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun p hp => ?_, haC⟩
  have hidx : ∀ m ∈ p.support, ∃ j, ∀ x : V3, φ j x = ∏ i, x i ^ m i := fun m hm => by
    have hb : ∀ i, m i < N + 1 := fun i => Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf i hm).trans
        ((MvPolynomial.degreeOf_le_totalDegree p i).trans hp))
    refine ⟨e (fun i => ⟨m i, hb i⟩), fun x => ?_⟩
    simp [φ]
  choose! J hJ using hidx
  have hsum : ∀ h : ℝ × ℝ → ℝ, Continuous h →
      ∫ ω, h ω * MvPolynomial.eval (nVec ω.1 ω.2) p ∂skyProb =
        ∑ m ∈ p.support, p.coeff m * ∫ ω, h ω * φ (J m) (nVec ω.1 ω.2) ∂skyProb :=
    fun h hh => by
      rw [integral_mul_poly hh]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp_rw [hJ m hm]
  have hval : ∀ L : ℝ, ∑ m ∈ p.support, p.coeff m * (L * smean (φ (J m))) =
      L * smean fun x => MvPolynomial.eval x p := fun L => by
    have h1 := hsum (fun _ => 1) continuous_const
    simp only [one_mul] at h1
    rw [smean, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [smean]; ring
  constructor
  · have hlim := tendsto_finsetSum p.support fun m _ =>
      (hGm (J m)).const_mul (p.coeff m)
    rw [hval Q] at hlim
    refine hlim.congr' ?_
    filter_upwards [hev] with δ hδ
    have hGc : Continuous fun ω : ℝ × ℝ => G δ (nVec ω.1 ω.2) :=
      hδ.2.1.continuous.comp continuous_nVec
    rw [smean, hsum _ hGc]
    rfl
  · have hlim := tendsto_finsetSum p.support fun m _ =>
      (hEm (J m)).const_mul (p.coeff m)
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hev] with δ hδ
    rw [hsum _ hδ.2.2.1]

end

end NullPenrose.Characteristic.ChargedResolution
