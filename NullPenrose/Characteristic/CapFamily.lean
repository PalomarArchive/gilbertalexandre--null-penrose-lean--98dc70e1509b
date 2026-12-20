module

public import NullPenrose.Characteristic.ZonalCaps

/-!
# Multi-center smooth cap families on the sky

For a finite set `t` of unit vectors with minimal squared separation `D` and `8δ ≤ D`, the
logarithmic capacitary caps `κ_δ(x·c)` (`c ∈ t`) have disjoint supports, so the cap function
`k = ∑_c κ_δ(x·c)` takes values in `[0, 1]` on the sky, and the charge
`G = ∑_c g_c β_δ(x·c)` is supported where `k = 1` (`capk_eq_one_of_charge`). We compute
`∇k = ∑_c κ_δ'(x·c) c` and bound `|∇_S k|² ≤ #t ∑_c κ_δ'(x·c)²(1 - (x·c)²)`, and prove the sky
estimates `⟨k⟩ ≤ #t δ/2`, `⟨|∇_S k|²⟩ ≤ #t² 2B²(log 3 + 2|log δ|)/|log δ|²`,
`⟨G⟩ = m_δ ∑ g_c`, `⟨G²⟩ ≤ #t m_δ ∑ g_c²`, and the concentration
`⟨β_δ(x·c) φ⟩/m_δ → φ(c)` for continuous `φ` (`tendsto_bump_moment`).
-/

@[expose] public section

namespace NullPenrose.Characteristic.CapFamily

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.Characteristic.ZonalCaps

/-! ## 1. Unit vectors and separation -/

lemma dot_le_one {x c : V3} (hx : x ⬝ᵥ x = 1) (hc : c ⬝ᵥ c = 1) : x ⬝ᵥ c ≤ 1 := by
  simp only [dot3] at hx hc ⊢
  nlinarith [sq_nonneg (x 0 - c 0), sq_nonneg (x 1 - c 1), sq_nonneg (x 2 - c 2)]

lemma dot_self_nonneg' (v : V3) : 0 ≤ v ⬝ᵥ v := by
  rw [dot3]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- `|x - c|² = 2(1 - x·c)` for unit vectors. -/
lemma dist_sq_unit {x c : V3} (hx : x ⬝ᵥ x = 1) (hc : c ⬝ᵥ c = 1) :
    (x - c) ⬝ᵥ (x - c) = 2 * (1 - x ⬝ᵥ c) := by
  simp only [dot3, Pi.sub_apply] at hx hc ⊢
  nlinarith

/-- `|c - c'|² ≤ 4(1 - x·c) + 4(1 - x·c')` for unit vectors. -/
lemma sep_le {x c c' : V3} (hx : x ⬝ᵥ x = 1) (hc : c ⬝ᵥ c = 1) (hc' : c' ⬝ᵥ c' = 1) :
    (c - c') ⬝ᵥ (c - c') ≤ 4 * (1 - x ⬝ᵥ c) + 4 * (1 - x ⬝ᵥ c') := by
  simp only [dot3, Pi.sub_apply] at hx hc hc' ⊢
  nlinarith [sq_nonneg (c 0 + c' 0 - 2 * x 0), sq_nonneg (c 1 + c' 1 - 2 * x 1),
    sq_nonneg (c 2 + c' 2 - 2 * x 2)]

/-- A finite set of distinct points has a positive minimal squared separation. -/
lemma exists_sep (t : Finset V3) :
    ∃ D > 0, ∀ c ∈ t, ∀ c' ∈ t, c ≠ c' → D ≤ (c - c') ⬝ᵥ (c - c') := by
  classical
  rcases t.offDiag.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun c hc c' hc' hne => ?_⟩
    have : (c, c') ∈ t.offDiag := Finset.mem_offDiag.2 ⟨hc, hc', hne⟩
    rw [h] at this; simp at this
  · obtain ⟨p, hp, hmin⟩ :=
      t.offDiag.exists_min_image (fun p : V3 × V3 => (p.1 - p.2) ⬝ᵥ (p.1 - p.2)) h
    obtain ⟨-, -, hne⟩ := Finset.mem_offDiag.1 hp
    refine ⟨_, ?_, fun c hc c' hc' hcc => hmin (c, c') (Finset.mem_offDiag.2 ⟨hc, hc', hcc⟩)⟩
    refine lt_of_le_of_ne (dot_self_nonneg' _) fun h0 => hne ?_
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0.symm)

/-- A separated configuration of unit centers at cap scale `δ`. -/
structure Sep (t : Finset V3) (δ : ℝ) : Prop where
  unit : ∀ c ∈ t, c ⬝ᵥ c = 1
  pos : 0 < δ
  lt_one : δ < 1
  sep : ∀ c ∈ t, ∀ c' ∈ t, c ≠ c' → 8 * δ ≤ (c - c') ⬝ᵥ (c - c')

variable {t : Finset V3} {δ : ℝ}

/-- Two cap supports `1 - x·c < δ` cannot overlap. -/
lemma Sep.eq_of_near (H : Sep t δ) {x : V3} (hx : x ⬝ᵥ x = 1) {c c' : V3} (hc : c ∈ t)
    (hc' : c' ∈ t) (h1 : 1 - x ⬝ᵥ c < δ) (h2 : 1 - x ⬝ᵥ c' < δ) : c = c' := by
  by_contra hne
  have := sep_le hx (H.unit c hc) (H.unit c' hc')
  have := H.sep c hc c' hc' hne
  linarith

/-- Near a charged center, every other cap vanishes. -/
lemma Sep.far_of_charge (H : Sep t δ) {x : V3} (hx : x ⬝ᵥ x = 1) {c c' : V3} (hc : c ∈ t)
    (hc' : c' ∈ t) (hne : c' ≠ c) (h : 1 - x ⬝ᵥ c < δ ^ 2 / 2) : δ ≤ 1 - x ⬝ᵥ c' := by
  have h1 := sep_le hx (H.unit c hc) (H.unit c' hc')
  have h2 := H.sep c hc c' hc' (Ne.symm hne)
  have h3 : δ ^ 2 ≤ δ := by nlinarith [H.pos, H.lt_one]
  have := H.pos
  linarith

/-! ## 2. The cap function and the charge -/

/-- The cap function `k = ∑_c κ_δ(x·c)`. -/
def capk (δ : ℝ) (t : Finset V3) (x : V3) : ℝ := ∑ c ∈ t, capκ δ (x ⬝ᵥ c)

/-- The charge `G = ∑_c g_c β_δ(x·c)`. -/
def capG (δ : ℝ) (t : Finset V3) (g : V3 → ℝ) (x : V3) : ℝ := ∑ c ∈ t, g c * capβ δ (x ⬝ᵥ c)

lemma contDiff_dotc {n : WithTop ℕ∞} (c : V3) : ContDiff ℝ n fun x : V3 => x ⬝ᵥ c :=
  contDiff_dot contDiff_id contDiff_const

lemma contDiff_capk (h0 : 0 < δ) (h1 : δ < 1) {n : ℕ∞} : ContDiff ℝ n (capk δ t) := by
  show ContDiff ℝ n fun x => ∑ c ∈ t, capκ δ (x ⬝ᵥ c)
  exact ContDiff.sum fun c _ => (contDiff_capκ h0 h1).comp (contDiff_dotc c)

lemma contDiff_capG (g : V3 → ℝ) {n : ℕ∞} : ContDiff ℝ n (capG δ t g) := by
  show ContDiff ℝ n fun x => ∑ c ∈ t, g c * capβ δ (x ⬝ᵥ c)
  exact ContDiff.sum fun c _ => contDiff_const.mul (contDiff_capβ.comp (contDiff_dotc c))

lemma capk_nonneg (x : V3) : 0 ≤ capk δ t x := Finset.sum_nonneg fun _ _ => capκ_nonneg _

lemma capk_le_one (H : Sep t δ) {x : V3} (hx : x ⬝ᵥ x = 1) : capk δ t x ≤ 1 := by
  classical
  by_cases h : ∃ c ∈ t, 1 - x ⬝ᵥ c < δ
  · obtain ⟨c₀, hc₀, h₀⟩ := h
    rw [capk, Finset.sum_eq_single c₀ (fun c hc hne => capκ_eq_zero H.pos H.lt_one
      (not_lt.1 fun hlt => hne (H.eq_of_near hx hc hc₀ hlt h₀))) (fun h => absurd hc₀ h)]
    exact capκ_le_one _
  · simp only [not_exists, not_and, not_lt] at h
    rw [capk, Finset.sum_eq_zero fun c hc => capκ_eq_zero H.pos H.lt_one (h c hc)]
    norm_num

/-- **The charge sits where `k = 1`.** -/
lemma capk_eq_one_of_charge (H : Sep t δ) {x : V3} (hx : x ⬝ᵥ x = 1) {c : V3} (hc : c ∈ t)
    (hβ : capβ δ (x ⬝ᵥ c) ≠ 0) : capk δ t x = 1 := by
  classical
  have hlt := capβ_ne_zero H.pos hβ
  rw [capk, Finset.sum_eq_single c (fun c' hc' hne => capκ_eq_zero H.pos H.lt_one
    (H.far_of_charge hx hc hc' hne hlt)) (fun h => absurd hc h)]
  apply capκ_eq_one H.pos H.lt_one
  rw [abs_of_nonneg (sub_nonneg.2 (dot_le_one hx (H.unit c hc)))]
  nlinarith [H.pos]

lemma capG_nonneg {g : V3 → ℝ} (hg : ∀ c ∈ t, 0 ≤ g c) (x : V3) : 0 ≤ capG δ t g x :=
  Finset.sum_nonneg fun c hc => mul_nonneg (hg c hc) (capβ_nonneg _)

/-- Off the inner caps the charge vanishes. -/
lemma capG_eq_zero_of_ne {g : V3 → ℝ} {x : V3} (h : capk δ t x ≠ 1) (H : Sep t δ)
    (hx : x ⬝ᵥ x = 1) : capG δ t g x = 0 := by
  refine Finset.sum_eq_zero fun c hc => ?_
  by_cases hβ : capβ δ (x ⬝ᵥ c) = 0
  · rw [hβ, mul_zero]
  · exact absurd (capk_eq_one_of_charge H hx hc hβ) h

/-! ## 3. Gradients -/

/-- The linear form `v ↦ v·c`. -/
def dotL (c : V3) : V3 →L[ℝ] ℝ :=
  ∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

lemma dotL_apply (c v : V3) : dotL c v = v ⬝ᵥ c := by
  simp [dotL, dotProduct, mul_comm]

lemma hasFDerivAt_dot (c x : V3) : HasFDerivAt (fun y : V3 => y ⬝ᵥ c) (dotL c) x := by
  have h := (dotL c).hasFDerivAt (x := x)
  convert h using 1
  funext y; rw [dotL_apply]

lemma hasFDerivAt_capk (h0 : 0 < δ) (h1 : δ < 1) (x : V3) :
    HasFDerivAt (capk δ t) (∑ c ∈ t, deriv (capκ δ) (x ⬝ᵥ c) • dotL c) x := by
  have : ∀ c ∈ t, HasFDerivAt (fun y => capκ δ (y ⬝ᵥ c)) (deriv (capκ δ) (x ⬝ᵥ c) • dotL c) x :=
    fun c _ => ((contDiff_capκ h0 h1 (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt
      x (hasFDerivAt_dot c x)
  have h := HasFDerivAt.sum this
  convert h using 1
  funext y
  simp only [capk, Finset.sum_apply]

lemma grad_capk (h0 : 0 < δ) (h1 : δ < 1) (x : V3) :
    grad (capk δ t) x = ∑ c ∈ t, deriv (capκ δ) (x ⬝ᵥ c) • c := by
  ext i
  simp [grad, (hasFDerivAt_capk h0 h1 x).fderiv, dotL_apply, dotProduct, Pi.single_apply]

/-- The gradient of `(s + d k)²`. -/
lemma grad_affine_sq {k : V3 → ℝ} (hk : Differentiable ℝ k) (s d : ℝ) (x : V3) :
    grad (fun y => (s + d * k y) ^ 2) x = (2 * (s + d * k x) * d) • grad k x := by
  have h := (((hk x).hasFDerivAt.const_mul d).const_add s).pow 2
  ext i
  simp [grad, h.fderiv]
  ring

lemma tproj_smul (x v : V3) (a : ℝ) : tproj x (a • v) = a • tproj x v := by
  simp only [tproj, smul_dotProduct, smul_eq_mul, smul_sub, smul_smul]

lemma tproj_sum {ι : Type*} (x : V3) (s : Finset ι) (v : ι → V3) :
    tproj x (∑ i ∈ s, v i) = ∑ i ∈ s, tproj x (v i) := by
  simp only [tproj, Finset.sum_sub_distrib, sum_dotProduct, Finset.sum_smul]

lemma tproj_sq {x c : V3} (hx : x ⬝ᵥ x = 1) :
    tproj x c ⬝ᵥ tproj x c = c ⬝ᵥ c - (x ⬝ᵥ c) ^ 2 := by
  simp only [tproj, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hx,
    smul_eq_mul, dotProduct_comm x c]
  ring

/-- Cauchy–Schwarz for finite sums of vectors. -/
lemma dot_sum_le {ι : Type*} (s : Finset ι) (a : ι → V3) :
    (∑ i ∈ s, a i) ⬝ᵥ (∑ i ∈ s, a i) ≤ s.card * ∑ i ∈ s, a i ⬝ᵥ a i := by
  simp only [dot3, Finset.sum_apply]
  have h0 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => a i 0)
  have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => a i 1)
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => a i 2)
  simp only [Finset.sum_add_distrib, mul_add, ← sq]
  linarith

/-- `|∇_S k|² ≤ #t ∑_c κ_δ'(x·c)²(1 - (x·c)²)` on the sky. -/
lemma tgrad_capk_sq_le (h0 : 0 < δ) (h1 : δ < 1) (hunit : ∀ c ∈ t, c ⬝ᵥ c = 1) {x : V3}
    (hx : x ⬝ᵥ x = 1) :
    tgrad (capk δ t) x ⬝ᵥ tgrad (capk δ t) x ≤
      t.card * ∑ c ∈ t, deriv (capκ δ) (x ⬝ᵥ c) ^ 2 * (1 - (x ⬝ᵥ c) ^ 2) := by
  rw [tgrad, grad_capk h0 h1, tproj_sum]
  simp only [tproj_smul]
  refine (dot_sum_le t _).trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [smul_dotProduct, dotProduct_smul, tproj_sq hx, hunit c hc, smul_eq_mul, smul_eq_mul]
  ring

/-! ## 4. Sky estimates -/

lemma continuous_dotc (c : V3) : Continuous fun x : V3 => x ⬝ᵥ c :=
  continuous_id.dotProduct continuous_const

/-- `⟨k⟩ ≤ #t δ/2`. -/
lemma smean_capk_le (H : Sep t δ) :
    ∫ ω, capk δ t (nVec ω.1 ω.2) ∂skyProb ≤ t.card * (δ / 2) := by
  simp only [capk]
  rw [integral_finsetSum _ fun c _ => integrable_comp (f := fun x => capκ δ (x ⬝ᵥ c))
    ((continuous_capκ H.pos H.lt_one).comp (continuous_dotc c))]
  calc ∑ c ∈ t, ∫ ω, capκ δ (nVec ω.1 ω.2 ⬝ᵥ c) ∂skyProb ≤ ∑ _c ∈ t, δ / 2 :=
        Finset.sum_le_sum fun c hc => smean_capκ_le H.pos H.lt_one (H.unit c hc)
    _ = t.card * (δ / 2) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The capacity bound `Ek δ = 2B²(log 3 + 2|log δ|)/|log δ|²` of one cap. -/
def capE (δ : ℝ) : ℝ := 2 * capB ^ 2 * (Real.log 3 + 2 * capL δ) / capL δ ^ 2

/-- **The Dirichlet energy of the cap function**: `⟨|∇_S k|²⟩ ≤ #t² Ek δ`. -/
lemma smean_tgrad_capk_le (H : Sep t δ) :
    ∫ ω, tgrad (capk δ t) (nVec ω.1 ω.2) ⬝ᵥ tgrad (capk δ t) (nVec ω.1 ω.2) ∂skyProb ≤
      t.card * (t.card * capE δ) := by
  have hk : ContDiff ℝ 1 (capk δ t) := contDiff_capk H.pos H.lt_one
  have hcont : Continuous fun x => tgrad (capk δ t) x ⬝ᵥ tgrad (capk δ t) x :=
    (continuous_tgrad hk).dotProduct (continuous_tgrad hk)
  have hd := continuous_deriv_capκ H.pos H.lt_one
  have hterm : ∀ c ∈ t, Integrable (fun ω : ℝ × ℝ =>
      deriv (capκ δ) (nVec ω.1 ω.2 ⬝ᵥ c) ^ 2 * (1 - (nVec ω.1 ω.2 ⬝ᵥ c) ^ 2)) skyProb := by
    intro c _
    have hc := continuous_dotc c
    exact integrable_comp (f := fun x => deriv (capκ δ) (x ⬝ᵥ c) ^ 2 * (1 - (x ⬝ᵥ c) ^ 2))
      (by fun_prop)
  calc _ ≤ ∫ ω, (t.card : ℝ) * ∑ c ∈ t, deriv (capκ δ) (nVec ω.1 ω.2 ⬝ᵥ c) ^ 2 *
        (1 - (nVec ω.1 ω.2 ⬝ᵥ c) ^ 2) ∂skyProb :=
        integral_mono (integrable_comp hcont) ((integrable_finsetSum _ hterm).const_mul _)
          fun ω => tgrad_capk_sq_le H.pos H.lt_one H.unit (nVec_unit _ _)
    _ = t.card * ∑ c ∈ t, ∫ ω, deriv (capκ δ) (nVec ω.1 ω.2 ⬝ᵥ c) ^ 2 *
        (1 - (nVec ω.1 ω.2 ⬝ᵥ c) ^ 2) ∂skyProb := by
        rw [integral_const_mul, integral_finsetSum _ hterm]
    _ ≤ t.card * ∑ _c ∈ t, capE δ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc =>
          smean_capκ_energy_le H.pos H.lt_one (H.unit c hc)) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma integrable_bump (c : V3) :
    Integrable (fun ω : ℝ × ℝ => capβ δ (nVec ω.1 ω.2 ⬝ᵥ c)) skyProb :=
  integrable_comp (f := fun x => capβ δ (x ⬝ᵥ c)) (continuous_capβ.comp (continuous_dotc c))

/-- `⟨G⟩ = m_δ ∑_c g_c`. -/
lemma smean_capG (H : Sep t δ) (g : V3 → ℝ) :
    ∫ ω, capG δ t g (nVec ω.1 ω.2) ∂skyProb = (∑ c ∈ t, g c) * capM δ := by
  simp only [capG]
  rw [integral_finsetSum _ fun c _ => (integrable_bump c).const_mul _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [integral_const_mul, smean_capβ (H.unit c hc)]

/-- `G² ≤ #t ∑_c g_c² β_δ(x·c)`. -/
lemma capG_sq_le (g : V3 → ℝ) (x : V3) :
    capG δ t g x ^ 2 ≤ t.card * ∑ c ∈ t, g c ^ 2 * capβ δ (x ⬝ᵥ c) := by
  refine (sq_sum_le_card_mul_sum_sq (s := t) (f := fun c => g c * capβ δ (x ⬝ᵥ c))).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (Nat.cast_nonneg _)
  have h0 := capβ_nonneg (δ := δ) (x ⬝ᵥ c)
  have h1 := capβ_le_one (δ := δ) (x ⬝ᵥ c)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

/-- `⟨G²⟩ ≤ #t m_δ ∑_c g_c²`. -/
lemma smean_capG_sq_le (H : Sep t δ) (g : V3 → ℝ) :
    ∫ ω, capG δ t g (nVec ω.1 ω.2) ^ 2 ∂skyProb ≤ t.card * ((∑ c ∈ t, g c ^ 2) * capM δ) := by
  have hG : Continuous (capG δ t g) := (contDiff_capG (t := t) (δ := δ) g (n := 0)).continuous
  have hterm : ∀ c ∈ t, Integrable (fun ω : ℝ × ℝ => g c ^ 2 * capβ δ (nVec ω.1 ω.2 ⬝ᵥ c))
      skyProb := fun c _ => (integrable_bump c).const_mul _
  calc _ ≤ ∫ ω, (t.card : ℝ) * ∑ c ∈ t, g c ^ 2 * capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) ∂skyProb :=
        integral_mono (integrable_comp (f := fun x => capG δ t g x ^ 2) (hG.pow 2))
          ((integrable_finsetSum _ hterm).const_mul _) fun ω => capG_sq_le g _
    _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ hterm, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [integral_const_mul, smean_capβ (H.unit c hc)]

/-- **Concentration of the charge bumps**: `⟨β_δ(x·c) φ⟩/m_δ → φ(c)`. -/
theorem tendsto_bump_moment {c : V3} (hc : c ⬝ᵥ c = 1) {φ : V3 → ℝ} (hφ : Continuous φ) :
    Tendsto (fun δ => (∫ ω, capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * φ (nVec ω.1 ω.2) ∂skyProb) / capM δ)
      (𝓝[>] 0) (𝓝 (φ c)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨r, hr, hrφ⟩ := Metric.continuous_iff.1 hφ c (η / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min r 1 by positivity)] with δ hδ
  have h0 : 0 < δ := hδ.1
  have h1 : δ < 1 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  have hδr : δ < r := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hm := capM_pos h0 h1
  have hβi := integrable_bump (δ := δ) c
  have hβφi : Integrable (fun ω : ℝ × ℝ => capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * φ (nVec ω.1 ω.2))
      skyProb := integrable_comp (f := fun x => capβ δ (x ⬝ᵥ c) * φ x)
        ((continuous_capβ.comp (continuous_dotc c)).mul hφ)
  have hpt : ∀ ω : ℝ × ℝ, ‖capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * φ (nVec ω.1 ω.2) -
      capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * φ c‖ ≤ η / 2 * capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) := by
    intro ω
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (capβ_nonneg _), mul_comm]
    by_cases hb : capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) = 0
    · rw [hb]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (capβ_nonneg _)
      have hlt := capβ_ne_zero h0 hb
      set v := nVec ω.1 ω.2 - c
      have hd2 : v ⬝ᵥ v < δ ^ 2 := by
        simp only [v]; rw [dist_sq_unit (nVec_unit _ _) hc]; linarith
      have hdist : dist (nVec ω.1 ω.2) c < r := by
        rw [dist_eq_norm]
        refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg h0.le).2 fun i => ?_) hδr
        have hi : v i ^ 2 < δ ^ 2 := by
          refine lt_of_le_of_lt ?_ hd2
          rw [dot3]
          fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith
      have := hrφ _ hdist
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]; exact this.le
  have hI : |(∫ ω, capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * φ (nVec ω.1 ω.2) ∂skyProb) - φ c * capM δ| ≤
      η / 2 * capM δ := by
    have e : (∫ ω, capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * φ (nVec ω.1 ω.2) ∂skyProb) - φ c * capM δ =
        ∫ ω, (capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * φ (nVec ω.1 ω.2) -
          capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * φ c) ∂skyProb := by
      rw [integral_sub hβφi (hβi.mul_const _), integral_mul_const, smean_capβ hc]; ring
    rw [e, ← Real.norm_eq_abs]
    calc _ ≤ ∫ ω, η / 2 * capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) ∂skyProb :=
          norm_integral_le_of_norm_le (hβi.const_mul _) (Eventually.of_forall hpt)
      _ = η / 2 * capM δ := by rw [integral_const_mul, smean_capβ hc]
  rw [Real.dist_eq, show (∫ ω, capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * φ (nVec ω.1 ω.2) ∂skyProb) / capM δ -
    φ c = ((∫ ω, capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) * φ (nVec ω.1 ω.2) ∂skyProb) - φ c * capM δ) /
      capM δ by field_simp, abs_div, abs_of_pos hm, div_lt_iff₀ hm]
  nlinarith

end

end NullPenrose.Characteristic.CapFamily
