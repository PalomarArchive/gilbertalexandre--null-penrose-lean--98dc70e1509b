module

public import NullPenrose.SphericalHodge

/-!
# Spectral linear theory of the conformal problem on `𝕊²` (`lem:unif`, `eq:dual`)

All spaces are the spectral Sobolev spaces of `NullPenrose.SphericalHodge`: a function in `H^s`
is the `ℓ²` sequence `(1+λ_ℓ)^{s/2} c_ℓm` of its normalized spherical-harmonic coefficients,
`λ_ℓ = ℓ(ℓ+1)`.

* **The linearized curvature operator.** The Gauss curvature of `e^{2u}γ` is
  `K = e^{-2u}(1 - Δu)` (`ConformalCurvature.gaussK_conformal`); its linearization at `u = 0` is
  `-Δ - 2`, acting on coefficients by `λ_ℓ - 2` (`coeff_curvLin`). Its kernel is exactly the
  `ℓ = 1` harmonics (`curvLin_eq_zero_iff`), the infinitesimal Möbius conformal factors, its range
  is exactly the functions without `ℓ = 1` modes (`mem_range_curvLin_iff`), and off `ℓ = 1` it has
  the bounded inverse `curvGreen : H^s → H^{s+2}`, `‖curvGreen‖ ≤ 7/4` (`curvLin_curvGreen`,
  `curvGreen_curvLin`, `norm_curvGreen_le`): a conformal factor with zero first harmonics is
  determined by its linearized curvature (`eq_curvGreen_of_curvLin`).
* **The conformal Killing operator (`lem:unif`).** Symmetric two-tensors split into trace
  (`H^s`) and trace-free part; trace-free tensors are spanned by the `E`- and `B`-type tensor
  harmonics of degree `ℓ ≥ 2` (`Htf`). A vector field `X = ∑ a ∇Y/√λ + b ⋆∇Y/√λ` without
  `ℓ = 1` components (the space `W6`, the `L²`-orthogonal complement of the six conformal
  Killing fields) has `(L_X γ)^{TF} = ∑ √(2(λ-2)) (a T^E + b T^B)`: this is the Bochner identity
  `‖(∇²Y)^{TF}‖² = λ(λ-2)/2` on the unit sphere (`ck_norm_sq_of_bochner`). The multiplier vanishes
  exactly at `ℓ = 1` (`ckMulFull_eq_zero_iff`: the conformal Killing fields; there are no
  holomorphic quadratic differentials), so `ckOp : W6^{s+1} → Htf^s` is an isomorphism with
  `‖ckInv‖ ≤ 1` (`ckInv_ckOp`, `ckOp_ckInv`, `norm_ckInv_le`).
* **The linearization of `(λ, X) ↦ e^{2λ}(exp X)^*γ`** at `(0, 0)` is
  `(λ̇, Ẋ) ↦ 2λ̇γ + L_Ẋγ = (4λ̇ + 2 div Ẋ, (L_Ẋ γ)^{TF})` in (trace, trace-free) form (`confLin`). It
  is a continuous linear isomorphism `H^s × W6^{s+1} ≃L H^s × Htf^s` (`confLinEquiv`) with
  inverse of norm at most `1` (`norm_confLinInv_le`): the linear content of `lem:unif`.
* **Duality.** The `H^{-s}`–`H^s` pairing `∑ c_ℓm(f) c_ℓm(g)` is the `ℓ²` inner product
  (`dualPair_eq_inner`), so `|⟨f, g⟩| ≤ ‖f‖_{H^{-s}} ‖g‖_{H^s}` (`abs_dualPair_le`);
  `‖div w‖_{H^{-1}} ≤ ‖w‖_{L²}` (`norm_div_le`); the double divergence `D^A D^B` of a trace-free
  tensor (multiplier `√(λ(λ-2)/2)` on `E`-type, zero on `B`-type, `ddiv`) has no harmonics of
  degree `≤ 1`, hence pairs to zero with the four translation moments `(1, 𝐧)`
  (`dualPair_ddiv_eq_zero`); with `eq:dual` this gives `|⟨φ(K_h - 1)⟩| ≤ ‖φ‖ C 𝖧²`
  (`first_moment_bound`), the step "the Hessian of any component of `𝐥` is pure trace" in the
  proof of `thm:bondi`.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Filter Topology NullPenrose.SphericalHodge

/-! ## 0. Real powers -/

lemma rpow_mul_rpow_neg {x : ℝ} (hx : 0 < x) (a : ℝ) : x ^ a * x ^ (-a) = 1 := by
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

lemma rpow_neg_half_succ {x : ℝ} (hx : 0 < x) (s : ℝ) :
    x ^ (-((s + 2) / 2)) = x ^ (-(s / 2)) / x := by
  rw [show -((s + 2) / 2) = -(s / 2) + (-1) by ring, Real.rpow_add hx, Real.rpow_neg_one]
  ring

/-! ## 1. The linearized curvature operator `-Δ - 2` and its inverse off `ℓ = 1` -/

lemma lam_eq_two_iff (i : Idx) : lam i = 2 ↔ i.1 = 1 := by
  constructor
  · intro h
    unfold lam at h
    have hn : (0 : ℝ) ≤ i.1 := i.1.cast_nonneg
    have h1 : ((i.1 : ℝ) - 1) * ((i.1 : ℝ) + 2) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact_mod_cast (by linarith : (i.1 : ℝ) = 1)
    · linarith
  · intro h
    unfold lam
    rw [h]
    norm_num

lemma six_le_lam {i : Idx} (h : 2 ≤ i.1) : 6 ≤ lam i := by
  unfold lam
  have : (2 : ℝ) ≤ i.1 := by exact_mod_cast h
  nlinarith

/-- The multiplier of `-Δ - 2 : H^{s+2} → H^s` on normalized coefficients, `(λ - 2)/(1 + λ)`. -/
def curvLinMul (i : Idx) : ℝ := (lam i - 2) / (1 + lam i)

lemma abs_curvLinMul_le (i : Idx) : |curvLinMul i| ≤ 2 := by
  unfold curvLinMul
  rw [abs_div, abs_of_pos (one_add_lam_pos i), div_le_iff₀ (one_add_lam_pos i), abs_le]
  have := lam_nonneg i
  constructor <;> linarith

/-- **The linearized curvature operator `-Δ - 2 : H^{s+2} → H^s`**, the derivative at `u = 0` of
`u ↦ e^{-2u}(1 - Δu)`. -/
def curvLin (s : ℝ) : Hs (s + 2) →L[ℝ] Hs s := diag curvLinMul zero_le_two abs_curvLinMul_le

lemma curvLin_apply (s : ℝ) (u : Hs (s + 2)) (i : Idx) :
    curvLin s u i = curvLinMul i * u i := rfl

/-- `-Δ - 2` acts on spherical-harmonic coefficients by `λ_ℓ - 2`. -/
theorem coeff_curvLin (s : ℝ) (u : Hs (s + 2)) (i : Idx) :
    coeff s (curvLin s u) i = (lam i - 2) * coeff (s + 2) u i := by
  have hp := one_add_lam_pos i
  rw [coeff, coeff, curvLin_apply, curvLinMul, rpow_neg_half_succ hp]
  field_simp

/-- The multiplier of the inverse of `-Δ - 2` off `ℓ = 1`: `(1 + λ)/(λ - 2)`, and `0` at `ℓ = 1`. -/
def greenMul (i : Idx) : ℝ := if i.1 = 1 then 0 else (1 + lam i) / (lam i - 2)

lemma abs_greenMul_le (i : Idx) : |greenMul i| ≤ 7 / 4 := by
  unfold greenMul
  split_ifs with h1
  · norm_num
  · rcases Nat.lt_or_ge i.1 2 with h2 | h2
    · have h0 : i.1 = 0 := by omega
      have hl : lam i = 0 := by unfold lam; rw [h0]; norm_num
      rw [hl]; norm_num
    · have h6 := six_le_lam h2
      rw [abs_of_pos (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
      linarith

/-- **The Green operator of `-Δ - 2` off the first harmonics**, `H^s → H^{s+2}`. -/
def curvGreen (s : ℝ) : Hs s →L[ℝ] Hs (s + 2) :=
  diag greenMul (by norm_num) abs_greenMul_le

/-- The multiplier `𝟙_{ℓ ≠ 1}` of the projection off the first harmonics. -/
def off1Mul (i : Idx) : ℝ := if i.1 = 1 then 0 else 1

lemma abs_off1Mul_le (i : Idx) : |off1Mul i| ≤ 1 := by
  unfold off1Mul; split_ifs <;> norm_num

/-- **The `L²`-orthogonal projection off the `ℓ = 1` harmonics.** -/
def projOff1 (s : ℝ) : Hs s →L[ℝ] Hs s := diag off1Mul zero_le_one abs_off1Mul_le

lemma curvLinMul_mul_greenMul (i : Idx) : curvLinMul i * greenMul i = off1Mul i := by
  unfold curvLinMul greenMul off1Mul
  split_ifs with h
  · ring
  · have h2 : lam i - 2 ≠ 0 := sub_ne_zero.2 fun e => h ((lam_eq_two_iff i).1 e)
    have h1 := (one_add_lam_pos i).ne'
    field_simp

/-- `(-Δ - 2) ∘ curvGreen` is the projection off the first harmonics. -/
theorem curvLin_curvGreen (s : ℝ) (f : Hs s) : curvLin s (curvGreen s f) = projOff1 s f := by
  ext i
  show curvLinMul i * (greenMul i * f i) = off1Mul i * f i
  rw [← mul_assoc, curvLinMul_mul_greenMul]

/-- `curvGreen ∘ (-Δ - 2)` is the projection off the first harmonics. -/
theorem curvGreen_curvLin (s : ℝ) (u : Hs (s + 2)) :
    curvGreen s (curvLin s u) = projOff1 (s + 2) u := by
  ext i
  show greenMul i * (curvLinMul i * u i) = off1Mul i * u i
  rw [← mul_assoc, mul_comm (greenMul i), curvLinMul_mul_greenMul]

theorem norm_curvGreen_le (s : ℝ) : ‖curvGreen s‖ ≤ 7 / 4 := opNorm_diag_le _ _ _

/-- **The kernel of `-Δ - 2` is exactly the first harmonics** (the infinitesimal Möbius
conformal factors `𝐯 · 𝐧`). -/
theorem curvLin_eq_zero_iff (s : ℝ) (u : Hs (s + 2)) :
    curvLin s u = 0 ↔ ∀ i : Idx, i.1 ≠ 1 → u i = 0 := by
  constructor
  · intro h i hi
    have h0 : curvLinMul i * u i = 0 := by
      have := congrArg (fun v : Hs s => v i) h
      simpa [curvLin_apply] using this
    have hm : curvLinMul i ≠ 0 := by
      unfold curvLinMul
      exact div_ne_zero (sub_ne_zero.2 fun e => hi ((lam_eq_two_iff i).1 e))
        (one_add_lam_pos i).ne'
    exact (mul_eq_zero.1 h0).resolve_left hm
  · intro h
    ext i
    rw [curvLin_apply]
    by_cases hi : i.1 = 1
    · have : lam i = 2 := (lam_eq_two_iff i).2 hi
      simp [curvLinMul, this]
    · simp [h i hi]

/-- **The range of `-Δ - 2` is exactly the functions without first harmonics** (the linearized
Kazdan–Warner obstruction). -/
theorem mem_range_curvLin_iff (s : ℝ) (f : Hs s) :
    (∃ u, curvLin s u = f) ↔ ∀ i : Idx, i.1 = 1 → f i = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ i hi
    rw [curvLin_apply]
    have : lam i = 2 := (lam_eq_two_iff i).2 hi
    simp [curvLinMul, this]
  · intro h
    refine ⟨curvGreen s f, ?_⟩
    rw [curvLin_curvGreen]
    ext i
    show off1Mul i * f i = f i
    unfold off1Mul
    split_ifs with hi
    · rw [h i hi, mul_zero]
    · rw [one_mul]

/-- **Möbius-normalized uniqueness.** A conformal factor without first harmonics is determined by
its linearized curvature: `u = curvGreen ((-Δ - 2) u)`. -/
theorem eq_curvGreen_of_curvLin (s : ℝ) {u : Hs (s + 2)} {f : Hs s} (hu : curvLin s u = f)
    (hnorm : ∀ i : Idx, i.1 = 1 → u i = 0) : u = curvGreen s f := by
  rw [← hu, curvGreen_curvLin]
  ext i
  show u i = off1Mul i * u i
  unfold off1Mul
  split_ifs with hi
  · rw [hnorm i hi, mul_zero]
  · rw [one_mul]

/-! ## 2. Extension by zero along an injective reindexing -/

section Extend

variable {ι κ : Type*} {g : ι → κ}

lemma extend_rpow_eq (hg : Function.Injective g) (c : ι → ℝ) {p : ℝ} (hp : 0 < p) :
    (fun y => ‖Function.extend g c 0 y‖ ^ p) = Function.extend g (fun i => ‖c i‖ ^ p) 0 := by
  funext y
  by_cases h : ∃ i, g i = y
  · obtain ⟨i, rfl⟩ := h
    rw [hg.extend_apply, hg.extend_apply]
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    simp [Real.zero_rpow hp.ne']

lemma extend_add_eq (hg : Function.Injective g) (c d : ι → ℝ) :
    Function.extend g (c + d) 0 = Function.extend g c 0 + Function.extend g d 0 := by
  funext y
  by_cases h : ∃ i, g i = y
  · obtain ⟨i, rfl⟩ := h
    simp only [Pi.add_apply, hg.extend_apply]
  · simp only [Pi.add_apply, Function.extend_apply' _ _ _ h, Pi.zero_apply, add_zero]

lemma extend_smul_eq (hg : Function.Injective g) (r : ℝ) (c : ι → ℝ) :
    Function.extend g (r • c) 0 = r • Function.extend g c 0 := by
  funext y
  by_cases h : ∃ i, g i = y
  · obtain ⟨i, rfl⟩ := h
    simp only [Pi.smul_apply, hg.extend_apply]
  · simp only [Pi.smul_apply, Function.extend_apply' _ _ _ h, Pi.zero_apply, smul_zero]

lemma memℓp_extend (hg : Function.Injective g) (c : L2 ι) :
    Memℓp (Function.extend g (fun i => c i) 0) 2 := by
  refine memℓp_gen ?_
  have hc := (lp.memℓp c).summable (p := 2) (by norm_num)
  rw [ENNReal.toReal_ofNat, extend_rpow_eq hg _ (by norm_num)]
  exact (summable_extend_zero hg).2 (by simpa using hc)

/-- Extension by zero `ℓ²(ι) → ℓ²(κ)` along an injective `g`. -/
def extendL2 (hg : Function.Injective g) : L2 ι →L[ℝ] L2 κ :=
  LinearMap.mkContinuous
    { toFun := fun c => ⟨Function.extend g (fun i => c i) 0, memℓp_extend hg c⟩
      map_add' := fun c d => by
        ext y
        show Function.extend g (fun i => (c + d) i) 0 y =
          Function.extend g (fun i => c i) 0 y + Function.extend g (fun i => d i) 0 y
        rw [show (fun i => (c + d) i) = (fun i => c i) + (fun i => d i) from rfl,
          extend_add_eq hg]
        rfl
      map_smul' := fun r c => by
        ext y
        show Function.extend g (fun i => (r • c) i) 0 y =
          r • Function.extend g (fun i => c i) 0 y
        rw [show (fun i => (r • c) i) = r • (fun i => c i) from rfl, extend_smul_eq hg]
        rfl }
    1 fun c => by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c
      rw [ENNReal.toReal_ofNat] at h ⊢
      have e := extend_rpow_eq hg (fun i => c i) (p := 2) (by norm_num)
      refine le_of_eq ?_
      rw [h, ← tsum_extend_zero hg (fun i => ‖c i‖ ^ (2 : ℝ)), ← e]
      rfl

lemma extendL2_apply (hg : Function.Injective g) (c : L2 ι) (y : κ) :
    extendL2 hg c y = Function.extend g (fun i => c i) 0 y := rfl

lemma extendL2_apply_image (hg : Function.Injective g) (c : L2 ι) (i : ι) :
    extendL2 hg c (g i) = c i := by
  rw [extendL2_apply, hg.extend_apply]

lemma extendL2_apply_of_notMem (hg : Function.Injective g) (c : L2 ι) {y : κ}
    (hy : ¬ ∃ i, g i = y) : extendL2 hg c y = 0 := by
  rw [extendL2_apply, Function.extend_apply' _ _ _ hy, Pi.zero_apply]

lemma norm_extendL2_le (hg : Function.Injective g) : ‖extendL2 hg‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Extend

/-! ## 3. Tensor indices and the conformal Killing operator -/

/-- Harmonic indices of degree `ℓ = n + 2 ≥ 2`: those of trace-free symmetric tensors, and of
vector fields orthogonal to the conformal Killing fields. -/
abbrev Idx2 := Σ n : ℕ, Fin (2 * (n + 2) + 1)

/-- The inclusion of degree-`≥ 2` indices into all harmonic indices. -/
def up2 (i : Idx2) : Idx := ⟨i.1 + 2, i.2⟩

lemma up2_injective : Function.Injective up2 := by
  rintro ⟨n, m⟩ ⟨n', m'⟩ h
  simp only [up2, Sigma.mk.inj_iff] at h
  obtain ⟨h1, h2⟩ := h
  have : n = n' := by omega
  subst this
  simp [eq_of_heq h2]

lemma up2_fst (i : Idx2) : (up2 i).1 = i.1 + 2 := rfl

lemma exists_up2_iff (y : Idx) : (∃ i, up2 i = y) ↔ 2 ≤ y.1 := by
  constructor
  · rintro ⟨i, rfl⟩; rw [up2_fst]; omega
  · intro h
    obtain ⟨l, m⟩ := y
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 2 := ⟨l - 2, by simp only at h; omega⟩
    exact ⟨⟨n, m⟩, rfl⟩

/-- `λ_ℓ = (n+2)(n+3) ≥ 6` on degree-`≥ 2` indices. -/
def lam2 (i : Idx2) : ℝ := ((i.1 : ℝ) + 2) * ((i.1 : ℝ) + 3)

lemma lam_up2 (i : Idx2) : lam (up2 i) = lam2 i := by
  unfold lam lam2 up2; push_cast; ring

lemma six_le_lam2 (i : Idx2) : 6 ≤ lam2 i := by
  unfold lam2; nlinarith [(i.1.cast_nonneg : (0:ℝ) ≤ i.1)]

lemma lam2_pos (i : Idx2) : 0 < lam2 i := by linarith [six_le_lam2 i]

/-- **`W6^s`**: vector fields `∑ a ∇Y/√λ + b ⋆∇Y/√λ` with no `ℓ = 1` components, i.e. the
`L²`-orthogonal complement of the six conformal Killing fields, through `(1+λ)^{s/2}(a, b)`. -/
abbrev W6 (_s : ℝ) := L2 Idx2 × L2 Idx2

/-- **Trace-free symmetric two-tensors `Htf^s`**, through `(1+λ)^{s/2}` times their coefficients
on the orthonormal `E`- and `B`-type tensor harmonics (degree `ℓ ≥ 2`). -/
abbrev Htf (_s : ℝ) := L2 Idx2 × L2 Idx2

/-- **The Bochner identity behind the conformal Killing multiplier.** On the unit sphere
`∫|∇²Y|² = ∫(ΔY)² - ∫|∇Y|² = λ² - λ` for a normalized harmonic, so its trace-free Hessian has
`‖(∇²Y)^{TF}‖² = λ² - λ - λ²/2 = λ(λ-2)/2`, and `(L_X γ)^{TF} = 2(∇²Y)^{TF}/√λ` for `X = ∇Y/√λ` has
squared norm `2(λ - 2)`. -/
theorem ck_norm_sq_of_bochner {l hess2 : ℝ} (hl : 0 < l) (hbochner : hess2 = l ^ 2 - l) :
    hess2 - l ^ 2 / 2 = l * (l - 2) / 2 ∧
      (2 / Real.sqrt l) ^ 2 * (l * (l - 2) / 2) = 2 * (l - 2) := by
  refine ⟨by rw [hbochner]; ring, ?_⟩
  rw [div_pow, Real.sq_sqrt hl.le]
  field_simp

/-- The conformal Killing multiplier `√(2(λ - 2)/(1 + λ))` on all vector harmonics `ℓ ≥ 1`. -/
def ckMulFull (i : Idx0) : ℝ := Real.sqrt (2 * (lam0 i - 2) / (1 + lam0 i))

/-- **The conformal Killing fields are the `ℓ = 1` vector harmonics**: the multiplier of
`X ↦ (L_X γ)^{TF}` vanishes exactly at `ℓ = 1` (gradient and curl parts, six dimensions). -/
theorem ckMulFull_eq_zero_iff (i : Idx0) : ckMulFull i = 0 ↔ i.1 = 0 := by
  unfold ckMulFull
  have h1 := one_add_lam0_pos i
  have h2 := two_le_lam0 i
  rw [Real.sqrt_eq_zero (div_nonneg (by linarith) h1.le), div_eq_zero_iff,
    or_iff_left h1.ne']
  constructor
  · intro h
    have h' : lam0 i = 2 := by linarith
    unfold lam0 at h'
    have hn : (0 : ℝ) ≤ i.1 := i.1.cast_nonneg
    have : (i.1 : ℝ) = 0 := by nlinarith
    exact_mod_cast this
  · intro h
    unfold lam0
    rw [h]
    norm_num

/-- The conformal Killing multiplier `√(2(λ - 2)/(1 + λ))` on `W6^{s+1} → Htf^s`. -/
def ckMul (i : Idx2) : ℝ := Real.sqrt (2 * (lam2 i - 2) / (1 + lam2 i))

/-- Its inverse `√((1 + λ)/(2(λ - 2)))`. -/
def ckInvMul (i : Idx2) : ℝ := Real.sqrt ((1 + lam2 i) / (2 * (lam2 i - 2)))

lemma abs_ckMul_le (i : Idx2) : |ckMul i| ≤ Real.sqrt 2 := by
  rw [ckMul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h6 := six_le_lam2 i
  exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ (by linarith)]; linarith)

lemma abs_ckInvMul_le (i : Idx2) : |ckInvMul i| ≤ 1 := by
  rw [ckInvMul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  have h6 := six_le_lam2 i
  rw [div_le_one (by linarith)]; linarith

lemma ckMul_mul_ckInvMul (i : Idx2) : ckMul i * ckInvMul i = 1 := by
  have h6 := six_le_lam2 i
  have ha : 0 < 2 * (lam2 i - 2) / (1 + lam2 i) := div_pos (by linarith) (by linarith)
  rw [ckMul, ckInvMul, ← Real.sqrt_mul ha.le]
  rw [show 2 * (lam2 i - 2) / (1 + lam2 i) * ((1 + lam2 i) / (2 * (lam2 i - 2))) = 1 by
    have : lam2 i - 2 ≠ 0 := by linarith
    have : 1 + lam2 i ≠ 0 := by linarith
    field_simp, Real.sqrt_one]

/-- **The conformal Killing operator** `X ↦ (L_X γ)^{TF}`, `W6^{s+1} → Htf^s`. -/
def ckOp (s : ℝ) : W6 (s + 1) →L[ℝ] Htf s :=
  (diag ckMul (Real.sqrt_nonneg _) abs_ckMul_le).prodMap
    (diag ckMul (Real.sqrt_nonneg _) abs_ckMul_le)

/-- **Its inverse** `Htf^s → W6^{s+1}`, gaining one derivative. -/
def ckInv (s : ℝ) : Htf s →L[ℝ] W6 (s + 1) :=
  (diag ckInvMul zero_le_one abs_ckInvMul_le).prodMap
    (diag ckInvMul zero_le_one abs_ckInvMul_le)

theorem ckInv_ckOp (s : ℝ) (X : W6 (s + 1)) : ckInv s (ckOp s X) = X := by
  refine Prod.ext ?_ ?_ <;> ext i
  · show ckInvMul i * (ckMul i * X.1 i) = X.1 i
    rw [← mul_assoc, mul_comm (ckInvMul i), ckMul_mul_ckInvMul, one_mul]
  · show ckInvMul i * (ckMul i * X.2 i) = X.2 i
    rw [← mul_assoc, mul_comm (ckInvMul i), ckMul_mul_ckInvMul, one_mul]

theorem ckOp_ckInv (s : ℝ) (T : Htf s) : ckOp s (ckInv s T) = T := by
  refine Prod.ext ?_ ?_ <;> ext i
  · show ckMul i * (ckInvMul i * T.1 i) = T.1 i
    rw [← mul_assoc, ckMul_mul_ckInvMul, one_mul]
  · show ckMul i * (ckInvMul i * T.2 i) = T.2 i
    rw [← mul_assoc, ckMul_mul_ckInvMul, one_mul]

lemma norm_prodMap_diag_le {m : Idx2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hm : ∀ i, |m i| ≤ M) :
    ‖(diag m hM hm).prodMap (diag m hM hm)‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun p => ?_
  show max ‖diag m hM hm p.1‖ ‖diag m hM hm p.2‖ ≤ M * max ‖p.1‖ ‖p.2‖
  rw [mul_max_of_nonneg _ _ hM]
  exact max_le_max ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_diag_le _ _ _) (norm_nonneg _)))
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_diag_le _ _ _) (norm_nonneg _)))

theorem norm_ckInv_le (s : ℝ) : ‖ckInv s‖ ≤ 1 := norm_prodMap_diag_le _ _

theorem norm_ckOp_le (s : ℝ) : ‖ckOp s‖ ≤ Real.sqrt 2 := norm_prodMap_diag_le _ _

/-! ## 4. The linearization of the uniformization map -/

/-- The divergence multiplier `-√(λ/(1+λ))` on `W6^{s+1} → H^s` (gradient part only). -/
def div2Mul (i : Idx2) : ℝ := -Real.sqrt (lam2 i / (1 + lam2 i))

lemma abs_div2Mul_le (i : Idx2) : |div2Mul i| ≤ 1 := by
  rw [div2Mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one,
    div_le_one (by linarith [lam2_pos i])]
  linarith

/-- **The divergence `W6^{s+1} → H^s`**: `div (∑ a ∇Y/√λ + b ⋆∇Y/√λ) = -∑ √λ a Y`, a function
without harmonics of degree `≤ 1`. -/
def divW (s : ℝ) : W6 (s + 1) →L[ℝ] Hs s :=
  (extendL2 up2_injective).comp
    ((diag div2Mul zero_le_one abs_div2Mul_le).comp (ContinuousLinearMap.fst ℝ _ _))

theorem norm_divW_le (s : ℝ) : ‖divW s‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (norm_extendL2_le _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (opNorm_diag_le _ _ _) (ContinuousLinearMap.norm_fst_le _ _ _)
      (norm_nonneg _) zero_le_one)) (norm_nonneg _) zero_le_one).trans ?_
  norm_num

/-- **The linearization of `(λ, X) ↦ e^{2λ}(exp X)^*γ` at `(0, 0)`**, in (trace, trace-free)
form: `(λ̇, Ẋ) ↦ (4λ̇ + 2 div Ẋ, (L_Ẋ γ)^{TF})` (`tr_γ(2λ̇γ + L_Ẋγ) = 4λ̇ + 2 div Ẋ`). -/
def confLin (s : ℝ) : Hs s × W6 (s + 1) →L[ℝ] Hs s × Htf s :=
  ((4 : ℝ) • ContinuousLinearMap.fst ℝ (Hs s) (W6 (s + 1)) +
      (2 : ℝ) • (divW s).comp (ContinuousLinearMap.snd ℝ (Hs s) (W6 (s + 1)))).prod
    ((ckOp s).comp (ContinuousLinearMap.snd ℝ (Hs s) (W6 (s + 1))))

lemma confLin_apply (s : ℝ) (l : Hs s) (X : W6 (s + 1)) :
    confLin s (l, X) = ((4 : ℝ) • l + (2 : ℝ) • divW s X, ckOp s X) := rfl

/-- **The inverse of the linearization**: `X = ckInv T`, `λ̇ = (τ - 2 div X)/4`. -/
def confLinInv (s : ℝ) : Hs s × Htf s →L[ℝ] Hs s × W6 (s + 1) :=
  ((1 / 4 : ℝ) • (ContinuousLinearMap.fst ℝ (Hs s) (Htf s) -
      (2 : ℝ) • (divW s).comp ((ckInv s).comp (ContinuousLinearMap.snd ℝ (Hs s) (Htf s))))).prod
    ((ckInv s).comp (ContinuousLinearMap.snd ℝ (Hs s) (Htf s)))

lemma confLinInv_apply (s : ℝ) (τ : Hs s) (T : Htf s) :
    confLinInv s (τ, T) =
      ((1 / 4 : ℝ) • (τ - (2 : ℝ) • divW s (ckInv s T)), ckInv s T) := rfl

theorem confLinInv_confLin (s : ℝ) (x : Hs s × W6 (s + 1)) :
    confLinInv s (confLin s x) = x := by
  obtain ⟨l, X⟩ := x
  rw [confLin_apply, confLinInv_apply, ckInv_ckOp]
  refine Prod.ext ?_ rfl
  show (1 / 4 : ℝ) • ((4 : ℝ) • l + (2 : ℝ) • divW s X - (2 : ℝ) • divW s X) = l
  rw [add_sub_cancel_right, smul_smul]
  norm_num

theorem confLin_confLinInv (s : ℝ) (y : Hs s × Htf s) :
    confLin s (confLinInv s y) = y := by
  obtain ⟨τ, T⟩ := y
  rw [confLinInv_apply, confLin_apply, ckOp_ckInv]
  refine Prod.ext ?_ rfl
  show (4 : ℝ) • ((1 / 4 : ℝ) • (τ - (2 : ℝ) • divW s (ckInv s T))) +
    (2 : ℝ) • divW s (ckInv s T) = τ
  rw [smul_smul]
  norm_num

/-- **The linear content of `lem:unif`**: the linearization of the uniformization map is a
continuous linear isomorphism `H^s × W6^{s+1} ≃L H^s × Htf^s`. -/
def confLinEquiv (s : ℝ) : (Hs s × W6 (s + 1)) ≃L[ℝ] (Hs s × Htf s) :=
  ContinuousLinearEquiv.equivOfInverse (confLin s) (confLinInv s) (confLinInv_confLin s)
    (confLin_confLinInv s)

lemma confLinEquiv_coe (s : ℝ) :
    ((confLinEquiv s : (Hs s × W6 (s + 1)) →L[ℝ] (Hs s × Htf s))) = confLin s := rfl

lemma confLinEquiv_symm_coe (s : ℝ) :
    (((confLinEquiv s).symm : (Hs s × Htf s) →L[ℝ] (Hs s × W6 (s + 1)))) = confLinInv s := rfl

/-- **The constant of `lem:unif` at the linear level**: `‖(λ̇, Ẋ)‖ ≤ ‖2λ̇γ + L_Ẋγ‖`. -/
theorem norm_confLinInv_le (s : ℝ) : ‖confLinInv s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  obtain ⟨τ, T⟩ := y
  rw [confLinInv_apply, one_mul, Prod.norm_def, Prod.norm_def]
  have hT : ‖ckInv s T‖ ≤ ‖T‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_ckInv_le s) (norm_nonneg _))).trans (le_of_eq (one_mul _))
  have hd : ‖divW s (ckInv s T)‖ ≤ ‖T‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_divW_le s) (norm_nonneg _))).trans
      ((one_mul _).le.trans hT)
  refine max_le ?_ (hT.trans (le_max_right _ _))
  calc ‖(1 / 4 : ℝ) • (τ - (2 : ℝ) • divW s (ckInv s T))‖
      ≤ 1 / 4 * (‖τ‖ + 2 * ‖divW s (ckInv s T)‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by norm_num)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ 1 / 4 * (max ‖τ‖ ‖T‖ + 2 * max ‖τ‖ ‖T‖) := by
        gcongr
        · exact le_max_left _ _
        · exact hd.trans (le_max_right _ _)
    _ ≤ max ‖τ‖ ‖T‖ := by nlinarith [le_max_left ‖τ‖ ‖T‖, norm_nonneg τ]

/-! ## 5. Duality and the dual-norm estimates -/

/-- **The `H^{-s}`–`H^s` pairing** `⟨f, g⟩ = ∑ c_ℓm(f) c_ℓm(g)` (the `L²` pairing of the
underlying functions). -/
def dualPair (s : ℝ) (f : Hs (-s)) (g : Hs s) : ℝ := ∑' i, coeff (-s) f i * coeff s g i

/-- The pairing is the `ℓ²` inner product of the normalized coefficients. -/
theorem dualPair_eq_inner (s : ℝ) (f : Hs (-s)) (g : Hs s) :
    dualPair s f g = inner ℝ f g := by
  rw [dualPair, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  have h := rpow_mul_rpow_neg (one_add_lam_pos i) (s / 2)
  have e : -(-s / 2) = s / 2 := by ring
  simp only [coeff, e, RCLike.inner_apply, conj_trivial]
  linear_combination (f i * g i) * h

/-- **The dual-norm estimate** `|⟨f, g⟩| ≤ ‖f‖_{H^{-s}} ‖g‖_{H^s}`. -/
theorem abs_dualPair_le (s : ℝ) (f : Hs (-s)) (g : Hs s) : |dualPair s f g| ≤ ‖f‖ * ‖g‖ := by
  rw [dualPair_eq_inner]; exact abs_real_inner_le_norm f g

lemma dualPair_sub_left (s : ℝ) (f f' : Hs (-s)) (g : Hs s) :
    dualPair s (f - f') g = dualPair s f g - dualPair s f' g := by
  simp only [dualPair_eq_inner, inner_sub_left]

lemma dualPair_smul_left (s : ℝ) (r : ℝ) (f : Hs (-s)) (g : Hs s) :
    dualPair s (r • f) g = r * dualPair s f g := by
  simp only [dualPair_eq_inner, real_inner_smul_left]

lemma dualPair_sub_right (s : ℝ) (f : Hs (-s)) (g g' : Hs s) :
    dualPair s f (g - g') = dualPair s f g - dualPair s f g' := by
  simp only [dualPair_eq_inner, inner_sub_right]

/-- **`‖div w‖_{H^s} ≤ ‖w‖_{H^{s+1}}`**; at `s = -1` this is `‖div w‖_{H^{-1}} ≤ ‖w‖_{L²}`, the
bound `‖dv_h w‖_{𝒳'} ≤ C 𝖶` of the proof of `thm:bondi` for the round volume form. -/
theorem norm_div_le (s : ℝ) (X : Hvec (s + 1)) : ‖((hodgeInv s).symm X).1‖ ≤ ‖X‖ := by
  refine (norm_fst_le _).trans ?_
  have h := ContinuousLinearMap.le_opNorm
    ((hodgeInv s).symm : Hvec (s + 1) →L[ℝ] H0 s × H0 s) X
  exact h.trans ((mul_le_mul_of_nonneg_right (norm_hodgeInv_symm_le s) (norm_nonneg _)).trans
    (le_of_eq (one_mul _)))

/-- The double-divergence multiplier `√(λ(λ-2)/2)/(1+λ)` on `E`-type tensors,
`Htf^s → H^{s-2}` (`D^A D^B (∇²Y)^{TF} = λ(λ-2)Y/2`; the `B`-type part is divergence free). -/
def ddivMul (i : Idx2) : ℝ := Real.sqrt (lam2 i * (lam2 i - 2) / 2) / (1 + lam2 i)

lemma abs_ddivMul_le (i : Idx2) : |ddivMul i| ≤ 1 := by
  have h6 := six_le_lam2 i
  have hp : 0 < 1 + lam2 i := by linarith
  rw [ddivMul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hp.le), div_le_one hp,
    Real.sqrt_le_left (by linarith)]
  nlinarith

/-- **The double divergence `D^A D^B : Htf^s → H^{s-2}`** of trace-free symmetric tensors. -/
def ddiv (s : ℝ) : Htf s →L[ℝ] Hs (s - 2) :=
  (extendL2 up2_injective).comp
    ((diag ddivMul zero_le_one abs_ddivMul_le).comp (ContinuousLinearMap.fst ℝ _ _))

/-- Functions with harmonics of degree `≤ 1` only, such as the components of `𝐥 = (1, 𝐧)`. -/
def IsLowMode {s : ℝ} (φ : Hs s) : Prop := ∀ i : Idx, 2 ≤ i.1 → φ i = 0

/-- **The double divergence of a trace-free tensor has no harmonics of degree `≤ 1`**: it pairs
to zero with every low-mode function (the Hessian of each component of `𝐥` is pure trace). -/
theorem dualPair_ddiv_eq_zero (s : ℝ) (T : Htf (2 - s)) {φ : Hs s} (hφ : IsLowMode φ) :
    dualPair s (ddiv (2 - s) T) φ = 0 := by
  rw [dualPair_eq_inner, lp.inner_eq_tsum]
  refine (tsum_congr fun y => ?_).trans tsum_zero
  rw [RCLike.inner_apply, conj_trivial]
  by_cases hy : 2 ≤ y.1
  · rw [hφ y hy, zero_mul]
  · have hn : ¬ ∃ i, up2 i = y := fun h => hy ((exists_up2_iff y).1 h)
    have : ddiv (2 - s) T y = 0 := extendL2_apply_of_notMem up2_injective _ hn
    rw [this, mul_zero]

/-- **The first-moment curvature bound (proof of `thm:bondi`).** If
`‖K_h - 1 - ½ D^A D^B ĥ_AB‖_{H^{-s}} ≤ C 𝖧²` (`eq:dual`) and `φ` has harmonics of degree `≤ 1`,
then `|⟨φ(K_h - 1)⟩| ≤ ‖φ‖_{H^s} C 𝖧²`. -/
theorem first_moment_bound (s : ℝ) {Km1 : Hs (-s)} (hhat : Htf (2 - s)) {φ : Hs s}
    (hφ : IsLowMode φ) {C H : ℝ}
    (hdual : ‖Km1 - (1 / 2 : ℝ) • (show Hs (-s) from ddiv (2 - s) hhat)‖ ≤ C * H ^ 2) :
    |dualPair s Km1 φ| ≤ ‖φ‖ * (C * H ^ 2) := by
  have hsplit : dualPair s Km1 φ =
      dualPair s (Km1 - (1 / 2 : ℝ) • (show Hs (-s) from ddiv (2 - s) hhat)) φ := by
    rw [dualPair_sub_left, dualPair_smul_left]
    have h0 : dualPair s (show Hs (-s) from ddiv (2 - s) hhat) φ = 0 :=
      dualPair_ddiv_eq_zero s hhat hφ
    rw [h0, mul_zero, sub_zero]
  rw [hsplit]
  refine (abs_dualPair_le s _ φ).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hdual (norm_nonneg _)

end

end NullPenrose.Uniformization
