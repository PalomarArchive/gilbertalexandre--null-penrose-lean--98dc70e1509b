module

public import Mathlib

/-!
# Spectral Sobolev spaces on `𝕊²`, Hodge inversion and Rellich compactness

The analytic input of the nonzero-impact fit (`eq:fit`) is the solvability of
`div X = F`, `curl X = C` for mean-zero `F, C` on the sky, with a gain of one derivative, and
the compactness of the Sobolev embeddings. On `𝕊²` both are spectral statements about the
eigenvalues `λ_ℓ = ℓ(ℓ+1)` of `-Δ` on the spherical harmonics `Y_ℓm`, `m ∈ Fin (2ℓ+1)`.

* **Sobolev spaces.** `H^s(𝕊²)` (`Hs s`) is realized as `ℓ²` over the harmonic indices
  `Idx = Σ ℓ, Fin (2ℓ+1)` through the normalized coefficients `(1+λ_ℓ)^{s/2} c_ℓm`; the
  coefficient map is `coeff s`, and `norm_sq_eq` identifies the norm with the weighted norm
  `∑ (1+λ_ℓ)^s |c_ℓm|²`. The inclusion `H^s ↪ H^{s'}` (`incl`, `s' ≤ s`) is the identity on
  coefficients (`coeff_incl`).
* **Rellich–Kondrachov** (`compact_embedding_Hs`). For `s' < s` the finite-rank truncations
  `P_N` to `ℓ ≤ N` satisfy `‖ι - P_N‖ ≤ (1 + (N+1)(N+2))^{-(s-s')/2} → 0`
  (`norm_incl_sub_trunc_le`, `tendsto_trunc`), so `ι` is a compact operator.
* **Hodge inversion** (`hodgeInv`). Mean-zero functions live on `Idx0` (`ℓ ≥ 1`, `λ ≥ 2`), and
  a vector field is `X = ∑ a ∇Y/√λ + b ⋆∇Y/√λ` with coefficients `(a, b)` (`Hvec`), so
  `div X = -∑ √λ a Y`, `curl X = -∑ √λ b Y` (`divC`, `curlC`). `hodgeInv s` is a continuous
  linear isomorphism `H^s_0 × H^s_0 ≃L H^{s+1}_vec` with `‖hodgeInv‖ ≤ √(3/2)` and
  `‖hodgeInv⁻¹‖ ≤ 1` (`(1+λ)/λ ≤ 3/2` for `λ ≥ 2`), and `div`, `curl` of `hodgeInv (F, C)`
  recover `F`, `C` (`div_hodgeInv`, `curl_hodgeInv`).
* **Sobolev evaluation** (`summable_weight`, `evalCLM`, `sobolev_eval`). For `s > k + 1`,
  `∑_{ℓ,m} (1+λ_ℓ)^{k-s} < ∞`, so by Cauchy–Schwarz every family `Y_ℓm` with
  `|Y_ℓm| ≤ (1+λ_ℓ)^{k/2}` (the normalized `C^k` size of the harmonics) gives an absolutely
  convergent series `∑ c_ℓm Y_ℓm` bounded by `(∑ (1+λ)^{k-s})^{1/2} ‖u‖_{H^s}`.
-/

@[expose] public section

namespace NullPenrose.SphericalHodge

noncomputable section

open Filter Topology

/-! ## 1. Diagonal multipliers on `ℓ²` -/

section Diag

variable {ι : Type*}

/-- `ℓ²(ι)`. -/
abbrev L2 (ι : Type*) := lp (fun _ : ι => ℝ) 2

lemma two_ne_zero_ennreal : (2 : ENNReal) ≠ 0 := by norm_num

/-- The coefficientwise product `(m_i c_i)` of an `ℓ²` sequence with a bounded sequence. -/
def diagFun (m : ι → ℝ) {M : ℝ} (hm : ∀ i, |m i| ≤ M) (c : L2 ι) : L2 ι :=
  ⟨fun i => m i * c i, ((lp.memℓp c).const_smul M).mono' fun i => by
    have hM : 0 ≤ M := le_trans (abs_nonneg _) (hm i)
    simp only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hm i) (abs_nonneg _)⟩

lemma diagFun_apply (m : ι → ℝ) {M : ℝ} (hm : ∀ i, |m i| ≤ M) (c : L2 ι) (i : ι) :
    diagFun m hm c i = m i * c i := rfl

lemma norm_diagFun_le (m : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ i, |m i| ≤ M) (c : L2 ι) :
    ‖diagFun m hm c‖ ≤ M * ‖c‖ := by
  have h : ‖diagFun m hm c‖ ≤ ‖M • c‖ := lp.norm_mono two_ne_zero_ennreal fun i => by
    rw [diagFun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hm i) (abs_nonneg _)
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM] at h

/-- **The diagonal operator** `diag m : c ↦ (m_i c_i)` on `ℓ²`, of norm at most `M`. -/
def diag (m : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ i, |m i| ≤ M) : L2 ι →L[ℝ] L2 ι :=
  LinearMap.mkContinuous
    { toFun := diagFun m hm
      map_add' := fun c d => by
        ext i
        simp only [diagFun_apply, lp.coeFn_add, Pi.add_apply]
        ring
      map_smul' := fun r c => by
        ext i
        simp only [diagFun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    M (norm_diagFun_le m hM hm)

lemma diag_apply (m : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ i, |m i| ≤ M) (c : L2 ι) (i : ι) :
    diag m hM hm c i = m i * c i := rfl

lemma opNorm_diag_le (m : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ i, |m i| ≤ M) :
    ‖diag m hM hm‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (norm_diagFun_le m hM hm)

/-- A continuous linear map on `ℓ²` acting coefficientwise by a sequence bounded by `ε` has norm
at most `ε`. -/
lemma opNorm_le_of_coeff {A : L2 ι →L[ℝ] L2 ι} {m : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ c i, A c i = m i * c i) (hm : ∀ i, |m i| ≤ ε) : ‖A‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun c => ?_
  have h : ‖A c‖ ≤ ‖ε • c‖ := lp.norm_mono two_ne_zero_ennreal fun i => by
    rw [hA, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_right (hm i) (abs_nonneg _)
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε] at h

/-! ### Finitely supported multipliers are compact -/

/-- Restriction of an `ℓ²` sequence to the coordinates in a finite set. -/
def restr (F : Finset ι) : L2 ι →L[ℝ] (F → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun c j => c j
      map_add' := fun c d => by funext j; simp
      map_smul' := fun r c => by funext j; simp }
    1 fun c => by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun j => ?_
      exact lp.norm_apply_le_norm two_ne_zero_ennreal c j

variable [DecidableEq ι]

/-- Extension by zero from a finite set of coordinates, scaled by `m`. -/
def extend (F : Finset ι) (m : ι → ℝ) : (F → ℝ) →L[ℝ] L2 ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ j ∈ F, lp.single 2 j (m j * (if h : j ∈ F then v ⟨j, h⟩ else 0))
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← lp.single_add]
        congr 1
        simp only [hj, ↓reduceDIte, Pi.add_apply]
        ring
      map_smul' := fun r v => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← lp.single_smul]
        congr 1
        simp only [hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        ring }

lemma extend_restr_apply (F : Finset ι) (m : ι → ℝ) (c : L2 ι) (i : ι) :
    extend F m (restr F c) i = if i ∈ F then m i * c i else 0 := by
  have h : extend F m (restr F c) =
      ∑ j ∈ F, lp.single 2 j (m j * (if h : j ∈ F then c j else 0)) := by
    show ∑ j ∈ F, lp.single 2 j (m j * (if h : j ∈ F then (restr F c) ⟨j, h⟩ else 0)) = _
    rfl
  rw [h, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single]
  rw [Finset.sum_pi_single]
  split_ifs with h1 <;> simp

/-- **A diagonal operator supported on finitely many coordinates is compact**: it factors through
the finite-dimensional space `F → ℝ`. -/
lemma isCompactOperator_of_finite_support (F : Finset ι) (m : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, |m i| ≤ M) (hF : ∀ i, i ∉ F → m i = 0) :
    IsCompactOperator (diag m hM hm) := by
  have e : ⇑(diag m hM hm) = ⇑(extend F m) ∘ ⇑(restr F) := by
    funext c
    ext i
    rw [Function.comp_apply, extend_restr_apply, diag_apply]
    split_ifs with h
    · rfl
    · rw [hF i h, zero_mul]
  rw [e]
  exact (isCompactOperator_of_locallyCompactSpace_rng (extend F m)).comp_clm (restr F)

end Diag

/-! ## 2. Spherical-harmonic indices and the Sobolev spaces `H^s(𝕊²)` -/

/-- Spherical-harmonic indices `(ℓ, m)`, `m ∈ Fin (2ℓ+1)`. -/
abbrev Idx := Σ ℓ : ℕ, Fin (2 * ℓ + 1)

/-- The eigenvalue `λ_ℓ = ℓ(ℓ+1)` of `-Δ_{𝕊²}` on `Y_ℓm`. -/
def lam (i : Idx) : ℝ := (i.1 : ℝ) * ((i.1 : ℝ) + 1)

lemma lam_nonneg (i : Idx) : 0 ≤ lam i := by unfold lam; positivity

lemma one_add_lam_pos (i : Idx) : 0 < 1 + lam i := by linarith [lam_nonneg i]

lemma one_le_one_add_lam (i : Idx) : 1 ≤ 1 + lam i := by linarith [lam_nonneg i]

/-- **`H^s(𝕊²)`**, realized as `ℓ²(Idx)` through the normalized coefficients
`(1+λ_ℓ)^{s/2} c_ℓm` of `u = ∑ c_ℓm Y_ℓm`. -/
abbrev Hs (_s : ℝ) := L2 Idx

/-- The spherical-harmonic coefficient `c_ℓm` of `u ∈ H^s`. -/
def coeff (s : ℝ) (u : Hs s) (i : Idx) : ℝ := (1 + lam i) ^ (-(s / 2)) * u i

lemma rpow_mul_rpow_neg_half_sq {x : ℝ} (hx : 0 < x) (s : ℝ) :
    x ^ s * (x ^ (-(s / 2))) ^ 2 = 1 := by
  rw [sq, ← Real.rpow_add hx, ← Real.rpow_add hx]
  rw [show s + (-(s / 2) + -(s / 2)) = 0 by ring, Real.rpow_zero]

/-- **The Sobolev norm.** `‖u‖²_{H^s} = ∑ (1+λ_ℓ)^s |c_ℓm|²`. -/
theorem norm_sq_eq (s : ℝ) (u : Hs s) :
    ‖u‖ ^ 2 = ∑' i, (1 + lam i) ^ s * coeff s u i ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  rw [h]
  congr 1
  funext i
  unfold coeff
  rw [mul_pow, ← mul_assoc, rpow_mul_rpow_neg_half_sq (one_add_lam_pos i), one_mul]

/-! ### The inclusion `H^s ↪ H^{s'}` -/

/-- The multiplier `(1+λ)^{-(s-s')/2}` of `H^s ↪ H^{s'}` on normalized coefficients. -/
def inclMul (s s' : ℝ) (i : Idx) : ℝ := (1 + lam i) ^ (-((s - s') / 2))

lemma inclMul_nonneg (s s' : ℝ) (i : Idx) : 0 ≤ inclMul s s' i :=
  Real.rpow_nonneg (one_add_lam_pos i).le _

lemma abs_inclMul_le {s s' : ℝ} (h : s' ≤ s) (i : Idx) : |inclMul s s' i| ≤ 1 := by
  rw [abs_of_nonneg (inclMul_nonneg s s' i)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_lam i) (by linarith)

/-- **The inclusion `H^s ↪ H^{s'}`**, `s' ≤ s`. -/
def incl (s s' : ℝ) (h : s' ≤ s) : Hs s →L[ℝ] Hs s' :=
  diag (inclMul s s') zero_le_one (abs_inclMul_le h)

/-- The inclusion is the identity on spherical-harmonic coefficients. -/
theorem coeff_incl {s s' : ℝ} (h : s' ≤ s) (u : Hs s) (i : Idx) :
    coeff s' (incl s s' h u) i = coeff s u i := by
  unfold coeff
  rw [show incl s s' h u i = inclMul s s' i * u i from rfl, inclMul, ← mul_assoc,
    ← Real.rpow_add (one_add_lam_pos i)]
  congr 2
  ring

lemma norm_incl_le {s s' : ℝ} (h : s' ≤ s) : ‖incl s s' h‖ ≤ 1 :=
  opNorm_diag_le _ zero_le_one _

/-! ### Truncations and the Rellich–Kondrachov theorem -/

/-- The finite set of indices with `ℓ ≤ N`. -/
def lowIdx (N : ℕ) : Finset Idx := (Finset.range (N + 1)).sigma fun _ => Finset.univ

lemma mem_lowIdx {N : ℕ} {i : Idx} : i ∈ lowIdx N ↔ i.1 ≤ N := by
  simp [lowIdx]

/-- The truncation multiplier: `inclMul` on `ℓ ≤ N`, zero beyond. -/
def truncMul (s s' : ℝ) (N : ℕ) (i : Idx) : ℝ := if i.1 ≤ N then inclMul s s' i else 0

lemma abs_truncMul_le {s s' : ℝ} (h : s' ≤ s) (N : ℕ) (i : Idx) : |truncMul s s' N i| ≤ 1 := by
  unfold truncMul
  split_ifs
  · exact abs_inclMul_le h i
  · simp

/-- **The finite-rank truncation `P_N : H^s → H^{s'}`** to the harmonics of degree `ℓ ≤ N`. -/
def trunc (s s' : ℝ) (h : s' ≤ s) (N : ℕ) : Hs s →L[ℝ] Hs s' :=
  diag (truncMul s s' N) zero_le_one (abs_truncMul_le h N)

lemma isCompactOperator_trunc {s s' : ℝ} (h : s' ≤ s) (N : ℕ) :
    IsCompactOperator (trunc s s' h N) :=
  isCompactOperator_of_finite_support (lowIdx N) _ zero_le_one _ fun i hi => by
    rw [mem_lowIdx] at hi
    simp [truncMul, hi]

/-- The tail rate `(1 + (N+1)(N+2))^{-(s-s')/2}`. -/
def tailRate (s s' : ℝ) (N : ℕ) : ℝ := (1 + ((N : ℝ) + 1) * ((N : ℝ) + 2)) ^ (-((s - s') / 2))

/-- **`‖ι - P_N‖ ≤ (1 + (N+1)(N+2))^{-(s-s')/2}`**: beyond the truncation `λ_ℓ ≥ (N+1)(N+2)`. -/
theorem norm_incl_sub_trunc_le {s s' : ℝ} (h : s' < s) (N : ℕ) :
    ‖incl s s' h.le - trunc s s' h.le N‖ ≤ tailRate s s' N := by
  have hpos : 0 < 1 + ((N : ℝ) + 1) * ((N : ℝ) + 2) := by positivity
  refine opNorm_le_of_coeff (m := fun i => if i.1 ≤ N then 0 else inclMul s s' i)
    (Real.rpow_nonneg hpos.le _) (fun c i => ?_) (fun i => ?_)
  · rw [show (incl s s' h.le - trunc s s' h.le N) c = incl s s' h.le c - trunc s s' h.le N c
      from rfl, lp.coeFn_sub, Pi.sub_apply]
    show inclMul s s' i * c i - truncMul s s' N i * c i = _
    unfold truncMul
    split_ifs <;> ring
  · split_ifs with hi
    · rw [abs_zero]; exact Real.rpow_nonneg hpos.le _
    · rw [abs_of_nonneg (inclMul_nonneg s s' i)]
      unfold inclMul tailRate
      apply Real.rpow_le_rpow_of_nonpos hpos _ (by linarith)
      have hl : (N : ℝ) + 1 ≤ i.1 := by
        have : N + 1 ≤ i.1 := by omega
        exact_mod_cast this
      unfold lam
      nlinarith

lemma tendsto_tailRate {s s' : ℝ} (h : s' < s) : Tendsto (tailRate s s') atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 1 + ((N : ℝ) + 1) * ((N : ℝ) + 2)) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) tendsto_natCast_atTop_atTop
    nlinarith [(N.cast_nonneg : (0:ℝ) ≤ N)]
  exact (tendsto_rpow_neg_atTop (by linarith : 0 < (s - s') / 2)).comp h1

/-- `P_N → ι` in operator norm. -/
theorem tendsto_trunc {s s' : ℝ} (h : s' < s) :
    Tendsto (trunc s s' h.le) atTop (𝓝 (incl s s' h.le)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (tendsto_tailRate h)
  rw [norm_sub_rev]
  exact norm_incl_sub_trunc_le h N

/-- **Rellich–Kondrachov on `𝕊²`.** For `s' < s` the inclusion `H^s ↪ H^{s'}` is compact, as the
operator-norm limit of the finite-rank truncations `P_N`. -/
theorem compact_embedding_Hs {s s' : ℝ} (h : s' < s) : IsCompactOperator (incl s s' h.le) :=
  isCompactOperator_of_tendsto (tendsto_trunc h)
    (Eventually.of_forall fun N => isCompactOperator_trunc h.le N)

/-! ## 3. Hodge inversion: `div X = F`, `curl X = C` with a gain of one derivative -/

/-- Mean-zero harmonic indices `(ℓ, m)`, `ℓ = n + 1 ≥ 1`. -/
abbrev Idx0 := Σ n : ℕ, Fin (2 * (n + 1) + 1)

/-- `λ_ℓ = ℓ(ℓ+1) = (n+1)(n+2) ≥ 2` on mean-zero indices. -/
def lam0 (i : Idx0) : ℝ := ((i.1 : ℝ) + 1) * ((i.1 : ℝ) + 2)

lemma two_le_lam0 (i : Idx0) : 2 ≤ lam0 i := by
  unfold lam0; nlinarith [(i.1.cast_nonneg : (0:ℝ) ≤ i.1)]

lemma lam0_pos (i : Idx0) : 0 < lam0 i := by linarith [two_le_lam0 i]

lemma one_add_lam0_pos (i : Idx0) : 0 < 1 + lam0 i := by linarith [two_le_lam0 i]

/-- **`H^s_0(𝕊²)`**, mean-zero functions, through `(1+λ)^{s/2} c_ℓm`, `ℓ ≥ 1`. -/
abbrev H0 (_s : ℝ) := L2 Idx0

/-- **`H^s_vec(𝕊²)`**: a tangent field `X = ∑ a_ℓm ∇Y_ℓm/√λ + b_ℓm ⋆∇Y_ℓm/√λ` (orthonormal vector
harmonics), through `(1+λ)^{s/2}(a, b)`. -/
abbrev Hvec (_s : ℝ) := L2 Idx0 × L2 Idx0

/-- The coefficient `c_ℓm` of a mean-zero function in `H^s_0`. -/
def coeff0 (s : ℝ) (u : H0 s) (i : Idx0) : ℝ := (1 + lam0 i) ^ (-(s / 2)) * u i

/-- `div X` in coefficients: `-√λ a_ℓm` (`Δ Y = -λ Y`). -/
def divC (t : ℝ) (X : Hvec t) (i : Idx0) : ℝ := -Real.sqrt (lam0 i) * coeff0 t X.1 i

/-- `curl X` in coefficients: `-√λ b_ℓm`. -/
def curlC (t : ℝ) (X : Hvec t) (i : Idx0) : ℝ := -Real.sqrt (lam0 i) * coeff0 t X.2 i

/-- The Hodge multiplier `-√((1+λ)/λ)` on normalized coefficients. -/
def hodgeMul (i : Idx0) : ℝ := -Real.sqrt ((1 + lam0 i) / lam0 i)

/-- The divergence multiplier `-√(λ/(1+λ))` on normalized coefficients. -/
def divMul (i : Idx0) : ℝ := -Real.sqrt (lam0 i / (1 + lam0 i))

lemma ratio_le (i : Idx0) : (1 + lam0 i) / lam0 i ≤ 3 / 2 := by
  rw [div_le_iff₀ (lam0_pos i)]; linarith [two_le_lam0 i]

lemma abs_hodgeMul_le (i : Idx0) : |hodgeMul i| ≤ Real.sqrt (3 / 2) := by
  rw [hodgeMul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (ratio_le i)

lemma abs_divMul_le (i : Idx0) : |divMul i| ≤ 1 := by
  rw [divMul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  rw [div_le_one (one_add_lam0_pos i)]; linarith

lemma hodgeMul_mul_divMul (i : Idx0) : hodgeMul i * divMul i = 1 := by
  have h1 := lam0_pos i
  have h2 := one_add_lam0_pos i
  rw [hodgeMul, divMul, neg_mul_neg, ← Real.sqrt_mul (div_nonneg h2.le h1.le)]
  rw [show (1 + lam0 i) / lam0 i * (lam0 i / (1 + lam0 i)) = 1 by field_simp, Real.sqrt_one]

/-- `(F, C) ↦ (a, b)` on normalized coefficients. -/
def hodgeInvL (s : ℝ) : H0 s × H0 s →L[ℝ] Hvec (s + 1) :=
  (diag hodgeMul (Real.sqrt_nonneg _) abs_hodgeMul_le).prodMap
    (diag hodgeMul (Real.sqrt_nonneg _) abs_hodgeMul_le)

/-- `X ↦ (div X, curl X)` on normalized coefficients. -/
def divCurlL (s : ℝ) : Hvec (s + 1) →L[ℝ] H0 s × H0 s :=
  (diag divMul zero_le_one abs_divMul_le).prodMap (diag divMul zero_le_one abs_divMul_le)

lemma divCurl_hodgeInv (s : ℝ) (p : H0 s × H0 s) : divCurlL s (hodgeInvL s p) = p := by
  refine Prod.ext ?_ ?_
  · ext i
    show divMul i * (hodgeMul i * p.1 i) = p.1 i
    rw [← mul_assoc, mul_comm (divMul i), hodgeMul_mul_divMul, one_mul]
  · ext i
    show divMul i * (hodgeMul i * p.2 i) = p.2 i
    rw [← mul_assoc, mul_comm (divMul i), hodgeMul_mul_divMul, one_mul]

lemma hodgeInv_divCurl (s : ℝ) (X : Hvec (s + 1)) : hodgeInvL s (divCurlL s X) = X := by
  refine Prod.ext ?_ ?_
  · ext i
    show hodgeMul i * (divMul i * X.1 i) = X.1 i
    rw [← mul_assoc, hodgeMul_mul_divMul, one_mul]
  · ext i
    show hodgeMul i * (divMul i * X.2 i) = X.2 i
    rw [← mul_assoc, hodgeMul_mul_divMul, one_mul]

/-- **Hodge inversion on `𝕊²`**: `H^s_0 × H^s_0 ≃L H^{s+1}_vec`, `(F, C) ↦ X` with
`div X = F`, `curl X = C`. -/
def hodgeInv (s : ℝ) : (H0 s × H0 s) ≃L[ℝ] Hvec (s + 1) :=
  ContinuousLinearEquiv.equivOfInverse (hodgeInvL s) (divCurlL s) (divCurl_hodgeInv s)
    (hodgeInv_divCurl s)

/-- **The spectral bound** `‖X‖_{H^{s+1}} ≤ √(3/2) ‖(F, C)‖_{H^s}`. -/
theorem norm_hodgeInv_le (s : ℝ) :
    ‖(hodgeInv s : H0 s × H0 s →L[ℝ] Hvec (s + 1))‖ ≤ Real.sqrt (3 / 2) := by
  show ‖hodgeInvL s‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun p => ?_
  show max ‖diag hodgeMul (Real.sqrt_nonneg _) abs_hodgeMul_le p.1‖
    ‖diag hodgeMul (Real.sqrt_nonneg _) abs_hodgeMul_le p.2‖ ≤ Real.sqrt (3 / 2) * max ‖p.1‖ ‖p.2‖
  rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]
  exact max_le_max ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_diag_le _ _ _) (norm_nonneg _)))
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_diag_le _ _ _) (norm_nonneg _)))

/-- The inverse `X ↦ (div X, curl X)` loses one derivative with constant `1`. -/
theorem norm_hodgeInv_symm_le (s : ℝ) :
    ‖((hodgeInv s).symm : Hvec (s + 1) →L[ℝ] H0 s × H0 s)‖ ≤ 1 := by
  show ‖divCurlL s‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_
  show max ‖diag divMul zero_le_one abs_divMul_le X.1‖ ‖diag divMul zero_le_one abs_divMul_le X.2‖
    ≤ 1 * max ‖X.1‖ ‖X.2‖
  rw [one_mul]
  have hd := opNorm_diag_le divMul zero_le_one abs_divMul_le
  exact max_le_max
    (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hd
      (norm_nonneg _))).trans (le_of_eq (one_mul _)))
    (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hd
      (norm_nonneg _))).trans (le_of_eq (one_mul _)))

lemma sqrt_lam0_mul_hodge (s : ℝ) (i : Idx0) :
    -Real.sqrt (lam0 i) * ((1 + lam0 i) ^ (-((s + 1) / 2)) * hodgeMul i) =
      (1 + lam0 i) ^ (-(s / 2)) := by
  have h1 := lam0_pos i
  have h2 := one_add_lam0_pos i
  have hs : Real.sqrt (lam0 i) * Real.sqrt ((1 + lam0 i) / lam0 i) = (1 + lam0 i) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_mul h1.le, show lam0 i * ((1 + lam0 i) / lam0 i) = 1 + lam0 i by field_simp,
      Real.sqrt_eq_rpow]
  rw [hodgeMul, show -Real.sqrt (lam0 i) * ((1 + lam0 i) ^ (-((s + 1) / 2)) *
      -Real.sqrt ((1 + lam0 i) / lam0 i)) =
      (Real.sqrt (lam0 i) * Real.sqrt ((1 + lam0 i) / lam0 i)) *
        (1 + lam0 i) ^ (-((s + 1) / 2)) by ring, hs, ← Real.rpow_add h2]
  congr 1; ring

/-- **`div (hodgeInv (F, C)) = F`.** -/
theorem div_hodgeInv (s : ℝ) (F C : H0 s) (i : Idx0) :
    divC (s + 1) (hodgeInv s (F, C)) i = coeff0 s F i := by
  show -Real.sqrt (lam0 i) * ((1 + lam0 i) ^ (-((s + 1) / 2)) * (hodgeMul i * F i)) =
    (1 + lam0 i) ^ (-(s / 2)) * F i
  rw [← sqrt_lam0_mul_hodge s i]; ring

/-- **`curl (hodgeInv (F, C)) = C`.** -/
theorem curl_hodgeInv (s : ℝ) (F C : H0 s) (i : Idx0) :
    curlC (s + 1) (hodgeInv s (F, C)) i = coeff0 s C i := by
  show -Real.sqrt (lam0 i) * ((1 + lam0 i) ^ (-((s + 1) / 2)) * (hodgeMul i * C i)) =
    (1 + lam0 i) ^ (-(s / 2)) * C i
  rw [← sqrt_lam0_mul_hodge s i]; ring

/-- **Uniqueness**: a field in `H^{s+1}_vec` is determined by its divergence and curl. -/
theorem eq_hodgeInv_of_div_curl (s : ℝ) (X : Hvec (s + 1)) (F C : H0 s)
    (hF : ∀ i, divC (s + 1) X i = coeff0 s F i) (hC : ∀ i, curlC (s + 1) X i = coeff0 s C i) :
    X = hodgeInv s (F, C) := by
  have hdiv : ∀ i, divC (s + 1) X i = divC (s + 1) (hodgeInv s (F, C)) i := fun i => by
    rw [hF, div_hodgeInv]
  have hcurl : ∀ i, curlC (s + 1) X i = curlC (s + 1) (hodgeInv s (F, C)) i := fun i => by
    rw [hC, curl_hodgeInv]
  have hne : ∀ i, -Real.sqrt (lam0 i) * (1 + lam0 i) ^ (-((s + 1) / 2)) ≠ 0 := fun i =>
    mul_ne_zero (neg_ne_zero.2 (Real.sqrt_pos.2 (lam0_pos i)).ne')
      (Real.rpow_pos_of_pos (one_add_lam0_pos i) _).ne'
  refine Prod.ext ?_ ?_ <;> ext i
  · have h := hdiv i
    simp only [divC, coeff0, ← mul_assoc] at h
    exact mul_left_cancel₀ (hne i) h
  · have h := hcurl i
    simp only [curlC, coeff0, ← mul_assoc] at h
    exact mul_left_cancel₀ (hne i) h

/-! ## 4. Sobolev evaluation `H^s ↪ C^k` for `s > k + 1` -/

lemma summable_shift_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hp)
  refine h.congr fun n => ?_
  rw [Real.rpow_neg (by positivity)]
  push_cast
  ring_nf

/-- The degree-`ℓ` multiplicity bound `(2ℓ+1)(1+λ_ℓ)^{-t} ≤ 4 · 2^{2t} (ℓ+1)^{-(2t-1)}`. -/
lemma fiber_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (2 * (n : ℝ) + 1) * (1 + (n : ℝ) * ((n : ℝ) + 1)) ^ (-t) ≤
      4 * 2 ^ (2 * t) * ((n : ℝ) + 1) ^ (-(2 * t - 1)) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  set y : ℝ := ((n : ℝ) + 1) / 2 with hy
  have hy0 : 0 < y := by positivity
  have hbase : y ^ 2 ≤ 1 + (n : ℝ) * ((n : ℝ) + 1) := by rw [hy]; nlinarith
  have h1 : (1 + (n : ℝ) * ((n : ℝ) + 1)) ^ (-t) ≤ (y ^ 2) ^ (-t) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
  have h2 : (y ^ 2) ^ (-t) = y ^ (-(2 * t)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; congr 1; push_cast; ring
  have h3 : 2 * (n : ℝ) + 1 ≤ 4 * y := by rw [hy]; linarith
  have h4 : y * y ^ (-(2 * t)) = y ^ (-(2 * t - 1)) := by
    rw [show -(2 * t - 1) = 1 + -(2 * t) by ring, Real.rpow_add hy0, Real.rpow_one]
  have h5 : y ^ (-(2 * t - 1)) = 2 ^ (2 * t - 1) * ((n : ℝ) + 1) ^ (-(2 * t - 1)) := by
    rw [hy, Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  have h6 : (2 : ℝ) ^ (2 * t - 1) ≤ 2 ^ (2 * t) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc (2 * (n : ℝ) + 1) * (1 + (n : ℝ) * ((n : ℝ) + 1)) ^ (-t)
      ≤ (4 * y) * y ^ (-(2 * t)) :=
        mul_le_mul h3 (h1.trans h2.le) (by positivity) (by positivity)
    _ = 4 * (2 ^ (2 * t - 1) * ((n : ℝ) + 1) ^ (-(2 * t - 1))) := by
        rw [mul_assoc, h4, h5]
    _ ≤ 4 * (2 ^ (2 * t) * ((n : ℝ) + 1) ^ (-(2 * t - 1))) := by
        gcongr
    _ = 4 * 2 ^ (2 * t) * ((n : ℝ) + 1) ^ (-(2 * t - 1)) := by ring

/-- **`∑_{ℓ,m} (1+λ_ℓ)^{-t} < ∞` for `t > 1`** (the degree-`ℓ` eigenspace has dimension `2ℓ+1`). -/
theorem summable_weight {t : ℝ} (ht : 1 < t) : Summable (fun i : Idx => (1 + lam i) ^ (-t)) := by
  have hnn : ∀ i : Idx, 0 ≤ (1 + lam i) ^ (-t) := fun i => Real.rpow_nonneg (one_add_lam_pos i).le _
  rw [summable_sigma_of_nonneg hnn]
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  have hfib : ∀ n : ℕ, ∑' m : Fin (2 * n + 1), (1 + lam ⟨n, m⟩) ^ (-t) =
      (2 * (n : ℝ) + 1) * (1 + (n : ℝ) * ((n : ℝ) + 1)) ^ (-t) := fun n => by
    rw [tsum_fintype]
    simp only [lam]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  simp_rw [hfib]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => fiber_le (by linarith) n)
    ((summable_shift_rpow (by linarith : 1 < 2 * t - 1)).mul_left _)

/-- The Sobolev constant `C_{k,s} = (∑ (1+λ)^{k-s})^{1/2}`. -/
def sobConst (s k : ℝ) : ℝ := Real.sqrt (∑' i : Idx, (1 + lam i) ^ (k - s))

/-- The evaluation weight `(1+λ)^{-s/2} y_ℓm` of a family with `|y_ℓm| ≤ (1+λ_ℓ)^{k/2}`. -/
def evalWeight (s k : ℝ) (y : Idx → ℝ) (hy : ∀ i, |y i| ≤ (1 + lam i) ^ (k / 2))
    (hs : k + 1 < s) : L2 Idx :=
  ⟨fun i => (1 + lam i) ^ (-(s / 2)) * y i, by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      ((summable_weight (by linarith : 1 < s - k)).congr fun i => by rw [neg_sub])
    have hp := one_add_lam_pos i
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    have hy2 : y i ^ 2 ≤ ((1 + lam i) ^ (k / 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
    calc ((1 + lam i) ^ (-(s / 2))) ^ 2 * y i ^ 2
        ≤ ((1 + lam i) ^ (-(s / 2))) ^ 2 * ((1 + lam i) ^ (k / 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = (1 + lam i) ^ (k - s) := by
          rw [← mul_pow, ← Real.rpow_add hp, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
          congr 1; push_cast; ring⟩

lemma norm_evalWeight_le (s k : ℝ) (y : Idx → ℝ) (hy : ∀ i, |y i| ≤ (1 + lam i) ^ (k / 2))
    (hs : k + 1 < s) : ‖evalWeight s k y hy hs‖ ≤ sobConst s k := by
  have hsum := summable_weight (by linarith : 1 < s - k)
  have hsum' : Summable (fun i : Idx => (1 + lam i) ^ (k - s)) :=
    hsum.congr fun i => by rw [neg_sub]
  refine lp.norm_le_of_tsum_le (by norm_num) (Real.sqrt_nonneg _) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [Real.sq_sqrt (tsum_nonneg fun i => Real.rpow_nonneg (one_add_lam_pos i).le _)]
  refine Summable.tsum_le_tsum (fun i => ?_) ?_ hsum'
  · have hp := one_add_lam_pos i
    show ‖(1 + lam i) ^ (-(s / 2)) * y i‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    have hy2 : y i ^ 2 ≤ ((1 + lam i) ^ (k / 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
    calc ((1 + lam i) ^ (-(s / 2))) ^ 2 * y i ^ 2
        ≤ ((1 + lam i) ^ (-(s / 2))) ^ 2 * ((1 + lam i) ^ (k / 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = (1 + lam i) ^ (k - s) := by
          rw [← mul_pow, ← Real.rpow_add hp, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
          congr 1; push_cast; ring
  · have := (lp.memℓp (evalWeight s k y hy hs)).summable (p := 2) (by norm_num)
    simpa [Real.rpow_two] using this

/-- **The Sobolev evaluation functional** `u ↦ ∑ c_ℓm y_ℓm` on `H^s`, `s > k + 1`. -/
def evalCLM (s k : ℝ) (y : Idx → ℝ) (hy : ∀ i, |y i| ≤ (1 + lam i) ^ (k / 2))
    (hs : k + 1 < s) : Hs s →L[ℝ] ℝ :=
  innerSL ℝ (evalWeight s k y hy hs)

lemma evalCLM_apply (s k : ℝ) (y : Idx → ℝ) (hy : ∀ i, |y i| ≤ (1 + lam i) ^ (k / 2))
    (hs : k + 1 < s) (u : Hs s) :
    evalCLM s k y hy hs u = ∑' i, coeff s u i * y i := by
  rw [evalCLM, innerSL_apply_apply, lp.inner_eq_tsum]
  congr 1
  funext i
  rw [RCLike.inner_apply, conj_trivial]
  show u i * ((1 + lam i) ^ (-(s / 2)) * y i) = (1 + lam i) ^ (-(s / 2)) * u i * y i
  ring

/-- **The Sobolev embedding `H^s ↪ C^k` (`s > k + 1`), pointwise form.** For every family `Y` of
functions whose values obey the normalized `C^k` bound `|Y_ℓm(x)| ≤ (1+λ_ℓ)^{k/2}`, the series
`∑ c_ℓm Y_ℓm(x)` converges absolutely at every point, and
`|∑ c_ℓm Y_ℓm(x)| ≤ (∑ (1+λ)^{k-s})^{1/2} ‖u‖_{H^s}` uniformly in `x`. -/
theorem sobolev_eval {X : Type*} (s k : ℝ) (hs : k + 1 < s) (Y : Idx → X → ℝ)
    (hY : ∀ i x, |Y i x| ≤ (1 + lam i) ^ (k / 2)) (u : Hs s) (x : X) :
    Summable (fun i => |coeff s u i * Y i x|) ∧
      |∑' i, coeff s u i * Y i x| ≤ sobConst s k * ‖u‖ := by
  set w := evalWeight s k (fun i => Y i x) (fun i => hY i x) hs
  have hw2 := (lp.memℓp w).summable (p := 2) (by norm_num)
  have hu2 := (lp.memℓp u).summable (p := 2) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hw2 hu2
  refine ⟨Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_)
    ((hw2.add hu2).div_const 2), ?_⟩
  · have e : coeff s u i * Y i x = w i * u i := by
      show (1 + lam i) ^ (-(s / 2)) * u i * Y i x = (1 + lam i) ^ (-(s / 2)) * Y i x * u i
      ring
    rw [e, abs_mul]
    nlinarith [sq_nonneg (|w i| - |u i|), sq_abs (w i), sq_abs (u i)]
  · have h := evalCLM_apply s k (fun i => Y i x) (fun i => hY i x) hs u
    rw [← h]
    calc |evalCLM s k (fun i => Y i x) (fun i => hY i x) hs u|
        ≤ ‖evalCLM s k (fun i => Y i x) (fun i => hY i x) hs‖ * ‖u‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ sobConst s k * ‖u‖ := by
          gcongr
          rw [evalCLM, innerSL_apply_norm]
          exact norm_evalWeight_le s k _ _ hs

end

end NullPenrose.SphericalHodge
