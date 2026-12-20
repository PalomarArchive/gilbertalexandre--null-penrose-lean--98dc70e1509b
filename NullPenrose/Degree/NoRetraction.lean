module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# No `C¹` retraction of the closed unit ball onto the unit sphere

`not_exists_C1_retraction`: in a finite-dimensional real inner product space there is no map
`r`, `C¹` on an open neighbourhood of the closed unit ball `B`, with `‖r x‖ = 1` on `B` and
`r x = x` on the unit sphere.

The proof is the volume-polynomial argument of Milnor and Rogers. Put `v = r - id` and
`f_t = id + t v`. Since `v` vanishes on the sphere, it extends by zero to a globally Lipschitz map,
so for small `t ≥ 0` the map `f_t` is a bijection of the whole space that is the identity off the
open ball, hence maps the open ball `B°` onto itself (`integral_det_eq_volume_of_small`, via the
contraction mapping theorem). The change of variables formula then gives
`∫_{B°} det (I + t Dv) = vol B°` for small `t`. The left side is a polynomial in `t`
(`exists_poly_setIntegral_det`, from the principal-minor expansion
`Matrix.coeff_det_one_add_X_smul_eq_sum_minors`), so it equals `vol B° > 0` at `t = 1`. But at
`t = 1` the integrand is `det Dr = 0`, because `r` takes values in the sphere
(`det_eq_zero_of_hasFDerivAt_of_norm_eq_one`).
-/

@[expose] public section

namespace NullPenrose.Degree

noncomputable section

open Set Metric MeasureTheory Polynomial Filter Topology

/-! ## The determinant of `1 + t M` as a polynomial in `t` -/

/-- The sum of the `k × k` principal minors of a square matrix. -/
def principalMinorSum {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (M : Matrix ι ι ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard k, (M.submatrix (Subtype.val : s → ι) Subtype.val).det

lemma continuous_principalMinorSum {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Continuous (principalMinorSum (ι := ι) k) :=
  continuous_finsetSum _ fun _ _ => (continuous_id.matrix_submatrix _ _).matrix_det

/-- `det (1 + t M) = ∑_k (sum of the k × k principal minors of M) t^k`. -/
lemma det_one_add_smul_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (t : ℝ) :
    (1 + t • M).det =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), principalMinorSum k M * t ^ k := by
  set P : ℝ[X] := (1 + (X : ℝ[X]) • M.map C).det with hP
  have hcoeff : ∀ k, P.coeff k = principalMinorSum k M := fun k =>
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors M k
  have hdeg : P.natDegree < Fintype.card ι + 1 := by
    rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff, principalMinorSum, Finset.powersetCard_eq_empty.2 (by simpa using hk),
      Finset.sum_empty]
  have heval : P.eval t = (1 + t • M).det := by
    rw [hP, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> ring
  rw [← heval, Polynomial.eval_eq_sum_range' hdeg]
  simp only [hcoeff]

/-! ## The extension by zero of a map vanishing on the sphere -/

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `v` on the closed unit ball, `0` outside. -/
def extendByZero (v : E → E) (x : E) : E := by
  classical exact if ‖x‖ ≤ 1 then v x else 0

omit [NormedSpace ℝ E] in
lemma extendByZero_of_le {v : E → E} {x : E} (hx : ‖x‖ ≤ 1) : extendByZero v x = v x := by
  simp [extendByZero, hx]

omit [NormedSpace ℝ E] in
lemma extendByZero_of_one_le {v : E → E} (hv0 : ∀ x : E, ‖x‖ = 1 → v x = 0) {x : E}
    (hx : 1 ≤ ‖x‖) : extendByZero v x = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · simp [extendByZero, not_le.2 hx]
  · rw [extendByZero_of_le hx.ge, hv0 x hx.symm]

lemma exists_norm_eq_one_segment {x y : E} (hx : ‖x‖ ≤ 1) (hy : 1 < ‖y‖) :
    ∃ s ∈ Icc (0 : ℝ) 1, ‖x + s • (y - x)‖ = 1 := by
  have hc : ContinuousOn (fun s : ℝ => ‖x + s • (y - x)‖) (Icc 0 1) := by fun_prop
  have h := intermediate_value_Icc zero_le_one hc
  have h1 : (1 : ℝ) ∈ Icc ‖x + (0 : ℝ) • (y - x)‖ ‖x + (1 : ℝ) • (y - x)‖ := by
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel]
    exact ⟨hx, hy.le⟩
  obtain ⟨s, hs, hs1⟩ := h h1
  exact ⟨s, hs, hs1⟩

/-- The extension by zero of a map that is `M`-Lipschitz on the closed ball and vanishes on the
sphere is `M`-Lipschitz on the whole space. -/
lemma norm_extendByZero_sub_le {v : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1, ‖v x - v y‖ ≤ M * ‖x - y‖)
    (hv0 : ∀ x : E, ‖x‖ = 1 → v x = 0) (x y : E) :
    ‖extendByZero v x - extendByZero v y‖ ≤ M * ‖x - y‖ := by
  -- the case `‖x‖ ≤ 1 < ‖y‖`
  have mixed : ∀ x y : E, ‖x‖ ≤ 1 → 1 < ‖y‖ →
      ‖extendByZero v x - extendByZero v y‖ ≤ M * ‖x - y‖ := by
    intro x y hx hy
    obtain ⟨s, hs, hs1⟩ := exists_norm_eq_one_segment hx hy
    set z := x + s • (y - x)
    have hz : z ∈ closedBall (0 : E) 1 := by rw [mem_closedBall_zero_iff, hs1]
    rw [extendByZero_of_le hx, extendByZero_of_one_le hv0 hy.le, ← hv0 z hs1]
    calc ‖v x - v z‖ ≤ M * ‖x - z‖ := hv x (mem_closedBall_zero_iff.2 hx) z hz
      _ ≤ M * ‖x - y‖ := by
        gcongr
        have : x - z = s • (x - y) := by simp only [z, smul_sub]; abel
        rw [this, norm_smul, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  rcases le_or_gt ‖x‖ 1 with hx | hx <;> rcases le_or_gt ‖y‖ 1 with hy | hy
  · rw [extendByZero_of_le hx, extendByZero_of_le hy]
    exact hv x (mem_closedBall_zero_iff.2 hx) y (mem_closedBall_zero_iff.2 hy)
  · exact mixed x y hx hy
  · rw [norm_sub_rev, norm_sub_rev x]; exact mixed y x hy hx
  · rw [extendByZero_of_one_le hv0 hx.le, extendByZero_of_one_le hv0 hy.le, sub_zero, norm_zero]
    positivity


end Extension

/-! ## The derivative of a sphere-valued map is singular -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `‖r‖ = 1` near `x`, then `Dr(x)` is singular. -/
lemma det_eq_zero_of_hasFDerivAt_of_norm_eq_one {r : E → E} {r' : E →L[ℝ] E} {x : E}
    (hr : HasFDerivAt r r' x) (h1 : ∀ᶠ y in 𝓝 x, ‖r y‖ = 1) : r'.det = 0 := by
  by_contra hdet
  have hphi : HasFDerivAt (fun y => ‖r y‖ ^ 2) (2 • (innerSL ℝ (r x)).comp r') x := hr.norm_sq
  have hconst : HasFDerivAt (fun y => ‖r y‖ ^ 2) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (h1.mono fun y hy => by simp [hy])
  have hzero := hphi.unique hconst
  have hunit : IsUnit (r' : E →ₗ[ℝ] E) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hrange := (LinearMap.isUnit_iff_range_eq_top _).1 hunit
  obtain ⟨h, hh⟩ : r x ∈ LinearMap.range (r' : E →ₗ[ℝ] E) := by rw [hrange]; trivial
  have h2 : (2 • (innerSL ℝ (r x)).comp r') h = 0 := by rw [hzero]; rfl
  have hh' : r' h = r x := hh
  simp only [smul_apply, ContinuousLinearMap.comp_apply, hh',
    innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat] at h2
  have hx : ‖r x‖ = 1 := h1.self_of_nhds
  rw [hx] at h2
  norm_num at h2

/-! ## Small perturbations of the identity preserve the volume of the ball -/

/-- For `0 ≤ t` with `t M < 1`, the map `x ↦ x + t v x` maps the open unit ball bijectively onto
itself, hence `∫_{B°} det (I + t A) = vol B°`. -/
lemma integral_det_eq_volume_of_small [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {v : E → E} {A : E → E →L[ℝ] E} {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (htM : t * M < 1) (hvD : ∀ x ∈ ball (0 : E) 1, HasFDerivAt v (A x) x)
    (hvL : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1, ‖v x - v y‖ ≤ M * ‖x - y‖)
    (hv0 : ∀ x : E, ‖x‖ = 1 → v x = 0)
    (hpos : ∀ x ∈ ball (0 : E) 1, 0 < (ContinuousLinearMap.id ℝ E + t • A x).det) :
    ∫ x in ball (0 : E) 1, (ContinuousLinearMap.id ℝ E + t • A x).det ∂μ =
      μ.real (ball (0 : E) 1) := by
  set ve := extendByZero v
  have hveL := norm_extendByZero_sub_le hM hvL hv0
  set f : E → E := fun x => x + t • v x with hf
  set fe : E → E := fun x => x + t • ve x with hfe
  have hfe_eq : ∀ x : E, ‖x‖ ≤ 1 → fe x = f x := fun x hx => by
    simp only [fe, f, ve, extendByZero_of_le hx]
  have hfe_out : ∀ x : E, 1 ≤ ‖x‖ → fe x = x := fun x hx => by
    simp only [fe, ve, extendByZero_of_one_le hv0 hx, smul_zero, add_zero]
  have hcontr : ∀ x y : E, ‖t • (ve x - ve y)‖ ≤ t * M * ‖x - y‖ := fun x y => by
    rw [norm_smul, Real.norm_of_nonneg ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hveL x y) ht
  have hfe_inj : Function.Injective fe := by
    intro x y hxy
    have h1 : x - y = t • (ve y - ve x) := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add]
      simp only [fe] at hxy
      rw [hxy, add_comm]
    have h2 : ‖x - y‖ ≤ t * M * ‖x - y‖ := by
      rw [h1]; refine (hcontr y x).trans ?_; rw [norm_sub_rev, h1]
    have h3 : ‖x - y‖ = 0 := by
      have := norm_nonneg (x - y)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  have hfe_surj : Function.Surjective fe := by
    intro c
    set K : NNReal := ⟨t * M, mul_nonneg ht hM⟩
    have hK : K < 1 := by rw [← NNReal.coe_lt_coe]; exact htM
    have hlip : LipschitzWith K (fun y => c - t • ve y) := by
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have : c - t • ve y - (c - t • ve z) = t • (ve z - ve y) := by rw [smul_sub]; abel
      rw [this]
      refine (hcontr z y).trans (le_of_eq ?_)
      rw [norm_sub_rev]
      rfl
    have hc : ContractingWith K (fun y => c - t • ve y) := ⟨hK, hlip⟩
    refine ⟨ContractingWith.fixedPoint _ hc, ?_⟩
    have hfix := ContractingWith.fixedPoint_isFixedPt (f := fun y => c - t • ve y) hc
    set p := ContractingWith.fixedPoint _ hc
    have hp : c - t • ve p = p := hfix
    show p + t • ve p = c
    calc p + t • ve p = (c - t • ve p) + t • ve p := by rw [hp]
      _ = c := sub_add_cancel c _
  have himg : f '' ball (0 : E) 1 = ball 0 1 := by
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ball_zero_iff] at hx ⊢
      by_contra hc
      have hc' : 1 ≤ ‖f x‖ := not_lt.1 hc
      have h1 : fe (f x) = f x := hfe_out _ hc'
      have h2 : fe x = f x := hfe_eq x hx.le
      have h3 := hfe_inj (h1.trans h2.symm)
      rw [h3] at hc'
      linarith
    · intro hc
      obtain ⟨x, hx⟩ := hfe_surj c
      rw [mem_ball_zero_iff] at hc
      by_cases hx1 : 1 ≤ ‖x‖
      · rw [hfe_out x hx1] at hx
        rw [hx] at hx1
        linarith
      · refine ⟨x, mem_ball_zero_iff.2 (not_le.1 hx1), ?_⟩
        rw [← hfe_eq x (not_le.1 hx1).le]
        exact hx
  have hinj : InjOn f (ball (0 : E) 1) := by
    intro x hx y hy hxy
    rw [mem_ball_zero_iff] at hx hy
    apply hfe_inj
    rw [hfe_eq x hx.le, hfe_eq y hy.le, hxy]
  have hderiv : ∀ x ∈ ball (0 : E) 1,
      HasFDerivWithinAt f (ContinuousLinearMap.id ℝ E + t • A x) (ball (0 : E) 1) x :=
    fun x hx => ((hasFDerivAt_id x).add ((hvD x hx).const_smul t)).hasFDerivWithinAt
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul μ measurableSet_ball hderiv hinj
    (fun _ => (1 : ℝ))
  rw [himg, setIntegral_const, smul_eq_mul, mul_one] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  simp only [smul_eq_mul, mul_one]
  exact (abs_of_pos (hpos x hx)).symm

/-! ## The volume integral is a polynomial in `t` -/

lemma exists_poly_setIntegral_det [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] {A : E → E →L[ℝ] E} {s K : Set E} (hK : IsCompact K)
    (hsK : s ⊆ K) (hA : ContinuousOn A K) :
    ∃ Q : ℝ[X], ∀ t : ℝ,
      ∫ x in s, (ContinuousLinearMap.id ℝ E + t • A x).det ∂μ = Q.eval t := by
  let b := Module.finBasis ℝ E
  let N := Module.finrank ℝ E
  let toM : (E →L[ℝ] E) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    (LinearMap.toMatrix b b).toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ
  have htoM : Continuous toM := LinearMap.continuous_of_finiteDimensional toM
  have hdet : ∀ (T : E →L[ℝ] E) (t : ℝ), (ContinuousLinearMap.id ℝ E + t • T).det =
      ∑ k ∈ Finset.range (N + 1), principalMinorSum k (toM T) * t ^ k := by
    intro T t
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    have : LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ E + t • T : E →L[ℝ] E) :
        E →ₗ[ℝ] E) = 1 + t • toM T := by
      simp [toM]
    rw [this, det_one_add_smul_eq_sum, Fintype.card_fin]
  have hcont : ∀ k, ContinuousOn (fun x => principalMinorSum k (toM (A x))) K := fun k => by
    have h := ((continuous_principalMinorSum k).comp htoM).comp_continuousOn hA
    simpa only [Function.comp_def] using h
  have hint : ∀ k, IntegrableOn (fun x => principalMinorSum k (toM (A x))) s μ := fun k =>
    ((hcont k).integrableOn_compact hK).mono_set hsK
  refine ⟨∑ k ∈ Finset.range (N + 1),
    C (∫ x in s, principalMinorSum k (toM (A x)) ∂μ) * X ^ k, fun t => ?_⟩
  simp only [hdet]
  rw [integral_finsetSum _ fun k _ => (hint k).mul_const _]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, integral_mul_const]

/-! ## The theorem -/

theorem not_exists_C1_retraction_aux [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {r : E → E} {U : Set E} (hU : IsOpen U)
    (hBU : closedBall (0 : E) 1 ⊆ U) (hr : ContDiffOn ℝ 1 r U)
    (hsph : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1) (hfix : ∀ x : E, ‖x‖ = 1 → r x = x) :
    False := by
  have hD : ∀ x ∈ U, HasFDerivAt r (fderiv ℝ r x) x := fun x hx =>
    (((hr.differentiableOn one_ne_zero) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hDc : ContinuousOn (fderiv ℝ r) U := hr.continuousOn_fderiv_of_isOpen hU le_rfl
  set A : E → E →L[ℝ] E := fun x => fderiv ℝ r x - ContinuousLinearMap.id ℝ E with hA
  have hAc : ContinuousOn A (closedBall 0 1) := (hDc.mono hBU).sub continuousOn_const
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hAc
  set M : ℝ := max C₀ 1 with hMdef
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hAM : ∀ x ∈ closedBall (0 : E) 1, ‖A x‖ ≤ M := fun x hx =>
    (hC₀ x hx).trans (le_max_left _ _)
  set v : E → E := fun x => r x - x with hv
  have hvD : ∀ x ∈ U, HasFDerivAt v (A x) x := fun x hx => (hD x hx).sub (hasFDerivAt_id x)
  have hvL : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      ‖v x - v y‖ ≤ M * ‖x - y‖ := fun x hx y hy =>
    (convex_closedBall (0 : E) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hvD z (hBU hz)).hasFDerivWithinAt) hAM hy hx
  have hv0 : ∀ x : E, ‖x‖ = 1 → v x = 0 := fun x hx => by simp [v, hfix x hx]
  -- a neighbourhood of the identity on which the determinant is positive
  obtain ⟨δ, hδ, hdetδ⟩ := Metric.continuous_iff.mp
    (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E)) (ContinuousLinearMap.id ℝ E) 1 one_pos
  have hdetpos : ∀ T : E →L[ℝ] E, ‖T‖ < δ → 0 < (ContinuousLinearMap.id ℝ E + T).det := by
    intro T hT
    have h := hdetδ (ContinuousLinearMap.id ℝ E + T) (by
      rw [dist_eq_norm, add_sub_cancel_left]; exact hT)
    have hid : (ContinuousLinearMap.id ℝ E).det = 1 := by
      simp [ContinuousLinearMap.det]
    rw [hid, Real.dist_eq, abs_lt] at h
    linarith [h.1]
  set t₀ : ℝ := min (1 / (2 * M)) (δ / (2 * M)) with ht₀
  have ht₀pos : 0 < t₀ := lt_min (by positivity) (by positivity)
  have ht₀M : t₀ * M ≤ 1 / 2 := by
    have h := min_le_left (1 / (2 * M)) (δ / (2 * M))
    calc t₀ * M ≤ 1 / (2 * M) * M := mul_le_mul_of_nonneg_right h hM.le
      _ = 1 / 2 := by field_simp
  have ht₀δ : t₀ * M < δ := by
    have h := min_le_right (1 / (2 * M)) (δ / (2 * M))
    calc t₀ * M ≤ δ / (2 * M) * M := mul_le_mul_of_nonneg_right h hM.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hkey : ∀ t ∈ Ioc 0 t₀,
      ∫ x in ball (0 : E) 1, (ContinuousLinearMap.id ℝ E + t • A x).det ∂μ =
        μ.real (ball (0 : E) 1) := by
    intro t ht
    have htM : t * M ≤ t₀ * M := mul_le_mul_of_nonneg_right ht.2 hM.le
    refine integral_det_eq_volume_of_small μ hM.le ht.1.le (by linarith)
      (fun x hx => hvD x (hBU (ball_subset_closedBall hx))) hvL hv0 fun x hx => ?_
    apply hdetpos
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    calc t * ‖A x‖ ≤ t * M := mul_le_mul_of_nonneg_left (hAM x (ball_subset_closedBall hx)) ht.1.le
      _ < δ := by linarith
  obtain ⟨Q, hQ⟩ := exists_poly_setIntegral_det μ (isCompact_closedBall (0 : E) 1)
    ball_subset_closedBall hAc
  have hroots : Ioc 0 t₀ ⊆ {t | (Q - C (μ.real (ball (0 : E) 1))).IsRoot t} := by
    intro t ht
    simp only [mem_ofPred_eq, IsRoot, eval_sub, eval_C, ← hQ t, hkey t ht, sub_self]
  have hQc : Q - C (μ.real (ball (0 : E) 1)) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioc_infinite ht₀pos).mono hroots)
  have h1 : Q.eval 1 = μ.real (ball (0 : E) 1) := by
    have := congrArg (Polynomial.eval 1) hQc
    simpa [sub_eq_zero] using this
  rw [← hQ 1] at h1
  have h0 : ∫ x in ball (0 : E) 1, (ContinuousLinearMap.id ℝ E + (1 : ℝ) • A x).det ∂μ = 0 := by
    rw [setIntegral_congr_fun measurableSet_ball (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    intro x hx
    simp only [one_smul, A, add_sub_cancel]
    refine det_eq_zero_of_hasFDerivAt_of_norm_eq_one (hD x (hBU (ball_subset_closedBall hx))) ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hsph y (ball_subset_closedBall hy)
  have hpos : 0 < μ.real (ball (0 : E) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  linarith

/-- **No `C¹` retraction.** There is no map `r`, `C¹` on an open neighbourhood of the closed unit
ball of a finite-dimensional real inner product space, that maps the closed ball into the unit
sphere and restricts to the identity on the sphere. -/
theorem not_exists_C1_retraction {r : E → E} {U : Set E} (hU : IsOpen U)
    (hBU : closedBall (0 : E) 1 ⊆ U) (hr : ContDiffOn ℝ 1 r U)
    (hsph : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1) (hfix : ∀ x : E, ‖x‖ = 1 → r x = x) :
    False := by
  borelize E
  exact not_exists_C1_retraction_aux Measure.addHaar hU hBU hr hsph hfix

end

end NullPenrose.Degree
