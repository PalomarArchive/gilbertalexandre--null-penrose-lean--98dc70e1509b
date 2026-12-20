module

public import NullPenrose.Degree.Essential
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Leray–Schauder continuation

* `leraySchauder_continuation`: let `X` be a real Banach space and `O ⊆ X` a bounded open set,
  star-shaped about `x₀ ∈ O`. Let `H : [0,1] × closure O → X` be a compact homotopy (continuous,
  with values in a compact set) without fixed points on `frontier O`. If `x₀` is the only fixed
  point of `H 0` in `O` and `D(Id - H 0)(x₀) = Id`, then `H 1` has a fixed point in `O`.
  This is the argument of `thm:fit`: the bounded open set `𝒪_*` there is convex, the homotopy
  `𝓕_t` is compact without fixed points on `∂𝒪_*` (`lem:apriori`), and `lem:degree` gives the
  unique fixed point `(ū, 0)` of `𝓕_0` with `D(Id - 𝓕_0) = Id`. The proof runs through Granas'
  essential maps (`isEssential_of_unique_fixedPoint`, `IsEssential.of_homotopy`).
  `leraySchauder_continuation_of_convex` is the convex special case.
* `leraySchauder_alternative`, `schaefer_fixedPoint`: the a-priori-bound forms (`H t = t F` on a
  ball).
* `witnessMap_exists_fixedPoint`: a compiled witness. The map
  `g (x, y) = (sin (3y) / 2, cos (3x) / 2)` on `ℝ × ℝ` is not `1`-Lipschitz
  (`witnessMap_not_lipschitzWith_one`), so the contraction mapping theorem does not apply, while
  the continuation theorem for the homotopy `t g` on the open unit ball gives a fixed point.
-/

@[expose] public section

namespace NullPenrose.Degree

noncomputable section

open Set Metric Filter Topology Function

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Leray–Schauder continuation with index one.** On a bounded open set star-shaped about `x₀`,
a compact homotopy `H` without fixed points on the frontier, such that `x₀` is the only fixed
point of `H 0` and `D(Id - H 0)(x₀) = Id`, has a fixed point of `H 1` in `O`. -/
theorem leraySchauder_continuation [CompleteSpace X] {O : Set X} (hO : IsOpen O)
    (hOb : Bornology.IsBounded O) {x₀ : X} (hx₀ : x₀ ∈ O) (hstar : StarConvex ℝ x₀ O)
    {H : ℝ → X → X} (hH : ContinuousOn (uncurry H) (Icc 0 1 ×ˢ closure O))
    (hHK : ∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (closure O) K)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier O, H t x ≠ x)
    (hfix : H 0 x₀ = x₀) (huniq : ∀ x ∈ O, H 0 x = x → x = x₀)
    (hderiv : HasFDerivAt (fun x => x - H 0 x) (ContinuousLinearMap.id ℝ X) x₀) :
    ∃ x ∈ O, H 1 x = x := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨K, hK, hHKm⟩ := hHK
  have hcont : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (H t) (closure O) := fun t ht => by
    have h := hH.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => (⟨ht, hx⟩ : (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ closure O))
    exact h
  have hD0 : HasFDerivAt (H 0) (0 : X →L[ℝ] X) x₀ := by
    have h := (hasFDerivAt_id x₀).sub hderiv
    rw [sub_self] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp)
  have hess0 : IsEssential O (H 0) := isEssential_of_unique_fixedPoint hO hOb hx₀ hstar
    ⟨hcont 0 h0I, K, hK, hHKm 0 h0I⟩ hfix huniq (hbd 0 h0I) hD0
  exact (hess0.of_homotopy hH ⟨K, hK, hHKm⟩ hbd).exists_fixedPoint
    ⟨hcont 1 h1I, K, hK, hHKm 1 h1I⟩

/-- `leraySchauder_continuation` on a bounded open convex set, the form used in `thm:fit`. -/
theorem leraySchauder_continuation_of_convex [CompleteSpace X] {O : Set X} (hO : IsOpen O)
    (hOb : Bornology.IsBounded O) (hOc : Convex ℝ O) {x₀ : X} (hx₀ : x₀ ∈ O)
    {H : ℝ → X → X} (hH : ContinuousOn (uncurry H) (Icc 0 1 ×ˢ closure O))
    (hHK : ∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (closure O) K)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier O, H t x ≠ x)
    (hfix : H 0 x₀ = x₀) (huniq : ∀ x ∈ O, H 0 x = x → x = x₀)
    (hderiv : HasFDerivAt (fun x => x - H 0 x) (ContinuousLinearMap.id ℝ X) x₀) :
    ∃ x ∈ O, H 1 x = x :=
  leraySchauder_continuation hO hOb hx₀ (hOc.starConvex hx₀) hH hHK hbd hfix huniq hderiv

/-- **Leray–Schauder alternative.** If `F` is compact on the closed ball of radius `R > 0` and
every solution of `x = t F x`, `t ∈ [0,1]`, in that ball has `‖x‖ < R`, then `F` has a fixed point
in the open ball. -/
theorem leraySchauder_alternative [CompleteSpace X] {F : X → X} {R : ℝ} (hR : 0 < R)
    (hF : ContinuousOn F (closedBall 0 R)) (hFK : ∃ K, IsCompact K ∧ MapsTo F (closedBall 0 R) K)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : X) R, t • F x = x → ‖x‖ < R) :
    ∃ x ∈ ball (0 : X) R, F x = x := by
  have hcl : closure (ball (0 : X) R) = closedBall 0 R := closure_ball 0 hR.ne'
  have hfr : frontier (ball (0 : X) R) = sphere 0 R := frontier_ball 0 hR.ne'
  obtain ⟨K, hK, hFKm⟩ := hFK
  set H : ℝ → X → X := fun t x => t • F x
  have hH : ContinuousOn (uncurry H) (Icc 0 1 ×ˢ closure (ball (0 : X) R)) := by
    rw [hcl]
    exact continuous_fst.continuousOn.smul (hF.comp continuous_snd.continuousOn fun p hp => hp.2)
  have hHK : ∃ K', IsCompact K' ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      MapsTo (H t) (closure (ball (0 : X) R)) K' := by
    refine ⟨(fun p : ℝ × X => p.1 • p.2) '' (Icc 0 1 ×ˢ K),
      (isCompact_Icc.prod hK).image (by fun_prop), fun t ht x hx => ?_⟩
    rw [hcl] at hx
    exact ⟨(t, F x), ⟨ht, hFKm hx⟩, rfl⟩
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier (ball (0 : X) R), H t x ≠ x := by
    intro t ht x hx hHx
    rw [hfr, mem_sphere_zero_iff_norm] at hx
    have := hbound t ht x (mem_closedBall_zero_iff.2 hx.le) hHx
    linarith
  have hderiv : HasFDerivAt (fun x => x - H 0 x) (ContinuousLinearMap.id ℝ X) 0 :=
    (hasFDerivAt_id (0 : X)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [H])
  obtain ⟨x, hx, hHx⟩ := leraySchauder_continuation isOpen_ball isBounded_ball
    (mem_ball_self hR) ((convex_ball (0 : X) R).starConvex (mem_ball_self hR)) hH hHK hbd
    (by simp [H]) (fun x _ hx => by simpa [H, eq_comm] using hx) hderiv
  exact ⟨x, hx, by simpa [H] using hHx⟩

/-- **Schaefer fixed-point theorem.** A continuous map that is compact on bounded sets, such that
the solutions of `x = t F x`, `t ∈ [0,1]`, are bounded, has a fixed point. -/
theorem schaefer_fixedPoint [CompleteSpace X] {F : X → X} (hF : Continuous F)
    (hFK : ∀ R, ∃ K, IsCompact K ∧ MapsTo F (closedBall 0 R) K)
    (hbound : ∃ R, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, t • F x = x → ‖x‖ ≤ R) : ∃ x, F x = x := by
  obtain ⟨R, hR⟩ := hbound
  set R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  obtain ⟨x, -, hx⟩ := leraySchauder_alternative hR' hF.continuousOn (hFK R')
    fun t ht x _ htx => (hR t ht x htx).trans_lt (by simp only [R']; linarith [le_max_left R 0])
  exact ⟨x, hx⟩

/-! ## A compiled witness -/

/-- `g (x, y) = (sin (3y) / 2, cos (3x) / 2)`. -/
def witnessMap (p : ℝ × ℝ) : ℝ × ℝ := (Real.sin (3 * p.2) / 2, Real.cos (3 * p.1) / 2)

lemma continuous_witnessMap : Continuous witnessMap := by unfold witnessMap; fun_prop

lemma norm_witnessMap_le (p : ℝ × ℝ) : ‖witnessMap p‖ ≤ 1 / 2 := by
  rw [witnessMap, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_div, abs_two]
  exact ⟨by linarith [Real.abs_sin_le_one (3 * p.2)], by linarith [Real.abs_cos_le_one (3 * p.1)]⟩

/-- `g` expands the distance between `(0, 0)` and `(0, 1/10)`, so it is not a contraction. -/
theorem witnessMap_not_lipschitzWith_one : ¬ LipschitzWith 1 witnessMap := by
  intro h
  have h1 := h.dist_le_mul (0, 0) (0, 1 / 10)
  have hs := Real.sin_gt_sub_cube (x := 3 / 10) (by norm_num)
  have hspos : 0 < Real.sin (3 / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have e1 : witnessMap (0, 0) = (0, 1 / 2) := by simp [witnessMap]
  have e2 : witnessMap (0, 1 / 10) = (Real.sin (3 / 10) / 2, 1 / 2) := by
    simp only [witnessMap, mul_zero, Real.cos_zero]
    norm_num
  have hd1 : dist (witnessMap (0, 0)) (witnessMap (0, 1 / 10)) = Real.sin (3 / 10) / 2 := by
    rw [e1, e2, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, zero_sub, abs_neg,
      abs_of_pos (by positivity), max_eq_left (by positivity)]
  have hd2 : dist ((0 : ℝ), (0 : ℝ)) (0, 1 / 10) = 1 / 10 := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    norm_num
  rw [hd1, hd2, NNReal.coe_one, one_mul] at h1
  norm_num at hs
  linarith

theorem witnessMap_not_contracting : ¬ ∃ K : NNReal, ContractingWith K witnessMap :=
  fun ⟨_, hK⟩ => witnessMap_not_lipschitzWith_one (hK.2.weaken hK.1.le)

/-- The continuation theorem applied to the compact homotopy `t g` on the open unit ball of
`ℝ × ℝ` gives a fixed point of `g`: a solution of `x = sin (3y) / 2`, `y = cos (3x) / 2`. -/
theorem witnessMap_exists_fixedPoint : ∃ p ∈ ball (0 : ℝ × ℝ) 1, witnessMap p = p := by
  set O := ball (0 : ℝ × ℝ) 1
  set H : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => t • witnessMap p
  have hcl : closure O = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier O = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ‖H t p‖ ≤ 1 / 2 := fun t ht p => by
    simp only [H, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖witnessMap p‖ ≤ 1 * (1 / 2) :=
          mul_le_mul ht.2 (norm_witnessMap_le p) (norm_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  have hH : ContinuousOn (uncurry H) (Icc 0 1 ×ˢ closure O) :=
    (continuous_fst.smul (continuous_witnessMap.comp continuous_snd)).continuousOn
  have hHK : ∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (closure O) K :=
    ⟨closedBall 0 (1 / 2), isCompact_closedBall 0 _, fun t ht p _ =>
      mem_closedBall_zero_iff.2 (hnorm t ht p)⟩
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ frontier O, H t p ≠ p := by
    intro t ht p hp hHp
    rw [hfr, mem_sphere_zero_iff_norm] at hp
    have := hnorm t ht p
    rw [hHp, hp] at this
    norm_num at this
  have hderiv : HasFDerivAt (fun p => p - H 0 p) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 :=
    (hasFDerivAt_id (0 : ℝ × ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [H])
  obtain ⟨p, hp, hHp⟩ := leraySchauder_continuation isOpen_ball isBounded_ball
    (mem_ball_self one_pos) ((convex_ball (0 : ℝ × ℝ) 1).starConvex (mem_ball_self one_pos))
    hH hHK hbd (by simp [H]) (fun p _ hp => by simpa [H, eq_comm] using hp) hderiv
  exact ⟨p, hp, by simpa [H] using hHp⟩

end

end NullPenrose.Degree
