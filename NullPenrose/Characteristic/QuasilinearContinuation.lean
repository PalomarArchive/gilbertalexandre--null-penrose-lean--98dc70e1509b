module

public import NullPenrose.Characteristic.QuasilinearGrid
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuation of the finite grid evolution

A bound on all partial solutions supplies a uniform Picard interval. At each
junction the two one-sided derivatives agree by the differential equation.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Continuation

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E → E}
  {a b R : ℝ}

/-- One positive step works uniformly at every point of the compact cylinder. -/
theorem uniform_step [FiniteDimensional ℝ E]
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (a b : ℝ) (hR : 0 < R) :
    ∃ h : ℝ, 0 < h ∧ ∀ s ∈ Icc a b, ∀ y : E, ‖y‖ ≤ R →
      ∃ v : ℝ → E, v s = y ∧ ∀ t ∈ Icc s (s+h), HasDerivAt v (g t (v t)) t := by
  let T := Icc (a - 1) (b + 1)
  let B := closedBall (0 : E) (R + 1)
  have hc : IsCompact (T ×ˢ B) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hv : Convex ℝ (T ×ˢ B) :=
    (convex_Icc _ _).prod (convex_closedBall _ _)
  obtain ⟨K, hk⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero hv hc
  obtain ⟨L, hl⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  let M : ℝ≥0 := ⟨|L| + 1, by positivity⟩
  let d := (M : ℝ)⁻¹
  have hm : 1 ≤ (M : ℝ) := le_add_of_nonneg_left (abs_nonneg _)
  have hm' : 0 < (M : ℝ) := zero_lt_one.trans_le hm
  have hd : 0 < d := inv_pos.mpr hm'
  have hd' : d ≤ 1 := inv_le_one_of_one_le₀ hm
  refine ⟨d / 2, by positivity, fun s hs y hy => ?_⟩
  let s₀ : Icc (s - d) (s + d) := ⟨s, by constructor <;> linarith⟩
  let r : ℝ≥0 := ⟨R, hR.le⟩
  have hT : Icc (s - d) (s + d) ⊆ T := Icc_subset_Icc
    (by linarith [hs.1]) (by linarith [hs.2])
  have hp : IsPicardLindelof g s₀ 0 (r + 1) r M K := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx z hz
      simpa only [Function.uncurry_apply_pair, dist_prod_same_left] using
        hk.dist_le_mul (t,x) ⟨hT ht, hx⟩ (t,z) ⟨hT ht, hz⟩
    · intro x _
      exact (hg.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
    · intro t ht x hx
      exact (hl (t,x) ⟨hT ht, hx⟩).trans ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))
    · change (M : ℝ) * max (s + d - s) (s - (s - d)) ≤ (R + 1) - R
      simp [d, mul_inv_cancel₀ hm'.ne']
  obtain ⟨v, h₀, hv⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (x := y) (by simpa only [mem_closedBall, dist_zero_right] using! hy)
  refine ⟨v, h₀, fun t ht => ?_⟩
  have ht' : t ∈ Ioo (s - d) (s + d) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (hv t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

/-- The equations give the same derivative at the junction. -/
theorem glue {u v : ℝ → E} {s h : ℝ} (hs : a ≤ s) (hh : 0 ≤ h)
    (hu : ∀ t ∈ Icc a s, HasDerivAt u (g t (u t)) t)
    (hv : ∀ t ∈ Icc s (s+h), HasDerivAt v (g t (v t)) t) (he : v s = u s) :
    ∃ w : ℝ → E, w a = u a ∧ ∀ t ∈ Icc a (s+h), HasDerivAt w (g t (w t)) t := by
  let w := fun t => if t ≤ s then u t else v t
  have hw : EqOn w u (Iic s) := fun _ ht => ite_eq_left ht
  have hw' : EqOn w v (Ici s) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht
    · exact (hw le_rfl).trans he.symm
    · exact ite_eq_right ht.not_ge
  refine ⟨w, hw hs, fun t ht => ?_⟩
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · rw [hw hlt.le]
    apply (hu t ⟨ht.1,hlt.le⟩).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hlt] with x hx using hw hx.le
  · have hl : HasDerivWithinAt w (g t (w t)) (Iic t) t := by
      rw [hw le_rfl]
      exact (hu _ ⟨hs,le_rfl⟩).hasDerivWithinAt.congr (fun _ hx => hw hx) (hw le_rfl)
    have hr : HasDerivWithinAt w (g t (w t)) (Ici t) t := by
      rw [hw' le_rfl]
      exact (hv _ ⟨le_rfl,le_add_of_nonneg_right hh⟩).hasDerivWithinAt.congr (fun _ hx => hw' hx) (hw' le_rfl)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [hw' hgt.le]
    apply (hv t ⟨hgt.le,ht.2⟩).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hgt] with x hx using hw' hx.le

end Continuation

/-- Continuation criterion with an a priori estimate on each partial solution. -/
theorem continuation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → E → E}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) {a b R : ℝ} (hab : a < b) (hR : 0 < R)
    (hbound : ∀ s ∈ Icc a b, ∀ u : ℝ → E, u a = 0 →
      (∀ t ∈ Icc a s, HasDerivAt u (g t (u t)) t) → ‖u s‖ ≤ R) :
    ∃ u : ℝ → E, u a = 0 ∧ ∀ t ∈ Icc a b, HasDerivAt u (g t (u t)) t := by
  obtain ⟨h, hh, step⟩ := Continuation.uniform_step hg a b hR
  have partial_sol (n : ℕ) :
      ∃ u : ℝ → E, u a = 0 ∧
        ∀ t ∈ Icc a (min b (a+n*h)), HasDerivAt u (g t (u t)) t := by
    induction n with
    | zero =>
      obtain ⟨u, hu, hd⟩ := step a ⟨le_rfl, hab.le⟩ 0 (by simpa using hR.le)
      refine ⟨u, hu, fun t ht => hd t ⟨ht.1, ?_⟩⟩
      exact ht.2.trans ((min_le_right _ _).trans (by simp [hh.le]))
    | succ n ih =>
      obtain ⟨u, hu, hd⟩ := ih
      let s := min b (a + n*h)
      have hs : s ∈ Icc a b :=
        ⟨le_min hab.le (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
      obtain ⟨v, hv, he⟩ := step s hs (u s) (hbound s hs u hu hd)
      obtain ⟨w, hw, hf⟩ := Continuation.glue hs.1 hh.le hd he hv
      refine ⟨w, hw.trans hu, fun t ht => hf t ⟨ht.1, ht.2.trans ?_⟩⟩
      unfold s
      rw [← min_add_add_right, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact min_le_min (le_add_of_nonneg_right hh.le) le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/h)
  have hle : b ≤ a + n*h := by linarith [(div_lt_iff₀ hh).mp hn]
  simpa only [min_eq_left hle] using partial_sol n

end NullPenrose.Characteristic.Quasilinear
