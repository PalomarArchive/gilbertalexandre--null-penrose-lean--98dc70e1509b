module

public import NullPenrose.Characteristic.QuasilinearWaveBox

/-!
# Localized null-slab corrections in Cauchy coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u w z : Point → F} {p : Point} {a b : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : ℝ → E → F} {φ : Point → ℝ} {D : Set Point} {L δ c : ℝ}

/-- Multiplication by any fixed smooth scalar weight and a linear
coordinate change preserve the uniform decay of all jets on a compact set. -/
theorem pullback_bounds (A : Point →L[ℝ] E) (hD : IsCompact D)
    (hφ : ContDiff ℝ ∞ φ) (hB : ∀ ε, ContDiff ℝ ∞ (B ε))
    (hb : ∀ k N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ q,
      ‖iteratedFDeriv ℝ k (B ε) q‖ ≤ C * ε^N) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ p ∈ D,
      ‖iteratedFDeriv ℝ k (fun p => φ p • B ε (A p)) p‖ ≤ C * ε^N := by
  choose M hM using fun i : ℕ => hD.exists_bound_of_continuousOn
    ((hφ.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn)
  choose R hR hr using fun i : ℕ => hb (k-i) N
  let C (i : ℕ) := (k.choose i : ℝ) * |M i| * (R i * ‖A‖^(k-i))
  refine ⟨∑ i ∈ Finset.range (k+1), C i,Finset.sum_nonneg fun i _ => ?_,?_⟩
  · have := hR i
    unfold C
    positivity
  intro ε hε p hp
  refine (norm_iteratedFDeriv_smul_le hφ ((hB ε).comp A.contDiff) p (by simp)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have he : ‖iteratedFDeriv ℝ (k-i) (B ε ∘ A) p‖ ≤ R i * ε^N * ‖A‖^(k-i) := by
    rw [A.iteratedFDeriv_comp_right (hB ε) p (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hr i ε hε (A p)) (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ((hM i p hp).trans (le_abs_self _))
    (by positivity)) he (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold C
  ring

theorem small_pullback (A : Point →L[ℝ] E) (a b : ℝ) (k : ℕ)
    (hφ : ContDiff ℝ ∞ φ) (hB : ∀ ε, ContDiff ℝ ∞ (B ε))
    (hb : ∀ k N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ q,
      ‖iteratedFDeriv ℝ k (B ε) q‖ ≤ C * ε^N)
    (hs : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p : Point, 1/3 ≤ ‖p.2‖ → φ p • B ε (A p) = 0)
    (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Small k (fun p => φ p • B ε (A p)) a b δ := by
  suffices h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i ∈ Finset.range (k+1), ∀ p : Point,
      p.1 ∈ Icc a b → ‖iteratedFDeriv ℝ i (fun p => φ p • B ε (A p)) p‖ ≤ δ by
    simpa only [Small,Finset.mem_range,Nat.lt_succ_iff] using h
  rw [eventually_all_finset]
  intro i _
  obtain ⟨C,_,hC⟩ := pullback_bounds A (Equation.box_compact a b) hφ hB hb i 1
  have ht : Tendsto (fun ε : ℝ => C * ε^1) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun ε : ℝ => C * ε^1) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  filter_upwards [hs,self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ)] with ε hx hε hε'
  intro p hp
  rcases le_or_gt ‖p.2‖ (1/3) with h | h
  · exact (hC ε hε p ⟨hp,mem_closedBall_zero_iff.mpr h⟩).trans (le_of_lt hε')
  have he : (fun p => φ p • B ε (A p)) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds h)] with q hq
    exact hx q (le_of_lt hq)
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_fun_zero]
  simpa using hδ.le

omit [NormedSpace ℝ F] in
theorem past_zero {v : Point → F} (hv : Continuous v)
    (hs : ∀ p, v p ≠ 0 → c ≤ p.1) (hp : p.1 ≤ c) : v p = 0 := by
  by_contra hn
  have hc : Continuous (fun t : ℝ => v (t,p.2)) := hv.comp
    (continuous_id.prodMk continuous_const)
  have he : Ici c ∈ 𝓝 p.1 := by
    filter_upwards [hc.continuousAt.eventually_ne (show v (p.1,p.2) ≠ 0 from hn)] with t ht
    exact hs _ ht
  have hh := mem_interior_iff_mem_nhds.mpr he
  rw [interior_Ici] at hh
  exact (not_lt_of_ge hp) hh

variable [FiniteDimensional ℝ F] {P : Operator F}

/-- One fixed periodic wave system suffices for every sufficiently
thin correction. The periodized problem remains available for propagation. -/
theorem Operator.Regular.solve_pullback (h : P.Regular) (hu : ContDiff ℝ ∞ u)
    (ht : a < b) (hL : 0 < L) (hδ : 0 < δ)
    (hs : ∀ p ∈ Equation.box a b, ∀ y, Symmetric (P.C (p,y)))
    (hp : ∀ p ∈ Equation.box a b, Positive (P.C (p,u p)))
    (A : Point →L[ℝ] E) (hφ : ContDiff ℝ ∞ φ) (hB : ∀ ε, ContDiff ℝ ∞ (B ε))
    (hb : ∀ k N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ q,
      ‖iteratedFDeriv ℝ k (B ε) q‖ ≤ C * ε^N)
    (hx : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p : Point, 1/3 ≤ ‖p.2‖ → φ p • B ε (A p) = 0)
    (hc : c ∈ Ioo a b)
    (hi : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p : Point, p.1 ∈ Icc a c → φ p • B ε (A p) = 0) :
    ∃ ρ, ((P.perturbation u).periodize L).Hyperbolic a b ρ ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ w,
        (P.perturbation u).Interior L (fun p => φ p • B ε (A p)) a b c δ w ∧
        ∀ p ∈ region a b, ‖p.2‖ ≤ 1/4 → P.op (u+w) p = P.op u p + φ p • B ε (A p) := by
  obtain ⟨ρ,hρ,hpos⟩ := h.positive_radius hu.continuous (Equation.box_compact _ _) hp
  have hloc := h.local_equation hu ht hρ (fun p hq y _ => hs p hq _) hpos
  refine ⟨ρ,(P.perturbation u).periodic_system hloc hL,?_⟩
  obtain ⟨η,hη,hv⟩ := (P.perturbation u).solve_box hloc hL hδ
  filter_upwards [hx,hi,small_pullback A a b 8 hφ hB hb hx hη] with ε hs' hi' hsmall
  obtain ⟨w,hw⟩ := hv _ (hφ.smul ((hB ε).comp A.contDiff)) hs' hsmall c hc hi'
  exact ⟨w,hw,fun _ hq hy => hw.op_eq hu hq hy⟩

end NullPenrose.Characteristic.Quasilinear.Wave
