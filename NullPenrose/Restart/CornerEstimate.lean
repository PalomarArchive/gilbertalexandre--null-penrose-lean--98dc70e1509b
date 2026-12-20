module

public import NullPenrose.Restart.CornerFlat

/-!
# Quantitative Taylor bounds on a shrinking null slab
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff


namespace Transverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Taylor decay, uniform along the whole leg. -/
theorem flat_bound {G : ℝ × E → F} (hG : ContDiff ℝ ∞ G)
    (hc : HasCompactSupport G) (h : Flat G {x | x.1 = 0}) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖iteratedFDeriv ℝ k G z‖ ≤ C * |z.1|^N := by
  induction N generalizing k with
  | zero =>
    obtain ⟨C,hC⟩ := (hc.iteratedFDeriv k).exists_bound_of_continuous
      (hG.continuous_iteratedFDeriv (by simp))
    exact ⟨C,(norm_nonneg _).trans (hC 0),fun z => by simpa using hC z⟩
  | succ N ih =>
    obtain ⟨C,hC,hb⟩ := ih (k+1)
    refine ⟨C,hC,fun z => ?_⟩
    let y : ℝ × E := (0,z.2)
    have he : ‖z-y‖ = |z.1| := by simp [y,Prod.norm_def,Real.norm_eq_abs]
    have hm : z ∈ Metric.closedBall y |z.1| := by rw [Metric.mem_closedBall,dist_eq_norm,he]
    have hd (x) (hx : x ∈ Metric.closedBall y |z.1|) :
        ‖fderiv ℝ (iteratedFDeriv ℝ k G) x‖ ≤ C * |z.1|^N := by
      rw [norm_fderiv_iteratedFDeriv]
      have h₁ : |x.1| ≤ |z.1| := by
        rw [Metric.mem_closedBall,dist_eq_norm] at hx
        simpa [y,Real.norm_eq_abs] using (norm_fst_le (x-y)).trans hx
      exact (hb x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) h₁ _) hC)
    have hz := (convex_closedBall y |z.1|).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hG.differentiable_iteratedFDeriv
        (m := k) (by exact_mod_cast ENat.natCast_lt_top k) x) hd
      (Metric.mem_closedBall_self (abs_nonneg _)) hm
    rw [h k y rfl,sub_zero,he,mul_assoc,← pow_succ] at hz
    exact hz

def stretch (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    ℝ × E →L[ℝ] ℝ := ε⁻¹ • ContinuousLinearMap.fst ℝ ℝ E

def layer (ε : ℝ) (z : ℝ × E) := cutoff (z.1 / ε)

theorem layer_eq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    (layer ε : ℝ × E → ℝ) = cutoff ∘ stretch E ε := by
  funext z
  simp [layer,stretch,div_eq_mul_inv,mul_comm]

theorem layer_smooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    ContDiff ℝ ∞ (layer ε : ℝ × E → ℝ) := by
  rw [layer_eq]
  exact cutoff.contDiff.comp (stretch E ε).contDiff

theorem stretch_norm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) : ‖stretch E ε‖ ≤ ε⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖ε⁻¹ * z.1‖ ≤ _
  rw [norm_mul,norm_of_nonneg (by positivity : 0 ≤ ε⁻¹)]
  exact mul_le_mul_of_nonneg_left (norm_fst_le z) (by positivity)

theorem layer_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ z : ℝ × E,
      ‖iteratedFDeriv ℝ k (layer ε) z‖ ≤ C * (ε⁻¹)^k := by
  have hc : ContDiff ℝ ∞ cutoff := cutoff.contDiff
  obtain ⟨C,hC⟩ := (cutoff.hasCompactSupport.iteratedFDeriv k).exists_bound_of_continuous
    (hc.continuous_iteratedFDeriv (by simp))
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun ε hε z => ?_⟩
  rw [layer_eq,(stretch E ε).iteratedFDeriv_comp_right hc z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg _) (stretch_norm E hε) _)
    (by positivity) ((norm_nonneg _).trans (hC 0))


omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem layer_inner {z : ℝ × E} {ε : ℝ} (hε : 0 < ε) (hz : |z.1| ≤ ε) :
    layer ε z = 1 := by
  apply cutoff.one_of_mem_closedBall
  simp [Metric.mem_closedBall,Real.norm_eq_abs,abs_of_pos hε,cutoff,
    (div_le_one hε).mpr hz]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem layer_outer {z : ℝ × E} {ε : ℝ} (hε : 0 < ε) (hz : 2*ε ≤ |z.1|) :
    layer ε z = 0 := by
  apply cutoff.zero_of_le_dist
  simp [Real.norm_eq_abs,abs_of_pos hε,cutoff,(le_div_iff₀ hε).mpr hz]

theorem layer_derivative_zero {z : ℝ × E} {ε : ℝ} (hε : 0 < ε)
    (hz : 2*ε < |z.1|) (i : ℕ) : iteratedFDeriv ℝ i (layer ε) z = 0 := by
  have he : layer ε =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [continuous_fst.abs.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact layer_outer hε (le_of_lt hw)
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_fun_zero]
  rfl

theorem product_bound {G : ℝ × E → F} (hG : ContDiff ℝ ∞ G)
    (hc : HasCompactSupport G) (h : Flat G {x | x.1 = 0}) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ z : ℝ × E,
      ‖iteratedFDeriv ℝ k (fun y => layer ε y • G y) z‖ ≤ C * ε^N := by
  choose A hA ha using layer_bound E
  choose B hB hb using fun i => flat_bound hG hc h (k-i) (N+i)
  let c (i : ℕ) := (k.choose i:ℝ) * A i * (B i * 2^(N+i))
  refine ⟨∑ i ∈ Finset.range (k+1), c i,?_,?_⟩
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by positivity) (hA _)) (mul_nonneg (hB _) (by positivity))
  intro ε hε z
  refine (norm_iteratedFDeriv_smul_le (layer_smooth E ε) hG z (by simp)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : 2*ε < |z.1|
  · rw [layer_derivative_zero hε hz i,norm_zero,mul_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hA _))
      (mul_nonneg (hB _) (by positivity))) (by positivity)
  have hg := (hb i z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hz) _) (hB i))
  have hl := mul_le_mul_of_nonneg_left (ha i ε hε z) (Nat.cast_nonneg (α := ℝ) (k.choose i))
  refine (mul_le_mul hl hg (norm_nonneg _) ((by positivity : 0 ≤
    (k.choose i:ℝ) * ‖iteratedFDeriv ℝ i (layer ε) z‖).trans hl)).trans ?_
  apply le_of_eq
  rw [mul_pow,pow_add ε,inv_pow]
  unfold c
  field_simp


theorem Flat.smul {G : E → F} {φ : E → ℝ} {s : Set E} (h : Flat G s)
    (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ) :
    Flat (fun z => φ z • G z) s := by
  intro k z hz
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine (norm_iteratedFDeriv_smul_le hφ hG z (by simp)).trans ?_
  exact Finset.sum_nonpos fun i _ => by rw [h _ _ hz,norm_zero,mul_zero]

theorem axis_flat {G : Tube E → F} (hG : ContDiff ℝ ∞ G) (hu : ∀ k, jetU k G = 0) :
    Flat G {x | x.1 = 0} := by
  let u := ContinuousLinearMap.fst ℝ ℝ (ℝ × E)
  have h : NormalZero G u (eU E) univ := by
    rintro k ⟨a,b,x⟩ _ ha
    change a = 0 at ha
    subst a
    rw [← jetU_eq hG k (b,x),hu]
    rfl
  exact fun k x hx => h.flat hG rfl isOpen_univ k x ⟨mem_univ _,hx⟩

end Transverse

end

end NullPenrose.Characteristic.Goursat
