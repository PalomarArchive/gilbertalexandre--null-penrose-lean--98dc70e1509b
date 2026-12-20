module

public import NullPenrose.Characteristic.QuasilinearCrossVariation
public import NullPenrose.Restart.CornerCorrection
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Uniqueness of transverse transport along a generator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Reduction

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Tube E → F} {z : ℝ × E} {n : ℕ} {W : Reduction.Wave E F}

variable {V : ℝ} {x : E}

theorem generator_unique {Y Z : ℝ × E → F}
    (hy : ContDiff ℝ ∞ Y) (hz : ContDiff ℝ ∞ Z)
    (hV : 0 < V) (hi : Y (0,x) = Z (0,x)) {M : ℝ}
    (hb : ∀ t ∈ Ioo 0 V, ‖(2 : ℝ) • (D (1,0) Y (t,x) - D (1,0) Z (t,x))‖ ≤
      M * ‖Y (t,x) - Z (t,x)‖) :
    ∀ t ∈ Icc 0 V, Y (t,x) = Z (t,x) := by
  let w (t : ℝ) := Y (t,x) - Z (t,x)
  let d (t : ℝ) := D (1,0) Y (t,x) - D (1,0) Z (t,x)
  have hw : Continuous w := by unfold w; fun_prop
  have hd : Continuous d := by
    have h₁ := (D_smooth hy (1,0)).continuous
    have h₂ := (D_smooth hz (1,0)).continuous
    exact (h₁.sub h₂).comp (continuous_id.prodMk continuous_const)
  have hc : Icc 0 V ⊆ {t | ‖d t‖ ≤ M * ‖w t‖} := by
    rw [← closure_Ioo hV.ne]
    apply closure_minimal _ (isClosed_le hd.norm (continuous_const.mul hw.norm))
    intro t ht
    refine le_trans ?_ (hb t ht)
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  have he (t : ℝ) : HasDerivAt w (d t) t :=
    (generator_derivative hy t x).sub (generator_derivative hz t x)
  intro t ht
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hw.continuousOn (fun t _ => (he t).hasDerivWithinAt) (sub_eq_zero.mpr hi)
    (fun _ ht => hc (Ico_subset_Icc_self ht)) t ht)

theorem difference_bound {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y Z : ℝ → G} {R : G → F}
    (hy : Continuous Y) (hz : Continuous Z) (hR : ContDiff ℝ ∞ R) (V : ℝ) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 V, ‖R (Y t) - R (Z t)‖ ≤ M * ‖Y t - Z t‖ := by
  let T (p : ℝ × ℝ) := (1-p.2) • Z p.1 + p.2 • Y p.1
  have ht : Continuous T := by unfold T; fun_prop
  have hc := ((isCompact_Icc (a := 0) (b := V)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).image ht
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (hR.continuous_fderiv (by simp)).continuousOn
  refine ⟨M,fun t hp => ?_⟩
  apply (convex_segment (𝕜 := ℝ) (Z t) (Y t)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hR.differentiable (by simp) y) _ (left_mem_segment ..) (right_mem_segment ..)
  intro y hy'
  rw [segment_eq_image] at hy'
  obtain ⟨s,hs,rfl⟩ := hy'
  exact hM _ ⟨(t,s),⟨hp,hs⟩,rfl⟩

theorem higher_unique (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hV : 0 < V)
    (h : ∀ t ∈ Ioo 0 V, NearJet (n+1) f g (t,x))
    (hc : ∀ t ∈ Ioo 0 V, NullAt W f (t,x))
    (he : ∀ t ∈ Ioo 0 V, jetU (n+1) (W.op f) (t,x) = jetU (n+1) (W.op g) (t,x))
    (hi : jetU (n+2) f (0,x) = jetU (n+2) g (0,x)) :
    ∀ t ∈ Icc 0 V, jetU (n+2) f (t,x) = jetU (n+2) g (t,x) := by
  have hs : Continuous (fun t : ℝ => W.matrix (n+1) f (t,x)) :=
    (W.matrix_smooth hf _).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := V)).exists_bound_of_continuousOn hs.continuousOn
  apply generator_unique (jetU_smooth hf _) (jetU_smooth hg _) hV hi (M := M)
  intro t ht
  have hv := local_variation hf hg (h t ht) (hc t ht)
  rw [he t ht,sub_self] at hv
  rw [← sub_eq_zero.mp hv.symm]
  exact ((W.matrix _ f _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (hM t (Ioo_subset_Icc_self ht)) (norm_nonneg _))

theorem first_unique (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hV : 0 < V)
    (h : ∀ t ∈ Ioo 0 V, NearJet 0 f g (t,x))
    (hc : ∀ t ∈ Ioo 0 V, NullAt W f (t,x))
    (he : ∀ t ∈ Ioo 0 V, W.op f (0,t,x) = W.op g (0,t,x))
    (hi : jetU 1 f (0,x) = jetU 1 g (0,x)) :
    ∀ t ∈ Icc 0 V, jetU 1 f (t,x) = jetU 1 g (t,x) := by
  have hs : Continuous (fun t : ℝ => state f (0,t,x)) :=
    (state_smooth hf).continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hz (w : Tube E → F) (hw : ContDiff ℝ ∞ w) :
      Continuous (fun t : ℝ => (state f (0,t,x),jetU 1 w (t,x))) :=
    hs.prodMk ((jetU_smooth hw _).continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨M,hM⟩ := difference_bound (hz f hf) (hz g hg) W.hq V
  apply generator_unique (jetU_smooth hf _) (jetU_smooth hg _) hV hi (M := M)
  intro t ht
  rw [local_first_variation hf hg (h t ht) (hc t ht) (he t ht)]
  simpa only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    using hM t (Ioo_subset_Icc_self ht)

/-- Agreement of the jets at the corner propagates along the full
generator. At order one the equation is nonlinear. Every subsequent
difference satisfies the exact homogeneous linear transport equation. -/
theorem transport_jets {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hV : 0 < V)
    (hc : ∀ t ∈ Ioo 0 V, ∀ x ∈ Ω, NullAt W f (t,x))
    (he : ∀ k, ∀ t ∈ Ioo 0 V, ∀ x ∈ Ω, jetU k (W.op f) (t,x) = jetU k (W.op g) (t,x))
    (h₀ : ∀ t ∈ Icc 0 V, ∀ x ∈ Ω, f (0,t,x) = g (0,t,x))
    (hi : ∀ k, ∀ x ∈ Ω, jetU k f (0,x) = jetU k g (0,x)) :
    ∀ k, ∀ x ∈ Ω, ∀ t ∈ Icc 0 V, jetU k f (t,x) = jetU k g (t,x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hx
    cases k with
    | zero => exact fun t ht => h₀ t ht x hx
    | succ n =>
      have h (t) (ht : t ∈ Ioo 0 V) : NearJet n f g (t,x) := by
        have hq : (t,x) ∈ Ioo 0 V ×ˢ Ω := ⟨ht,hx⟩
        filter_upwards [(isOpen_Ioo.prod hΩ).eventually_mem hq] with y hy
        intro k hk
        have hh := ih k (Nat.lt_succ_of_le hk) _ hy.2 _ (Ioo_subset_Icc_self hy.1)
        rw [jetU_eq hf,jetU_eq hg] at hh
        exact hh
      cases n with
      | zero =>
        exact first_unique hf hg hV h (fun t ht => hc t ht x hx)
          (fun t ht => he 0 t ht x hx) (hi _ x hx)
      | succ n =>
        exact higher_unique hf hg hV h (fun t ht => hc t ht x hx)
          (fun t ht => he _ t ht x hx) (hi _ x hx)

end NullPenrose.Characteristic.Goursat.Crossing
