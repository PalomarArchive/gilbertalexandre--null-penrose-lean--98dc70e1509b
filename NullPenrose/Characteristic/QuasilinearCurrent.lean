module

public import NullPenrose.Characteristic.QuasilinearDivergence

/-!
# Continuous energy current for a symmetrized hyperbolic system

The principal terms cancel in the spacetime divergence. Compactness
controls the derivatives of the symmetrizer and the spatial fluxes.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Propagation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Point → Bilinear F} {A : Axis → Point → (F →L[ℝ] F)}
  {u : Point → F} {p : Point} {D : Set Point} {M : ℝ}

def time : Point := (1,0)

def space (j : Axis) : Point := (0,Pi.single j 1)

def residual (A : Axis → Point → (F →L[ℝ] F)) (u : Point → F) (p : Point) : F :=
  fderiv ℝ u p time - ∑ j, A j p (fderiv ℝ u p (space j))

def flux (H : Point → Bilinear F) (A : Axis → Point → (F →L[ℝ] F))
    (j : Axis) (p : Point) : Bilinear F := (H p).comp (A j p)

def quadratic (H : Point → Bilinear F) (u : Point → F) (p : Point) : ℝ :=
  H p (u p) (u p)

structure Symmetrizes (H : Point → Bilinear F) (A : Axis → Point → (F →L[ℝ] F))
    (p : Point) : Prop where
  regular : ContDiffAt ℝ 1 H p
  operators : ∀ j, ContDiffAt ℝ 1 (A j) p
  symmetric : ∀ x y, H p x y = H p y x
  positive : ∀ x, x ≠ 0 → 0 < H p x x
  principal : ∀ j x y, flux H A j p x y = flux H A j p y x

theorem Symmetrizes.nonneg (h : Symmetrizes H A p) (x : F) : 0 ≤ H p x x := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp
  exact (h.positive _ hne).le

theorem Symmetrizes.regular_flux (h : Symmetrizes H A p) (j : Axis) :
    ContDiffAt ℝ 1 (flux H A j) p := h.regular.clm_comp (h.operators j)

theorem regular_quadratic (h : ContDiffAt ℝ 1 H p) (hu : ContDiffAt ℝ 1 u p) :
    ContDiffAt ℝ 1 (quadratic H u) p := (h.clm_apply hu).clm_apply hu

theorem derivative_quadratic (h : ContDiffAt ℝ 1 H p)
    (hs : ∀ x y, H p x y = H p y x)
    (hu : ContDiffAt ℝ 1 u p) (z : Point) :
    fderiv ℝ (quadratic H u) p z =
      2 * H p (fderiv ℝ u p z) (u p) + fderiv ℝ H p z (u p) (u p) := by
  have hd := hu.differentiableAt one_ne_zero
  unfold quadratic
  rw [fderiv_clm_apply ((h.clm_apply hu).differentiableAt one_ne_zero) hd,
    fderiv_clm_apply (h.differentiableAt one_ne_zero) hd]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [hs (u p) (fderiv ℝ u p z)]
  ring

def coefficient (H : Point → Bilinear F) (A : Axis → Point → (F →L[ℝ] F))
    (p : Point) : Bilinear F :=
  fderiv ℝ H p time - ∑ j, fderiv ℝ (flux H A j) p (space j)

theorem continuous_coefficient (hs : ∀ p ∈ D, Symmetrizes H A p) :
    ContinuousOn (coefficient H A) D := by
  apply ContinuousOn.sub
  · intro p hp
    exact ((hs p hp).regular.continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  · refine continuousOn_finsetSum _ fun j _ p hp => ?_
    exact (((hs p hp).regular_flux j).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt

/-- All differentiated unknowns in the divergence combine into the residual. -/
theorem current_identity (h : Symmetrizes H A p) (hu : ContDiffAt ℝ 1 u p) :
    fderiv ℝ (quadratic H u) p time -
      (∑ j, fderiv ℝ (quadratic (flux H A j) u) p (space j)) =
    2 * H p (residual A u p) (u p) + coefficient H A p (u p) (u p) := by
  rw [derivative_quadratic h.regular h.symmetric hu]
  simp_rw [fun j => derivative_quadratic (h.regular_flux j) (h.principal j) hu (space j)]
  simp only [residual, coefficient, map_sub, map_sum, sub_apply,
    sum_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    flux, ContinuousLinearMap.comp_apply]
  ring

/-- Uniform coercivity on the compact part of the spacetime where the
energy identity is used. -/
theorem coercive [FiniteDimensional ℝ F] (hc : IsCompact D)
    (hs : ∀ p ∈ D, Symmetrizes H A p) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ p ∈ D, ∀ x, μ * ‖x‖^2 ≤ H p x x := by
  let q := fun z : Point × F => H z.1 z.2 z.2
  have hq : ContinuousOn q (D ×ˢ sphere (0 : F) 1) := by
    intro z hz
    exact ((((hs _ hz.1).regular.continuousAt.comp continuousAt_fst).clm_apply
      continuousAt_snd).clm_apply continuousAt_snd).continuousWithinAt
  have hmin : ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ D ×ˢ sphere (0 : F) 1, μ ≤ q z := by
    by_cases hne : (D ×ˢ sphere (0 : F) 1).Nonempty
    · obtain ⟨z,hz,he⟩ := (hc.prod (isCompact_sphere _ _)).exists_isMinOn hne hq
      have hx : z.2 ≠ 0 := norm_ne_zero_iff.mp
        (by rw [mem_sphere_zero_iff_norm.mp hz.2]; exact one_ne_zero)
      exact ⟨q z,(hs _ hz.1).positive _ hx,fun _ hy => he hy⟩
    exact ⟨1,zero_lt_one,fun z hz => (hne ⟨z,hz⟩).elim⟩
  obtain ⟨μ,hμ,hbound⟩ := hmin
  refine ⟨μ,hμ,fun p hp x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hpos := norm_pos_iff.mpr hx
  have he := hbound (p,‖x‖⁻¹ • x) ⟨hp,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
  simp only [q, map_smul, smul_apply, smul_eq_mul] at he
  field_simp at he
  nlinarith

theorem dominates [FiniteDimensional ℝ F] (hc : IsCompact D)
    (hs : ∀ p ∈ D, Symmetrizes H A p) {m : Point → ℝ} (hm : ContinuousOn m D) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ D, ∀ x, m p * ‖x‖^2 ≤ K * H p x x := by
  obtain ⟨μ,hμ,h₁⟩ := coercive hc hs
  obtain ⟨R,h₂⟩ := hc.exists_bound_of_continuousOn hm
  have hpos : 0 < (|R|+1)/μ := by positivity
  refine ⟨_, hpos, fun p hp x => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₁ p hp x) hpos.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hμ.ne']
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    ((h₂ p hp).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))) (sq_nonneg _)

theorem bilinear_bound (B : Bilinear F) (x y : F) :
    B x y ≤ ‖B‖ * ‖x‖ * ‖y‖ :=
  (le_abs_self _).trans (B.le_opNorm₂ x y)

/-- A single growth constant works on any subset of the box on which
the equation is homogeneous up to bounded lower-order terms. -/
theorem energy_rate [FiniteDimensional ℝ F] (hc : IsCompact D)
    (hs : ∀ p ∈ D, Symmetrizes H A p) (M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ D, ∀ u : Point → F, ContDiffAt ℝ 1 u p →
      ‖residual A u p‖ ≤ M * ‖u p‖ →
      fderiv ℝ (quadratic H u) p time -
        (∑ j, fderiv ℝ (quadratic (flux H A j) u) p (space j)) ≤ K * quadratic H u p := by
  have hH : ContinuousOn H D := fun p hp => (hs p hp).regular.continuousAt.continuousWithinAt
  obtain ⟨K, hK, h⟩ := dominates hc hs
    (m := fun p => 2 * ‖H p‖ * M + ‖coefficient H A p‖)
    (((continuousOn_const.mul hH.norm).mul continuousOn_const).add (continuous_coefficient hs).norm)
  refine ⟨K,hK,fun p hp u hu hr => ?_⟩
  rw [current_identity (hs _ hp) hu]
  refine le_trans ?_ (h p hp (u p))
  calc
    _ ≤ 2 * (‖H p‖ * (M * ‖u p‖) * ‖u p‖) + ‖coefficient H A p‖ * ‖u p‖ * ‖u p‖ := by
      refine add_le_add (mul_le_mul_of_nonneg_left ((bilinear_bound _ _ _).trans ?_)
        (by norm_num)) (bilinear_bound _ _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end Propagation

end NullPenrose.Characteristic.Quasilinear
