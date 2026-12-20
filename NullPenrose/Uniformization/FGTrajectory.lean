module

public import Mathlib

/-!
# Compact path estimates for the angular generators

The time interval is treated as a compact index set for the Banach space
of continuous paths. Pointwise derivative formulas descend to that space
by the uniform mean-value estimate. Exponential weights give contractions
without restricting the interval length.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

noncomputable section
namespace NullPenrose.Uniformization.FG.Flow

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal

section Profiles

set_option maxSynthPendingDepth 6

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Type} [TopologicalSpace K] [CompactSpace K]

/-- Pointwise application of continuous linear maps. -/
def pointwise (K X Y : Type) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    C(K, X →L[ℝ] Y) →L[ℝ] C(K, X) →L[ℝ] C(K, Y) := by
  let L : C(K, X →L[ℝ] Y) →ₗ[ℝ] C(K, X) →ₗ[ℝ] C(K, Y) := {
    toFun := fun A => {
      toFun := fun u => ⟨fun t => A t (u t), A.continuous.clm_apply u.continuous⟩
      map_add' := fun u v => by ext t; simp
      map_smul' := fun a u => by ext t; simp }
    map_add' := fun A B => by ext u t; rfl
    map_smul' := fun a A => by ext u t; rfl }
  refine L.mkContinuous₂ 1 (fun A u => ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact ((A t).le_opNorm (u t)).trans
    (mul_le_mul (A.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

@[simp] theorem pointwise_apply (A : C(K, X →L[ℝ] Y)) (u : C(K, X)) (t : K) :
    pointwise K X Y A u t = A t (u t) := rfl

/-- Lift a pointwise operation depending continuously on the profile parameter. -/
def superpose (H : C(K × X, Y)) : C(C(K, X), C(K, Y)) :=
  (⟨fun z : C(K, X) × K => H (z.2, z.1 z.2), H.continuous.comp
    (continuous_snd.prodMk continuous_eval)⟩ : C(C(K, X) × K, Y)).curry

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
@[simp] theorem superpose_apply (H : C(K × X, Y)) (u : C(K, X)) (t : K) :
    superpose H u t = H (t, u t) := rfl

/-- Supremum-norm differentiability from pointwise identities and continuity
of the operator-valued derivative. -/
theorem hasFDerivAt_of_evaluations {f : X → C(K, Y)}
    {D : X → X →L[ℝ] C(K, Y)} {x : X}
    (hd : ContinuousAt D x)
    (he : ∀ᶠ z in 𝓝 x, ∀ t : K, HasFDerivAt (fun u => f u t)
      ((ContinuousMap.evalCLM ℝ t) ∘L D z) z) : HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp
    (he.and (hd.eventually (Metric.ball_mem_nhds _ hε)))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let L : C(K, Y) →L[ℝ] Y := ContinuousMap.evalCLM ℝ t
  have hdiff (z : X) (hz : z ∈ ball x δ) : HasFDerivWithinAt
      (fun u => f u t) (L ∘L D z) (ball x δ) z := ((hδ' hz).1 t).hasFDerivWithinAt
  have hnorm (z : X) (hz : z ∈ ball x δ) : ‖L ∘L D z - L ∘L D x‖ ≤ ε := by
    have hb : ‖D z - D x‖ ≤ ε := by
      rw [← dist_eq_norm]; exact (show dist (D z) (D x) < ε from (hδ' hz).2).le
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro v
    exact ((D z v - D x v).norm_coe_le_norm t).trans
      (((D z - D x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  exact (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' hdiff hnorm
    (mem_ball_self hδ) hy

/-- The derivative of a superposition operator is pointwise application
of the lifted pointwise derivative. -/
theorem superpose_derivative {H : C(K × X, Y)} {D : C(K × X, X →L[ℝ] Y)} {u : C(K, X)}
    (h : ∀ᶠ v in 𝓝 u, ∀ t : K, HasFDerivAt (fun z => H (t, z)) (D (t, v t)) (v t)) :
    HasFDerivAt (superpose H) (pointwise K X Y (superpose D u)) u := by
  refine hasFDerivAt_of_evaluations
    (D := fun v => pointwise K X Y (superpose D v))
    (((pointwise K X Y).continuous.comp (superpose D).continuous).continuousAt) ?_
  filter_upwards [h] with v hv
  intro t
  exact (hv t).comp v (ContinuousMap.evalCLM ℝ t).hasFDerivAt

theorem contDiffAt_superpose_succ {H : C(K × X, Y)} {D : C(K × X, X →L[ℝ] Y)}
    {u : C(K, X)} {n : ℕ}
    (h : ∀ᶠ v in 𝓝 u, ∀ t : K, HasFDerivAt (fun z => H (t, z)) (D (t, v t)) (v t))
    (hd : ContDiffAt ℝ n (superpose D) u) :
    ContDiffAt ℝ (↑n + 1) (superpose H) u := by
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun v => pointwise K X Y (superpose D v), ?_, (pointwise K X Y).contDiff.contDiffAt.comp u hd⟩
  exact ⟨_, h.eventually_nhds, fun _ hv => superpose_derivative hv⟩

end Profiles

section Iteration

open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {T : ℝ} (hT : 0 ≤ T) (K : ℝ) (v : E) (f : ℝ → E → E)
  (hf : Continuous (Function.uncurry f))

def extend (u : C(Icc 0 T, E)) (t : ℝ) : E :=
  Real.exp (2*K*t) • u (Set.projIcc 0 T hT t)

omit [CompleteSpace E] in
theorem extend_cont (u : C(Icc 0 T, E)) : Continuous (extend hT K u) := by
  unfold extend
  exact Continuous.smul (by fun_prop) (u.continuous.comp continuous_projIcc)

def update (u : C(Icc 0 T, E)) (t : ℝ) :=
  v + ∫ s in (0:ℝ)..t, f s (extend hT K u s)

omit [CompleteSpace E] in
include hf in
theorem integrand_cont (u : C(Icc 0 T, E)) :
    Continuous (fun t => f t (extend hT K u t)) :=
  hf.comp (continuous_id.prodMk (extend_cont hT K u))

include hf in
theorem deriv_update (u : C(Icc 0 T, E)) (t : ℝ) :
    HasDerivAt (update hT K v f u) (f t (extend hT K u t)) t := by
  have hc := integrand_cont hT K f hf u
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add v

def iterate (hf : Continuous (Function.uncurry f)) (u : C(Icc 0 T, E)) : C(Icc 0 T, E) where
  toFun t := (Real.exp (2*K*t.1))⁻¹ • update hT K v f u t
  continuous_toFun := by
    have hc : Continuous (update hT K v f u) := continuous_iff_continuousAt.mpr
      fun t => (deriv_update hT K v f hf u t).continuousAt
    exact Continuous.smul (by fun_prop (disch := intro; positivity)) (hc.comp continuous_subtype_val)

variable (hK : 0 ≤ K)
  (lip : ∀ t ∈ Icc 0 T, ∀ x y, ‖f t x - f t y‖ ≤ K * ‖x - y‖)

omit [CompleteSpace E] in
include hK lip hf in
theorem update_bound (u w : C(Icc 0 T, E)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖update hT K v f u t - update hT K v f w t‖ ≤ Real.exp (2*K*t) * ‖u-w‖ / 2 := by
  have hu := integrand_cont hT K f hf u
  have hw := integrand_cont hT K f hf w
  let major (s : ℝ) := K * (Real.exp (2*K*s) * ‖u-w‖)
  have hi : IntervalIntegrable major volume 0 t :=
    (show Continuous major by unfold major; fun_prop).intervalIntegrable _ _
  have hd (s : ℝ) : HasDerivAt (fun r => Real.exp (2*K*r)*‖u-w‖/2) (major s) s := by
    refine (((((hasDerivAt_id' s).const_mul (2*K)).exp).mul_const ‖u-w‖).div_const
      2).congr_deriv ?_
    unfold major
    ring
  unfold update
  rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_sub (hu.intervalIntegrable 0 t)
    (hw.intervalIntegrable 0 t)]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.1
    (ae_of_all _ fun s hs => ?_) hi).trans ?_
  · refine (lip s ⟨hs.1.le,hs.2.trans ht.2⟩ _ _).trans ?_
    unfold extend major
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((u-w).norm_coe_le_norm _) (Real.exp_pos _).le) hK

  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi]
    exact sub_le_self _ (by positivity)

include hK lip in
theorem contracting : ContractingWith (1/2 : ℝ≥0) (iterate hT K v f hf) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun u w => ?_)⟩
  rw [dist_eq_norm,dist_eq_norm]
  norm_num
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖(Real.exp (2*K*t.1))⁻¹ • update hT K v f u t -
    (Real.exp (2*K*t.1))⁻¹ • update hT K v f w t‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hp := Real.exp_pos (2*K*t.1)
  rw [inv_mul_le_iff₀ hp]
  linarith [update_bound hT K v f hf hK lip u w t.2]

end Iteration

end NullPenrose.Uniformization.FG.Flow
end
