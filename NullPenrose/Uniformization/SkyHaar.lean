module

public import NullPenrose.Potential.SphericalPotential

/-!
# Uniqueness of the angular measure

A bounded radial kernel has constant spherical average by rotation
invariance. Double averaging against kernels supported on shrinking
caps identifies any finite rotation-invariant measure with a multiple
of the physical sky probability measure.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential



namespace AngularMeasure

variable {μ : Measure Sph} [IsFiniteMeasure μ]

def kernel (r : ℝ) (x y : Sph) := max (r - dist x y) 0

def invariant (μ : Measure Sph) : Prop :=
  ∀ T : SkyRot, MeasurePreserving T.map μ μ

lemma sky_invariant : invariant skyMeasure := fun T => T.hmp

lemma distance_rotation (T : SkyRot) (x y : Sph) :
    dist (T.map x) (T.map y) = dist x y := by
  change dist (T.map x : Fit.E3) (T.map y : Fit.E3) = dist (x:Fit.E3) (y:Fit.E3)
  rw [dist_eq_norm, dist_eq_norm, norm_eq_sqrt_dotE, norm_eq_sqrt_dotE]
  unfold dotE
  change Real.sqrt ((T.R (pt x) - T.R (pt y)) ⬝ᵥ (T.R (pt x) - T.R (pt y))) = _
  rw [← map_sub, T.hdot]
  rfl

def mass (μ : Measure Sph) (r : ℝ) := ∫ y, kernel r north y ∂μ

omit [IsFiniteMeasure μ] in
lemma constant_mass (h : invariant μ) (r : ℝ) (x : Sph) :
    (∫ y, kernel r x y ∂μ) = mass μ r := by
  obtain ⟨T,rfl⟩ := exists_skyRot x
  rw [← (h T).integral_comp T.measurableEmbedding_map (kernel r (T.map north))]
  simp only [kernel, distance_rotation]
  rfl

lemma kernel_integrable (μ : Measure Sph) [IsFiniteMeasure μ] (r : ℝ) (x : Sph) :
    Integrable (kernel r x) μ :=
  (show Continuous (kernel r x) from
    (continuous_const.sub (continuous_const.dist continuous_id)).max continuous_const)
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma positive {r : ℝ} (hr : 0 < r) : 0 < mass skyMeasure r := by
  have hn : 0 ≤ kernel r north := fun _ => le_max_right _ _
  refine (integral_nonneg hn).lt_of_ne ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg hn (kernel_integrable _ r north)).mp hz.symm
  have hs : (∫ y, kernel r north y ^ 2 ∂skyMeasure) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [he] with y hy
    simp [hy]
  have hc : Continuous (kernel r north) :=
    (continuous_const.sub (continuous_const.dist continuous_id)).max continuous_const
  have hg := eq_zero_of_integral_sq hc hs north
  simp [kernel, hr.le] at hg
  exact hr.ne' hg

omit [IsFiniteMeasure μ] in
lemma kernel_snd (h : invariant μ) (r : ℝ) (y : Sph) :
    (∫ x, kernel r x y ∂μ) = mass μ r := by
  rw [← constant_mass h r y]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [kernel, dist_comm x y])

lemma fubini (h : invariant μ) (r : ℝ) {g : Sph → ℝ} (hg : Continuous g) :
    (∫ x, ∫ y, kernel r x y * g y ∂skyMeasure ∂μ) =
      mass μ r * ∫ y, g y ∂skyMeasure := by
  have hc : Continuous (Function.uncurry fun x y => kernel r x y * g y) := by
    unfold Function.uncurry kernel
    fun_prop
  rw [integral_integral_swap
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [integral_mul_const, kernel_snd h]

lemma scaling (h : invariant μ) (r : ℝ) : mass μ r = μ.real univ * mass skyMeasure r := by
  have he := fubini h r (continuous_const (y := (1:ℝ)))
  simp only [mul_one, constant_mass sky_invariant, integral_const, probReal_univ,
    smul_eq_mul] at he
  exact he.symm

lemma error_estimate (h : invariant μ) {f : Sph → ℝ} (hf : Continuous f)
    {r ε : ℝ} (hr : 0 < r)
    (hs : ∀ ⦃x y⦄, dist x y < r → dist (f x) (f y) < ε) :
    ‖(∫ x, f x ∂μ) - μ.real univ * ∫ y, f y ∂skyMeasure‖ ≤ μ.real univ * ε := by
  let m := mass skyMeasure r
  let g (x : Sph) := ∫ y, kernel r x y * f y ∂skyMeasure
  have hc : Continuous (Function.uncurry fun x y => kernel r x y * f y) := by
    unfold Function.uncurry kernel
    fun_prop
  have hi : Integrable (Function.uncurry fun x y => kernel r x y * f y) (μ.prod skyMeasure) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g μ := hi.integral_prod_left
  have he : ∀ x, ‖m * f x - g x‖ ≤ ε * m := by
    intro x
    have hi' : Integrable (fun y => kernel r x y * f y) skyMeasure := by
      refine integrable_of_continuous ?_
      unfold kernel
      fun_prop
    unfold m g
    rw [← constant_mass sky_invariant r x, ← integral_mul_const,
      ← integral_sub ((kernel_integrable _ _ _).mul_const _) hi', ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((kernel_integrable _ _ _).const_mul _)
      (Eventually.of_forall fun y => ?_)
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (show 0 ≤ kernel r x y from le_max_right _ _)]
    by_cases hy : dist x y < r
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using (hs hy).le)
        (le_max_right _ _)
    simp [kernel, max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))]
  have hf' : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : 0 < m := positive hr
  refine le_of_mul_le_mul_right ?_ hm
  have hnm (v : ℝ) : ‖v‖ * m = ‖m * v‖ := by rw [norm_mul, Real.norm_of_nonneg hm.le, mul_comm]
  rw [hnm, mul_sub, mul_left_comm m]
  have hx : (∫ x, m * f x - g x ∂μ) =
      m * (∫ x, f x ∂μ) - μ.real univ * (m * ∫ y, f y ∂skyMeasure) := by
    unfold g
    rw [integral_sub (hf'.const_mul _) hg, integral_const_mul, fubini h r hf, scaling h]
    unfold m
    ring
  rw [← hx]
  refine (norm_integral_le_of_norm_le (integrable_const (ε*m)) (Eventually.of_forall he)).trans_eq ?_
  rw [integral_const, smul_eq_mul]
  ring

theorem continuous_test (h : invariant μ) {f : Sph → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂μ) = μ.real univ * ∫ x, f x ∂skyMeasure := by
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    tendsto_const_nhds (show Tendsto (fun ε => μ.real univ * ε) (𝓝[>] 0) (𝓝 0) from ?_) ?_))
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_mul (μ.real univ)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨r,hr,hs⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  exact error_estimate h hf hr hs

theorem unique (h : invariant μ) : μ = μ univ • skyMeasure := by
  have : IsFiniteMeasure (μ univ • skyMeasure) :=
    ⟨by simp [measure_lt_top]⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_smul_measure, smul_eq_mul]
  exact continuous_test h f.continuous

end AngularMeasure


end NullPenrose.Uniformization.Bondi
