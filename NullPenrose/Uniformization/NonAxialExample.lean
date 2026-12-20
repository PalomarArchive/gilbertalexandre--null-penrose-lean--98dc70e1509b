module

public import NullPenrose.Uniformization.HalfUniformization

/-!
# A non-axially symmetric family requiring angular displacement

Restrict the constant forms `diag(1+t,1-t,1)` to the tangent planes.
For nonzero `t`, even the quarter-turn about an arbitrary axis fails to
preserve the metric. Two tests at the pole also rule out a purely
conformal change with identity angular map. For sufficiently small `t`
the normalized uniformization theorem supplies a genuine diffeomorphism.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky.Example

noncomputable section

local instance : FunctionScale halfExponent := HolderSpace.scale halfExponent

open Filter Topology Function Matrix
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK GeometricPullback

/-- The quarter-turn about a unit axis. -/
def quarter (n u : V3) := n ⨯₃ u + (n ⬝ᵥ u) • n

lemma quarter_dot {n : V3} (hn : n ⬝ᵥ n = 1) (u v : V3) :
    quarter n u ⬝ᵥ quarter n v = u ⬝ᵥ v := by
  have h : (n ⨯₃ u) ⬝ᵥ n = 0 := by rw [dotProduct_comm, dot_self_cross]
  simp only [quarter, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, cross_dot_cross, dot_self_cross, h, hn, dotProduct_comm u n]
  ring

lemma quarter_axis {n : V3} (hn : n ⬝ᵥ n = 1) : quarter n n = n := by
  simp [quarter, hn]

lemma quarter_plane {n u : V3} (hn : n ⬝ᵥ n = 1) (hu : n ⬝ᵥ u = 0) :
    quarter n u = n ⨯₃ u ∧ quarter n (quarter n u) = -u := by
  simp [quarter, hu, dot_self_cross, cross_cross_eq_smul_sub_smul', hn]

lemma quarter_diag (n : V3) (i : Fin 3) : quarter n (basis i) i = n i ^ 2 := by
  have h : n ⬝ᵥ basis i = n i := (single_dot i n).symm
  rw [quarter, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basis, cross_single_self]
  ring

/-- A necessary symmetry of every metric invariant under all rotations
about `n`. Only quadratic lengths of tangent vectors are tested. -/
def QuarterInvariant (A : M) (n : V3) : Prop :=
  ∀ x y : Sph, pt y = quarter n (pt x) →
    ∀ u : V3, pt x ⬝ᵥ u = 0 →
      mat A x u ⬝ᵥ u = mat A y (quarter n u) ⬝ᵥ quarter n u

/-- The intrinsic restriction of the signed difference of two coordinate squares. -/
def direction (x : Sph) : End3 :=
  ((coord 0).comp (project (pt x))).smulRight (project (pt x) (basis 0)) -
  ((coord 1).comp (project (pt x))).smulRight (project (pt x) (basis 1))

lemma direction_apply (x : Sph) (u : V3) :
    direction x u = project (pt x) u 0 • project (pt x) (basis 0) -
      project (pt x) u 1 • project (pt x) (basis 1) := rfl

lemma direction_tensor : IsTensor direction := by
  intro i j
  exact holder_sub (holder_mul (project_holder 0 j) (project_holder i 0))
    (holder_mul (project_holder 1 j) (project_holder i 1))

lemma direction_pair (x : Sph) (u v : V3) :
    direction x u ⬝ᵥ v =
      project (pt x) u 0 * project (pt x) v 0 - project (pt x) u 1 * project (pt x) v 1 := by
  have he (i : Fin 3) : project (pt x) (basis i) ⬝ᵥ v = project (pt x) v i :=
    (project_symm _ _ _).trans (single_dot _ _).symm
  rw [direction_apply, sub_dotProduct, smul_dotProduct, smul_dotProduct, he, he]
  rfl

def metric (t : ℝ) : M := round + t • entries direction direction_tensor

lemma mat_metric (t : ℝ) (x : Sph) :
    mat (metric t) x = project (pt x) + t • direction x := by
  rw [metric, mat_add, mat_round, mat_smul, mat_entries]

lemma metric_covariant (t : ℝ) : Covariant (metric t) := by
  refine ⟨fun x => ?_, fun x u v => ?_⟩
  · simp [mat_metric, direction_apply, project_self]
  · simp only [mat_metric, add_apply, smul_apply, add_dotProduct, smul_dotProduct,
      smul_eq_mul, direction_pair, project_symm (pt x) u v]
    ring

lemma length (t : ℝ) (x : Sph) {u : V3} (h : pt x ⬝ᵥ u = 0) :
    mat (metric t) x u ⬝ᵥ u = u ⬝ᵥ u + t * (u 0 ^ 2 - u 1 ^ 2) := by
  rw [mat_metric, add_apply, smul_apply, add_dotProduct, smul_dotProduct, direction_pair,
    project_eq h, smul_eq_mul]
  ring

lemma pole₀ : pt north ⬝ᵥ basis 0 = 0 := by simp [pt_north, e3, basis]
lemma pole₁ : pt north ⬝ᵥ basis 1 = 0 := by simp [pt_north, e3, basis]

lemma basis_unit (i : Fin 3) : basis i ⬝ᵥ basis i = 1 := by
  exact (single_dot i (basis i)).symm.trans (by simp [basis])

lemma test_axis {t : ℝ} (ht : t ≠ 0) {n : V3} (hn : n ⬝ᵥ n = 1)
    (h : QuarterInvariant (metric t) n) {u : V3} (hu : pt north ⬝ᵥ u = 0) :
    u 0 ^ 2 - u 1 ^ 2 = quarter n u 0 ^ 2 - quarter n u 1 ^ 2 := by
  obtain ⟨y, hy⟩ := point_of_unit ((quarter_dot hn (pt north) (pt north)).trans (pt_dot_self _))
  have hv : pt y ⬝ᵥ quarter n u = 0 := by rw [hy, quarter_dot hn, hu]
  have he := h north y hy u hu
  rw [length t north hu, length t y hv, quarter_dot hn] at he
  exact mul_left_cancel₀ ht (add_left_cancel he)

/-- This family has no axis of rotational symmetry, regardless of the
choice of north pole. -/
theorem no_axis {t : ℝ} (ht : t ≠ 0) (n : V3) (hn : n ⬝ᵥ n = 1) :
    ¬QuarterInvariant (metric t) n := by
  intro h
  have h₀ : n 0 ^ 2 = 1 := by
    have he := test_axis ht hn h pole₀
    have hu := (quarter_dot hn (basis 0) (basis 0)).trans (basis_unit 0)
    let u := quarter n (basis 0)
    change u ⬝ᵥ u = 1 at hu
    have hq : u 0 = n 0 ^ 2 := quarter_diag n 0
    have hs : u 0 ^ 2 - u 1 ^ 2 = 1 := by rw [← he]; simp [basis]
    rw [dot3] at hu
    nlinarith [sq_nonneg (u 2), sq_nonneg (u 1), sq_nonneg (n 0)]
  have h₁ : n 1 ^ 2 = 1 := by
    have he := test_axis ht hn h pole₁
    have hu := (quarter_dot hn (basis 1) (basis 1)).trans (basis_unit 1)
    let u := quarter n (basis 1)
    change u ⬝ᵥ u = 1 at hu
    have hq : u 1 = n 1 ^ 2 := quarter_diag n 1
    have hs : u 0 ^ 2 - u 1 ^ 2 = -1 := by rw [← he]; simp [basis]
    rw [dot3] at hu
    nlinarith [sq_nonneg (u 2), sq_nonneg (u 0), sq_nonneg (n 1)]
  rw [dot3] at hn
  nlinarith [sq_nonneg (n 2)]

lemma tangent_derivative {F : V3 → V3} (hf : ∀ x, F (pt x) = pt x)
    (x : Sph) (h : ContDiffAt ℝ 1 F (pt x)) {u : V3} (hu : pt x ⬝ᵥ u = 0) :
    fderiv ℝ F (pt x) u = u := by
  have hr : F ∘ radial = radial := funext fun v => hf (pole v)
  have h' : DifferentiableAt ℝ F (radial (pt x)) := by
    rw [radial_pt]
    exact h.differentiableAt one_ne_zero
  have he := fderiv_comp (pt x) h' ((radial_smooth (sph_ne_zero x)).differentiableAt one_ne_zero)
  rw [hr, radial_pt, fderiv_radial_pt] at he
  have hq := DFunLike.congr_fun he u
  rw [ContinuousLinearMap.comp_apply, project_eq hu] at hq
  exact hq.symm

/-- No uniformizer can leave all angles fixed, even for arbitrarily
small nonzero perturbations in this family. -/
theorem angular_change {t : ℝ} (ht : t ≠ 0) {e : E} (he : Uniformizes (metric t) e) :
    ∃ x, changeSky e (pt x) ≠ pt x := by
  by_contra! h
  have h₀ := he north _ _ pole₀ pole₀
  have h₁ := he north _ _ pole₁ pole₁
  rw [length t north pole₀, tangent_derivative h north (changeSky_C1 e north) pole₀, basis_unit] at h₀
  rw [length t north pole₁, tangent_derivative h north (changeSky_C1 e north) pole₁, basis_unit] at h₁
  simp [basis] at h₀ h₁
  exact ht (by linarith)

theorem coercive (t : ℝ) (x : Sph) {u : V3} (hu : pt x ⬝ᵥ u = 0) :
    (1 - |t|) * (u ⬝ᵥ u) ≤ mat (metric t) x u ⬝ᵥ u := by
  rw [length t x hu, dot3]
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self t)) (sq_nonneg (u 1)),
    mul_nonneg (sub_nonneg.mpr (neg_le_abs t)) (sq_nonneg (u 0)),
    mul_nonneg (abs_nonneg t) (sq_nonneg (u 2))]

theorem nonaxial_uniformization :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < 1 ∧
      (∀ n : V3, n ⬝ᵥ n = 1 → ¬QuarterInvariant (metric t) n) ∧
      ∃ e : E, Uniformizes (metric t) e ∧ PositiveDiffeo (changeSky e) ∧
        ∃ x, changeSky e (pt x) ≠ pt x := by
  obtain ⟨ε, hε, C, hC, U, hU, h⟩ := inverse_near_round
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp eventually_diffeo
  have hc : Continuous (fun t : ℝ => ‖metric t - round‖) := by unfold metric; fun_prop
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), ‖metric t - round‖ < ε ∧ C * ‖metric t - round‖ < δ ∧ |t| < 1 := by
    exact (hc.continuousAt.eventually (gt_mem_nhds (by simp [metric, hε]))).and
      (((continuous_const.mul hc).continuousAt.eventually (gt_mem_nhds (by simp [metric, hδ]))).and
        (continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp))))
  filter_upwards [self_mem_nhdsWithin, hb.filter_mono nhdsWithin_le_nhds] with t ht hb
  obtain ⟨e, _, hp, he, _⟩ := h _ (metric_covariant t) hb.1
  exact ⟨hb.2.2, no_axis ht, e, hp, hnear (by rw [dist_zero_right]; exact he.trans_lt hb.2.1),
    angular_change ht hp⟩

end

end NullPenrose.Uniformization.Sky.Example
