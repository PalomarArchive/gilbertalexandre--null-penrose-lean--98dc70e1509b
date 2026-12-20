module

public import Mathlib

/-!
# Uniform smooth dependence on parameters over the compact affine interval
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

namespace Transport

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous functions on the parameter interval with the supremum norm. -/
abbrev Paths (V : Type) [TopologicalSpace V] := C(unitInterval, V)

/-- Move the parameter derivative outside the continuous path. -/
def transpose : Paths (E →L[ℝ] F) →L[ℝ] E →L[ℝ] Paths F :=
  LinearMap.mkContinuous
    { toFun := fun A =>
        LinearMap.mkContinuous
          { toFun := fun x => ⟨fun t => A t x, by fun_prop⟩
            map_add' := by intros; ext; simp
            map_smul' := by intros; ext; simp }
          ‖A‖ (fun x => by
            refine ((ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_)
            exact ((A t).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg _)))
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
    1 (fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
      exact ((A t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg _)))

/-- Restrict the second argument to the unit interval, retaining the uniform norm. -/
def family {f : E × ℝ → F} (h : Continuous f) : C(E, Paths F) :=
  ContinuousMap.curry ⟨fun p => f (p.1, p.2), by fun_prop⟩

variable {f : E × ℝ → F}

def first (f : E × ℝ → F) (p : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem first_smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (first f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem first_derivative (h : ContDiff ℝ ∞ f) (x : E) (r : ℝ) :
    HasFDerivAt (fun y => f (y,r)) (first f (x,r)) x :=
  ((h.differentiable (by simp) (x,r)).hasFDerivAt).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) r x))

theorem derivative_family (h : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (family h.continuous)
      (transpose (family (first_smooth h).continuous x)) x := by
  let A := family (first_smooth h).continuous
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.IsLittleO.of_bound fun ε hε => ?_)
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.mp (A.continuous.continuousAt (x := x)) ε hε
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun t => ?_
  apply Convex.norm_image_sub_le_of_norm_fderiv_le' (f := fun z => f (z,t)) (φ := first f (x,t))
    (fun z _ => (first_derivative h z t).differentiableAt) _ (convex_ball x r)
    (Metric.mem_ball_self hr) hy
  intro z hz
  rw [(first_derivative h z t).fderiv]
  exact ((A z - A x).norm_coe_le_norm t).trans
    (le_of_lt (by simpa only [dist_eq_norm] using hb hz))

/-- Joint smoothness implies smoothness into the continuous paths, including
uniform convergence of every parameter derivative. -/
theorem family_smooth (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (family h.continuous) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => simpa using (family h.continuous).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (derivative_family h x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (family h.continuous) =
        fun x => transpose (family (first_smooth h).continuous x) from
      funext fun x => (derivative_family h x).fderiv]
    exact transpose.contDiff.comp (ih (first_smooth h))

end Transport

end

end NullPenrose.Characteristic.Goursat
