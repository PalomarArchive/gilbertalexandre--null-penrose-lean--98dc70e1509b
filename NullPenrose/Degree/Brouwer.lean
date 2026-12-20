module

public import NullPenrose.Degree.NoRetraction
public import NullPenrose.Degree.ConvexProjection
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The Brouwer fixed-point theorem

* `not_contDiff_fixedPointFree_closedBall`: a `C¹` map with `‖h x‖ < 1` and `h x ≠ x` on the
  closed unit ball yields, by following the ray from `h x` through `x` to the sphere, the explicit
  `C¹` retraction `r x = x + τ(x) (x - h x)` with
  `τ = (-⟪x, u⟫ + √(⟪x, u⟫² + ‖u‖²(1 - ‖x‖²))) / ‖u‖²`, `u = x - h x`, which contradicts
  `not_exists_C1_retraction`.
* `brouwer_closedBall`: every continuous self-map of the closed unit ball of a finite-dimensional
  real inner product space has a fixed point. A fixed-point-free map is approximated by a smooth
  map (`UniformContinuous.exists_contDiff_dist_le`, after extending it by the nearest-point
  projection) that is still fixed-point free and maps into the open ball.
* `brouwer_fixedPoint`: every continuous self-map of a nonempty compact convex subset of a
  finite-dimensional real normed space has a fixed point (nearest-point retraction onto the set,
  after the linear identification `toEuclidean` with a Euclidean space).
-/

@[expose] public section

namespace NullPenrose.Degree

noncomputable section

open Set Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A `C¹` map of the closed unit ball into the open unit ball has a fixed point. -/
lemma not_contDiff_fixedPointFree_closedBall {h : E → E} (hh : ContDiff ℝ 1 h)
    (hlt : ∀ x ∈ closedBall (0 : E) 1, ‖h x‖ < 1)
    (hne : ∀ x ∈ closedBall (0 : E) 1, h x ≠ x) : False := by
  set u : E → E := fun x => x - h x with hu_def
  set a : E → ℝ := fun x => inner ℝ x (u x) with ha_def
  set b : E → ℝ := fun x => ‖u x‖ ^ 2 with hb_def
  set D : E → ℝ := fun x => a x ^ 2 + b x * (1 - ‖x‖ ^ 2) with hD_def
  set τ : E → ℝ := fun x => (-a x + Real.sqrt (D x)) / b x with hτ_def
  set r : E → E := fun x => x + τ x • u x with hr_def
  set U : Set E := {x | u x ≠ 0} ∩ {x | 0 < D x} with hU_def
  have hu : ContDiff ℝ 1 u := contDiff_id.sub hh
  have ha : ContDiff ℝ 1 a := contDiff_id.inner ℝ hu
  have hb : ContDiff ℝ 1 b := hu.norm_sq ℝ
  have hD : ContDiff ℝ 1 D := (ha.pow 2).add (hb.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))
  have hUo : IsOpen U :=
    (isOpen_ne_fun hu.continuous continuous_const).inter (isOpen_lt continuous_const hD.continuous)
  have hapos : ∀ x : E, ‖x‖ = 1 → 0 < a x := by
    intro x hx
    have hxB : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.2 hx.le
    have h1 : a x = ‖x‖ ^ 2 - inner ℝ x (h x) := by
      simp only [a, u, inner_sub_right, real_inner_self_eq_norm_sq]
    have h2 := real_inner_le_norm x (h x)
    rw [h1, hx]
    rw [hx, one_mul] at h2
    linarith [hlt x hxB]
  have hBU : closedBall (0 : E) 1 ⊆ U := by
    intro x hx
    have hux : u x ≠ 0 := sub_ne_zero.2 (hne x hx).symm
    refine ⟨hux, ?_⟩
    have hbx : 0 < b x := by simp only [b]; positivity
    rw [mem_closedBall_zero_iff] at hx
    show 0 < a x ^ 2 + b x * (1 - ‖x‖ ^ 2)
    rcases hx.lt_or_eq with hx1 | hx1
    · have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      positivity
    · have := hapos x hx1
      rw [hx1]
      nlinarith
  have hr : ContDiffOn ℝ 1 r U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hbx : b x ≠ 0 := by simp only [b]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx.1)
    have hsq : ContDiffAt ℝ 1 (fun y => Real.sqrt (D y)) x := hD.contDiffAt.sqrt hx.2.ne'
    exact contDiffAt_id.add
      (((ha.contDiffAt.neg.add hsq).div hb.contDiffAt hbx).smul hu.contDiffAt)
  have hsph : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1 := by
    intro x hx
    have hxU := hBU hx
    have hbx : 0 < b x := by
      simp only [b]; exact pow_pos (norm_pos_iff.2 hxU.1) 2
    set s := Real.sqrt (D x)
    have hs : s ^ 2 = a x ^ 2 + b x * (1 - ‖x‖ ^ 2) := Real.sq_sqrt hxU.2.le
    have hτb : τ x * b x = s - a x := by
      simp only [τ]; rw [div_mul_cancel₀ _ hbx.ne']; ring
    have h2' : τ x * (s + a x) * b x = (1 - ‖x‖ ^ 2) * b x := by
      linear_combination (s + a x) * hτb + hs
    have h2 : τ x * (s + a x) = 1 - ‖x‖ ^ 2 := mul_right_cancel₀ hbx.ne' h2'
    have hexp : ‖r x‖ ^ 2 = ‖x‖ ^ 2 + 2 * τ x * a x + τ x ^ 2 * b x := by
      simp only [r, a, b]
      rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have h1 : ‖r x‖ ^ 2 = 1 := by
      rw [hexp]; linear_combination τ x * hτb + h2
    have := norm_nonneg (r x)
    nlinarith
  have hfix : ∀ x : E, ‖x‖ = 1 → r x = x := by
    intro x hx
    have hax := hapos x hx
    have hDx : D x = a x ^ 2 := by simp only [D, hx]; ring
    have hsx : Real.sqrt (D x) = a x := by rw [hDx, Real.sqrt_sq hax.le]
    simp only [r, τ, hsx, neg_add_cancel, zero_div, zero_smul, add_zero]
  exact not_exists_C1_retraction hUo hBU hr hsph hfix

/-- **Brouwer fixed-point theorem** for the closed unit ball of a finite-dimensional real inner
product space. -/
theorem brouwer_closedBall {f : E → E} (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hmaps : MapsTo f (closedBall (0 : E) 1) (closedBall (0 : E) 1)) :
    ∃ x ∈ closedBall (0 : E) 1, f x = x := by
  by_contra hno
  have hno' : ∀ x ∈ closedBall (0 : E) 1, f x ≠ x := fun x hx hfx => hno ⟨x, hx, hfx⟩
  have hcpt := isCompact_closedBall (0 : E) 1
  obtain ⟨x₀, hx₀, hmin⟩ := hcpt.exists_isMinOn (nonempty_closedBall.2 zero_le_one)
    (hf.sub continuousOn_id).norm
  set m := ‖f x₀ - x₀‖ with hm_def
  have hm : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 (hno' x₀ hx₀))
  have hmin' : ∀ x ∈ closedBall (0 : E) 1, m ≤ ‖f x - x‖ := fun x hx => hmin hx
  -- extension by the nearest-point projection
  have hBne : (closedBall (0 : E) 1).Nonempty := nonempty_closedBall.2 zero_le_one
  have hBc : IsComplete (closedBall (0 : E) 1) := hcpt.isComplete
  have hBconv : Convex ℝ (closedBall (0 : E) 1) := convex_closedBall 0 1
  set P := convexProj (closedBall (0 : E) 1)
  have hPm : ∀ x, P x ∈ closedBall (0 : E) 1 := convexProj_mem hBne hBc hBconv
  have hPfix : ∀ x ∈ closedBall (0 : E) 1, P x = x := fun x hx => convexProj_of_mem hBc hBconv hx
  have hPd : ∀ x y, dist (P x) (P y) ≤ dist x y := dist_convexProj_le hBne hBc hBconv
  have hfu := hcpt.uniformContinuousOn_of_continuous hf
  have hgu : UniformContinuous (fun x => f (P x)) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.1 hfu ε hε
    exact ⟨δ, hδ, fun {a b} hab => hfδ _ (hPm a) _ (hPm b) ((hPd a b).trans_lt hab)⟩
  obtain ⟨k, hk, hkg⟩ := hgu.exists_contDiff_dist_le (by positivity : 0 < m / 4)
  set c : ℝ := (1 + m / 4)⁻¹ with hc_def
  have hc0 : 0 < c := by positivity
  have hc1 : c * (1 + m / 4) = 1 := inv_mul_cancel₀ (by positivity)
  set h : E → E := fun x => c • k x with hh_def
  have hhC : ContDiff ℝ 1 h := (hk.const_smul c).of_le (by exact_mod_cast le_top)
  have hkx : ∀ x ∈ closedBall (0 : E) 1, ‖k x - f x‖ < m / 4 := fun x hx => by
    have := hkg x
    rwa [dist_eq_norm, hPfix x hx] at this
  have hfx : ∀ x ∈ closedBall (0 : E) 1, ‖f x‖ ≤ 1 := fun x hx =>
    mem_closedBall_zero_iff.1 (hmaps hx)
  have hknorm : ∀ x ∈ closedBall (0 : E) 1, ‖k x‖ < 1 + m / 4 := fun x hx => by
    have := norm_le_insert' (k x) (f x)
    linarith [hkx x hx, hfx x hx, norm_sub_norm_le (k x) (f x)]
  have hlt : ∀ x ∈ closedBall (0 : E) 1, ‖h x‖ < 1 := fun x hx => by
    simp only [h, norm_smul, Real.norm_of_nonneg hc0.le]
    calc c * ‖k x‖ < c * (1 + m / 4) := mul_lt_mul_of_pos_left (hknorm x hx) hc0
      _ = 1 := hc1
  have hhf : ∀ x ∈ closedBall (0 : E) 1, ‖h x - f x‖ < m / 2 := fun x hx => by
    have e1 : h x - f x = (c - 1) • k x + (k x - f x) := by
      simp only [h, sub_smul, one_smul]; abel
    have e2 : ‖(c - 1) • k x‖ < m / 4 := by
      have hc1' : 1 - c = c * (m / 4) := by linear_combination (-1 : ℝ) * hc1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by nlinarith), neg_sub, hc1']
      calc c * (m / 4) * ‖k x‖ < c * (m / 4) * (1 + m / 4) :=
            mul_lt_mul_of_pos_left (hknorm x hx) (by positivity)
        _ = m / 4 := by linear_combination (m / 4) * hc1
    rw [e1]
    calc ‖(c - 1) • k x + (k x - f x)‖ ≤ ‖(c - 1) • k x‖ + ‖k x - f x‖ := norm_add_le _ _
      _ < m / 4 + m / 4 := add_lt_add e2 (hkx x hx)
      _ = m / 2 := by ring
  have hne : ∀ x ∈ closedBall (0 : E) 1, h x ≠ x := by
    intro x hx hhx
    have h1 := hmin' x hx
    have h2 := hhf x hx
    rw [hhx, norm_sub_rev] at h2
    linarith
  exact not_contDiff_fixedPointFree_closedBall hhC hlt hne

/-- Brouwer for a nonempty compact convex subset of a finite-dimensional real inner product
space. -/
theorem brouwer_of_isCompact_convex_inner {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K) (hmaps : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  set P := convexProj K
  have hPc : Continuous P := continuous_convexProj hne hK.isComplete hKc
  have hPm : ∀ x, P x ∈ K := convexProj_mem hne hK.isComplete hKc
  set g : E → E := fun x => R⁻¹ • f (P (R • x)) with hg_def
  have hfP : Continuous fun y => f (P y) := hf.comp_continuous hPc hPm
  have hg : ContinuousOn g (closedBall 0 1) :=
    (continuous_const.smul (hfP.comp (continuous_const.smul continuous_id))).continuousOn
  have hgm : MapsTo g (closedBall 0 1) (closedBall 0 1) := by
    intro x _
    have h1 := mem_closedBall_zero_iff.1 (hKR (hmaps (hPm (R • x))))
    rw [mem_closedBall_zero_iff]
    simp only [g, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
    calc R⁻¹ * ‖f (P (R • x))‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ hR.ne'
  obtain ⟨x, -, hgx⟩ := brouwer_closedBall hg hgm
  have h1 : f (P (R • x)) = R • x := by
    have h0 : R • g x = f (P (R • x)) := by
      simp only [g, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    rw [← h0, hgx]
  have h2 : R • x ∈ K := h1 ▸ hmaps (hPm _)
  have h3 : P (R • x) = R • x := convexProj_of_mem hK.isComplete hKc h2
  rw [h3] at h1
  exact ⟨R • x, h2, h1⟩

/-- **Brouwer fixed-point theorem.** Every continuous self-map of a nonempty compact convex subset
of a finite-dimensional real normed space has a fixed point. -/
theorem brouwer_fixedPoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set V} (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty)
    {f : V → V} (hf : ContinuousOn f K) (hmaps : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
  set K' := e '' K
  have hK' : IsCompact K' := hK.image e.continuous
  have hKc' : Convex ℝ K' := by
    simpa [K'] using hKc.linear_image (e : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))
  set f' := fun y => e (f (e.symm y))
  have hsymm : MapsTo e.symm K' K := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hf' : ContinuousOn f' K' :=
    e.continuous.comp_continuousOn (hf.comp e.symm.continuous.continuousOn hsymm)
  have hm' : MapsTo f' K' K' := fun y hy => ⟨_, hmaps (hsymm hy), rfl⟩
  obtain ⟨y, hy, hfy⟩ := brouwer_of_isCompact_convex_inner hK' hKc' (hne.image e) hf' hm'
  refine ⟨e.symm y, hsymm hy, ?_⟩
  apply e.injective
  simpa [f'] using hfy

end

end NullPenrose.Degree
