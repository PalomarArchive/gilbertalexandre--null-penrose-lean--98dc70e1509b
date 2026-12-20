module

public import NullPenrose.Uniformization.BondiJointDecay

/-!
# Finite differentiated orders

The bound is locally uniform in the angular coordinates. We record
it through a finite number of ambient derivatives and separate the
stronger radial weights when changing the parameter.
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
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

open Asymptotics
open scoped ContDiff

variable {Y Z W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m n k : ℕ} {F : Base3 → Y} {G : Base3 → Z}

def Order (n : ℕ) : (k : ℕ) → {Y : Type*} → [NormedAddCommGroup Y] → [NormedSpace ℝ Y] →
    (Base3 → Y) → Prop
  | 0, _, _, _, f => Continuous f ∧ Uniform n f
  | k+1, _, _, _, f => Differentiable ℝ f ∧ Uniform n f ∧ Order n k (fderiv ℝ f)

omit [NormedSpace ℝ Y] in
lemma Uniform.lower {m : ℕ} (h : Uniform n F) (hm : m ≤ n) : Uniform m F := by
  rw [uniform_iff] at h ⊢
  intro x
  refine IsBigO.trans (IsBigO.of_bound' ?_) (h x)
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 1)] with z hz
  have hp := zero_le_one.trans hz
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz hm) (norm_nonneg _)

lemma Uniform.linear (h : Uniform n F) (A : Y →L[ℝ] Z) : Uniform n (fun z => A (F z)) :=
  h.bound_product (q := fun _ => ‖A‖) (fun _ => ⟨_,tendsto_const_nhds⟩)
    (fun _ => Eventually.of_forall fun _ => (A.le_opNorm _).trans_eq (mul_comm _ _))

lemma Uniform.bilinear (h : Uniform n F) (g : Uniform m G) (A : Y →L[ℝ] Z →L[ℝ] W) :
    Uniform (n+m) (fun z => A (F z) (G z)) := by
  rw [uniform_iff] at h g ⊢
  intro x
  refine IsBigO.trans (IsBigO.of_bound' ?_)
    (show (fun z => ‖A‖ * (z.1 ^ n * ‖F z‖ * (z.1 ^ m * ‖G z‖))) =O[skyEnd x]
      (fun _ => (1:ℝ)) from by
        simpa only [mul_one] using ((h x).mul (g x)).const_mul_left ‖A‖)
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (A.le_opNorm₂ _ _) (by positivity)).trans_eq
    (by rw [pow_add]; ring)

namespace Order

lemma continuous (h : Order n k F) : Continuous F := by
  cases k with
  | zero => exact h.1
  | succ k => exact h.1.continuous

lemma value (h : Order n k F) : Uniform n F := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.2.1

lemma diff (h : Order n (k+1) F) : Differentiable ℝ F := h.1

lemma derivative (h : Order n (k+1) F) : Order n k (fderiv ℝ F) := h.2.2

lemma smooth (h : Order n k F) : ContDiff ℝ k F := by
  induction k generalizing Y with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using h.continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    exact ⟨h.diff,by simp,ih h.derivative⟩

lemma weaken (h : Order n k F) (hm : m ≤ n) : Order m k F := by
  induction k generalizing Y with
  | zero => exact ⟨h.continuous, h.value.lower hm⟩
  | succ k ih => exact ⟨h.diff,h.value.lower hm,ih h.derivative⟩

lemma lower (h : Order n (k+1) F) : Order n k F := by
  induction k generalizing Y with
  | zero => exact ⟨h.continuous, h.value⟩
  | succ k ih => exact ⟨h.diff,h.value,ih h.derivative⟩

lemma of_le (h : Order n k F) {j : ℕ} (hj : j ≤ k) : Order n j F := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih h.lower

lemma second (h : Order n 2 F) : Uniform2 n F :=
  ⟨by simpa using h.smooth,h.value,h.derivative.value,h.derivative.derivative.value⟩

lemma add {H : Base3 → Y} (h : Order n k F) (g : Order n k H) :
    Order n k (fun z => F z + H z) := by
  have hv := h.value.add g.value
  induction k generalizing Y with
  | zero => exact ⟨h.continuous.add g.continuous,hv⟩
  | succ k ih =>
    refine ⟨h.diff.add g.diff,hv,?_⟩
    rw [show fderiv ℝ (fun z => F z + H z) =
      fun z => fderiv ℝ F z + fderiv ℝ H z from funext fun z =>
        ((h.diff z).hasFDerivAt.add (g.diff z).hasFDerivAt).fderiv]
    exact ih h.derivative g.derivative (h.derivative.value.add g.derivative.value)

lemma linear (h : Order n k F) (A : Y →L[ℝ] Z) : Order n k (fun z => A (F z)) := by
  induction k generalizing Y Z with
  | zero => exact ⟨A.continuous.comp h.continuous,h.value.linear A⟩
  | succ k ih =>
    refine ⟨A.differentiable.comp h.diff,h.value.linear A,?_⟩
    rw [show fderiv ℝ (fun z => A (F z)) =
      fun z => (A.postcomp Base3) (fderiv ℝ F z) from funext fun z =>
        (A.hasFDerivAt.comp z (h.diff z).hasFDerivAt).fderiv]
    exact ih h.derivative _

lemma bilinear (h : Order n k F) (g : Order m k G) (A : Y →L[ℝ] Z →L[ℝ] W) :
    Order (n+m) k (fun z => A (F z) (G z)) := by
  induction k generalizing Y Z W with
  | zero =>
    exact ⟨(A.continuous.comp h.continuous).clm_apply g.continuous,
      h.value.bilinear g.value A⟩
  | succ k ih =>
    have hd := fun z => (A.hasFDerivAt.comp z (h.diff z).hasFDerivAt).clm_apply
      (g.diff z).hasFDerivAt
    refine ⟨fun z => (hd z).differentiableAt,h.value.bilinear g.value A,?_⟩
    let B := (ContinuousLinearMap.compL ℝ Base3 Z W).comp A
    let C := ((ContinuousLinearMap.compL ℝ Base3 Y W).comp A.flip).flip
    rw [show fderiv ℝ (fun z => A (F z) (G z)) =
      fun z => B (F z) (fderiv ℝ G z) + C (fderiv ℝ F z) (G z)
      from funext fun z => (hd z).fderiv]
    exact (ih h.lower g.derivative B).add (ih h.derivative g.lower C)

lemma smul {a : Base3 → ℝ} (h : Order m k a) (g : Order n k F) :
    Order (m+n) k (fun z => a z • F z) :=
  h.bilinear g (ContinuousLinearMap.lsmul ℝ ℝ)

lemma neg (h : Order n k F) : Order n k (fun z => -F z) :=
  h.linear (-(ContinuousLinearMap.id ℝ Y))

lemma sub {H : Base3 → Y} (h : Order n k F) (g : Order n k H) :
    Order n k (fun z => F z - H z) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma fixed {f : V3 → Y} (h : ContDiff ℝ k f) :
    Order 0 k (fun z => f z.2) := by
  induction k generalizing Y with
  | zero =>
    refine ⟨h.continuous.comp continuous_snd, uniform_iff.mpr fun x => ?_⟩
    simp only [pow_zero,one_mul]
    exact ((h.continuous.tendsto _).comp (sky_limit x)).norm.isBigO_one ℝ
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at h
    have hd := fun z : Base3 => (h.1 z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ))
    refine ⟨fun z => (hd z).differentiableAt,uniform_iff.mpr ?_,?_⟩
    · intro x
      simp only [pow_zero,one_mul]
      exact ((h.1.continuous.tendsto _).comp (sky_limit x)).norm.isBigO_one ℝ
    let B := (ContinuousLinearMap.compL ℝ Base3 V3 Y).flip (ContinuousLinearMap.snd ℝ ℝ V3)
    rw [show fderiv ℝ (fun z : Base3 => f z.2) = fun z => B (fderiv ℝ f z.2)
      from funext fun z => (hd z).fderiv]
    exact (ih h.2.2).linear B

lemma integrate [CompleteSpace Y] (h : Order (n+1) k F) (hn : 0 < n) :
    Order n k (primitive F) := by
  induction k generalizing Y with
  | zero =>
    exact ⟨primitive_continuous hn h.continuous h.value,
      h.value.primitive_order hn h.continuous⟩
  | succ k ih =>
    have hc : ContDiff ℝ 1 F := by simpa using (h.of_le (Nat.succ_le_succ (Nat.zero_le k))).smooth
    have hd := primitive_deriv hn hc h.value h.derivative.value
    refine ⟨fun z => (hd z).differentiableAt,h.value.primitive_order hn h.continuous,?_⟩
    rw [show fderiv ℝ (primitive F) = primitive (fderiv ℝ F) from funext fun z => (hd z).fderiv]
    have : CompleteSpace (Base3 →L[ℝ] Y) := ContinuousLinearMap.instCompleteSpace
    exact ih h.derivative

lemma delta {f : Base3 → ℝ} (h : Order (n+1) k f) :
    Order (n+1) k (Affine.delta f) := by
  induction k with
  | zero =>
    refine ⟨continuous_const.sub (Real.continuous_exp.comp h.continuous.neg),
      h.value.bound_product (q := fun _ => 2) (fun _ => ⟨_,tendsto_const_nhds⟩)
        (fun x => ?_)⟩
    filter_upwards [(h.value.zero x).abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))] with z hz
    rw [Affine.delta, norm_sub_rev, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    simpa only [abs_neg] using abs_exp_sub_one_le (x := -f z) (by rw [abs_neg]; exact hz.le)
  | succ k ih =>
    have hv := ih h.lower
    have hd := fun z => ((h.diff z).hasFDerivAt.neg.exp).const_sub 1
    refine ⟨fun z => (hd z).differentiableAt,hv.value,?_⟩
    have he : fderiv ℝ (Affine.delta f) =
        fun z => fderiv ℝ f z - Affine.delta f z • fderiv ℝ f z := by
      funext z
      have he' := (hd z).fderiv
      rw [smul_neg,neg_neg] at he'
      change fderiv ℝ (Affine.delta f) z = _ at he'
      rw [he',Affine.delta]
      apply ContinuousLinearMap.ext
      intro u
      simp only [Pi.neg_apply, smul_apply, smul_eq_mul, sub_apply]
      ring
    rw [he]
    exact h.derivative.sub ((hv.smul h.derivative).weaken (by omega))

end Order

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
