module

public import NullPenrose.Uniformization.BondiScaledOrder

/-!
# Products and contractions with differentiated power bounds

Ordinary derivatives and the Euler derivative are controlled
simultaneously. A bounded bilinear contraction adds the two decay
exponents, and multiplication by the radius lowers the exponent by
one.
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

lemma Uniform.radius (h : Uniform (n+1) F) : Uniform n (fun z => z.1 • F z) := by
  rw [uniform_iff] at h ⊢
  intro x
  refine (h x).congr' ?_ EventuallyEq.rfl
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  rw [norm_smul,Real.norm_of_nonneg hz,pow_succ,mul_assoc]

namespace ScaledOrder

lemma continuous (h : ScaledOrder n k F) : Continuous F := by
  cases k with
  | zero => exact h.1
  | succ k => exact h.diff.continuous

lemma weaken (h : ScaledOrder n k F) (hm : m ≤ n) : ScaledOrder m k F := by
  induction k generalizing Y with
  | zero => exact ⟨h.continuous, h.value.lower hm⟩
  | succ k ih => exact ⟨h.diff,h.value.lower hm,ih h.ambient,ih h.dilation⟩

lemma lower (h : ScaledOrder n (k+1) F) : ScaledOrder n k F := by
  induction k generalizing Y with
  | zero => exact ⟨h.continuous, h.value⟩
  | succ k ih => exact ⟨h.diff,h.value,ih h.ambient,ih h.dilation⟩

lemma add {H : Base3 → Y} (h : ScaledOrder n k F) (g : ScaledOrder n k H) :
    ScaledOrder n k (fun z => F z + H z) := by
  induction k generalizing Y with
  | zero => exact ⟨h.continuous.add g.continuous,h.value.add g.value⟩
  | succ k ih =>
    have he : fderiv ℝ (fun z => F z + H z) =
        fun z => fderiv ℝ F z + fderiv ℝ H z := funext fun z =>
      ((h.diff z).hasFDerivAt.add (g.diff z).hasFDerivAt).fderiv
    refine ⟨h.diff.add g.diff,h.value.add g.value,he.symm ▸ ih h.ambient g.ambient,?_⟩
    have hr : radial (fun z => F z + H z) = fun z => radial F z + radial H z := by
      funext z
      rw [radial,he,add_apply,smul_add,radial,radial]
    rw [hr]
    exact ih h.dilation g.dilation

lemma linear (h : ScaledOrder n k F) (A : Y →L[ℝ] Z) :
    ScaledOrder n k (fun z => A (F z)) := by
  induction k generalizing Y Z with
  | zero => exact ⟨A.continuous.comp h.continuous,h.value.linear A⟩
  | succ k ih =>
    have he : fderiv ℝ (fun z => A (F z)) =
        fun z => A.postcomp Base3 (fderiv ℝ F z) := funext fun z =>
      (A.hasFDerivAt.comp z (h.diff z).hasFDerivAt).fderiv
    refine ⟨A.differentiable.comp h.diff,h.value.linear A,he.symm ▸ ih h.ambient _,?_⟩
    rw [show radial (fun z => A (F z)) = fun z => A (radial F z) from ?_]
    · exact ih h.dilation A
    funext z
    rw [radial,he,radial,map_smul]
    rfl

lemma bilinear (h : ScaledOrder n k F) (g : ScaledOrder m k G)
    (A : Y →L[ℝ] Z →L[ℝ] W) : ScaledOrder (n+m) k (fun z => A (F z) (G z)) := by
  induction k generalizing Y Z W with
  | zero =>
    exact ⟨(A.continuous.comp h.continuous).clm_apply g.continuous,
      h.value.bilinear g.value A⟩
  | succ k ih =>
    have hd := fun z => (A.hasFDerivAt.comp z (h.diff z).hasFDerivAt).clm_apply
      (g.diff z).hasFDerivAt
    let B := (ContinuousLinearMap.compL ℝ Base3 Z W).comp A
    let C := ((ContinuousLinearMap.compL ℝ Base3 Y W).comp A.flip).flip
    have he : fderiv ℝ (fun z => A (F z) (G z)) =
        fun z => B (F z) (fderiv ℝ G z) + C (fderiv ℝ F z) (G z) :=
      funext fun z => (hd z).fderiv
    refine ⟨fun z => (hd z).differentiableAt,h.value.bilinear g.value A,?_,?_⟩
    · rw [he]
      exact (ih h.lower g.ambient B).add (ih h.ambient g.lower C)
    have hr : radial (fun z => A (F z) (G z)) =
        fun z => A (F z) (radial G z) + A (radial F z) (G z) := by
      funext z
      rw [radial,he,add_apply,smul_add,radial,radial,map_smul,map_smul,smul_apply]
      rfl
    rw [hr]
    exact (ih h.lower g.dilation A).add (ih h.dilation g.lower A)

lemma zero : ScaledOrder n k (fun _ => (0:Y)) := by
  have hv : Uniform n (fun _ => (0:Y)) :=
    uniform_iff.mpr fun _ => IsBigO.of_bound 0 (Eventually.of_forall fun _ => by simp)
  induction k generalizing Y with
  | zero => exact ⟨continuous_const,hv⟩
  | succ k ih =>
    refine ⟨differentiable_const _,hv,?_,?_⟩
    · rw [show fderiv ℝ (fun _ : Base3 => (0:Y)) = fun _ => 0 from
        funext fun z => (hasFDerivAt_const _ z).fderiv]
      exact ih (uniform_iff.mpr fun _ => IsBigO.of_bound 0 (Eventually.of_forall fun _ => by simp))
    have hr : radial (fun _ => (0:Y)) = fun _ => 0 := by
      funext z
      simp [radial]
    rw [hr]
    exact ih hv

lemma fixed {f : V3 → Y} (h : ContDiff ℝ k f) :
    ScaledOrder 0 k (fun z => f z.2) := by
  induction k generalizing Y with
  | zero => exact ⟨h.continuous.comp continuous_snd,(Order.fixed h).value⟩
  | succ k ih =>
    have hv := (Order.fixed h).value
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at h
    have hd := fun z : Base3 => (h.1 z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ))
    let B := (ContinuousLinearMap.compL ℝ Base3 V3 Y).flip (ContinuousLinearMap.snd ℝ ℝ V3)
    have he : fderiv ℝ (fun z : Base3 => f z.2) = fun z => B (fderiv ℝ f z.2) :=
      funext fun z => (hd z).fderiv
    refine ⟨fun z => (hd z).differentiableAt,hv,?_,?_⟩
    · rw [he]
      exact (ih h.2.2).linear B
    have hr : radial (fun z : Base3 => f z.2) = fun _ => (0:Y) := by
      funext z
      rw [radial,he]
      change z.1 • fderiv ℝ f z.2 0 = 0
      rw [map_zero,smul_zero]
    rw [hr]
    exact zero

lemma radius (h : ScaledOrder (n+1) k F) : ScaledOrder n k (fun z => z.1 • F z) := by
  induction k generalizing Y with
  | zero => exact ⟨continuous_fst.smul h.continuous,h.value.radius⟩
  | succ k ih =>
    have hd := fun z => (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).smul (h.diff z).hasFDerivAt
    let A := ContinuousLinearMap.smulRightL ℝ Base3 Y (ContinuousLinearMap.fst ℝ ℝ V3)
    have he : fderiv ℝ (fun z => z.1 • F z) =
        fun z => z.1 • fderiv ℝ F z + A (F z) := funext fun z => (hd z).fderiv
    refine ⟨fun z => (hd z).differentiableAt,h.value.radius,?_,?_⟩
    · rw [he]
      exact (ih h.ambient).add ((h.lower.weaken (Nat.le_succ n)).linear A)
    have hr : radial (fun z => z.1 • F z) =
        fun z => z.1 • radial F z + z.1 • F z := by
      funext z
      rw [radial,he,add_apply,smul_apply,smul_add,radial]
      change _ + z.1 • ((1:ℝ) • F z) = _
      rw [one_smul]
    rw [hr]
    exact (ih h.dilation).add (ih h.lower)

lemma smul {a : Base3 → ℝ} (h : ScaledOrder m k a) (g : ScaledOrder n k F) :
    ScaledOrder (m+n) k (fun z => a z • F z) :=
  h.bilinear g (ContinuousLinearMap.lsmul ℝ ℝ)

lemma neg (h : ScaledOrder n k F) : ScaledOrder n k (fun z => -F z) :=
  h.linear (-(ContinuousLinearMap.id ℝ Y))

lemma sub {H : Base3 → Y} (h : ScaledOrder n k F) (g : ScaledOrder n k H) :
    ScaledOrder n k (fun z => F z - H z) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma mul {a b : Base3 → ℝ} (h : ScaledOrder n k a) (g : ScaledOrder m k b) :
    ScaledOrder (n+m) k (fun z => a z * b z) := h.smul g

lemma const (a : Y) : ScaledOrder 0 k (fun _ => a) :=
  fixed (f := fun _ => a) contDiff_const

lemma sum {ι : Type*} (s : Finset ι) {f : ι → Base3 → Y}
    (h : ∀ i, ScaledOrder n k (f i)) : ScaledOrder n k (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (n := n) (k := k) (Y := Y))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma uniform_unscale (h : Uniform n (fun z => z.1 • F z)) : Uniform (n+1) F := by
  refine uniform_iff.mpr fun x => (uniform_iff.mp h x).congr' ?_ EventuallyEq.rfl
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  rw [norm_smul,Real.norm_of_nonneg hz,pow_succ,mul_assoc]

lemma divide_radius (h : ScaledOrder n k (fun z => z.1 • F z))
    (hf : ContDiff ℝ k F) : ScaledOrder (n+1) k F := by
  induction k generalizing Y with
  | zero => exact ⟨hf.continuous,uniform_unscale h.value⟩
  | succ k ih =>
    have hf' : ContDiff ℝ k F := hf.of_le (by exact_mod_cast Nat.le_succ k)
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at hf
    have hd := fun z => (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).smul (hf.1 z).hasFDerivAt
    let A := ContinuousLinearMap.smulRightL ℝ Base3 Y (ContinuousLinearMap.fst ℝ ℝ V3)
    have he : fderiv ℝ (fun z => z.1 • F z) =
        fun z => z.1 • fderiv ℝ F z + A (F z) := funext fun z => (hd z).fderiv
    have hl := ih h.lower hf'
    have hr : radial (fun z => z.1 • F z) =
        fun z => z.1 • radial F z + z.1 • F z := by
      funext z
      rw [radial,he,add_apply,smul_apply,smul_add,radial]
      change _ + z.1 • ((1:ℝ) • F z) = _
      rw [one_smul]
    refine ⟨hf.1,uniform_unscale h.value,?_,?_⟩
    · have hg := h.ambient.sub ((hl.weaken (Nat.le_succ n)).linear A)
      simp only [he,add_sub_cancel_right] at hg
      exact ih hg hf.2.2
    have hg := h.dilation.sub h.lower
    simp only [hr,add_sub_cancel_right] at hg
    exact ih hg (contDiff_fst.smul (hf.2.2.clm_apply contDiff_const))

lemma radial_derivative (h : ScaledOrder n (k+1) F) :
    ScaledOrder (n+1) k (fun z => fderiv ℝ F z (1,0)) := by
  refine divide_radius h.dilation ?_
  apply ContDiff.clm_apply _ contDiff_const
  induction k generalizing Y with
  | zero => simpa using h.ambient.continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    exact ⟨h.ambient.diff,by simp,ih h.ambient⟩

end ScaledOrder

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
