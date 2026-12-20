module

public import NullPenrose.ShearedComplete.D3SkyUniformity

/-!
# Existence of a finite angular amplitude

A moving break need not be differentiable on a fixed cut. The factor
multiplying each layer vanishes at its break, and the positive-part map
preserves its angular Lipschitz constant. This suffices for uniform
control on all cuts, including the breaks themselves.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set Matrix
open NullPenrose.Potential NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

noncomputable section

set_option maxHeartbeats 500000

namespace SkyInput

open NullPenrose.Characteristic.Momentum D2.Extension Unconditional

def BoundedCuts (D : ℝ → V3 → Endo) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ s, 0 ≤ s → ∀ x ∈ S2,
    ‖D s x‖ ≤ B ∧ ∀ y ∈ S2, ‖D s y - D s x‖ ≤ B * ‖y-x‖

lemma BoundedCuts.add {P Q : ℝ → V3 → Endo} (hp : BoundedCuts P) (hq : BoundedCuts Q) :
    BoundedCuts (fun s x => P s x + Q s x) := by
  obtain ⟨B,hB,h⟩ := hp
  obtain ⟨C,hC,k⟩ := hq
  refine ⟨B+C,add_pos hB hC,fun s hs x hx => ⟨?_,?_⟩⟩
  · exact (norm_add_le _ _).trans (add_le_add (h s hs x hx).1 (k s hs x hx).1)
  intro y hy
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((h s hs x hx).2 y hy) ((k s hs x hx).2 y hy))

lemma BoundedCuts.sum {ι : Type*} {P : ι → ℝ → V3 → Endo} (t : Finset ι)
    (hp : ∀ i, BoundedCuts (P i)) : BoundedCuts (fun s x => ∑ i ∈ t, P i s x) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,one_pos,fun s _ x _ => by simp⟩
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i).add ih

lemma uniform_C1 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}
    (hk : IsCompact K) (hv : Convex ℝ K) {f : E → F} (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖f x‖ ≤ C ∧ ∀ y ∈ K, ‖f y - f x‖ ≤ C * ‖y-x‖ := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max (max C D) 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x hx => ⟨?_,?_⟩⟩
  · exact (hC x hx).trans ((le_max_left C D).trans (le_max_left _ _))
  intro y hy
  exact hv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by norm_num) z)
    (fun z hz => (hD z hz).trans ((le_max_right C D).trans (le_max_left _ _))) hx hy

lemma contains_unit {x : V3} (hx : x ∈ S2) : x ∈ Metric.closedBall (0:V3) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right]
  exact norm_le_one_of_dot hx

lemma BoundedCuts.fixed {f : V3 → Endo} (hf : ContDiff ℝ 2 f) :
    BoundedCuts (fun _ => f) := by
  obtain ⟨B,hB,h⟩ := uniform_C1 (isCompact_closedBall 0 1) (convex_closedBall ..) hf
  exact ⟨B,hB,fun _ _ x hx => ⟨(h x (contains_unit hx)).1,
    fun y hy => (h x (contains_unit hx)).2 y (contains_unit hy)⟩⟩

lemma BoundedCuts.base (R : Residual) : BoundedCuts (fun s x => R.D (s,x)) := by
  obtain ⟨B,h⟩ := R.bound _ (isCompact_closedBall 0 1)
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),fun s hs x hx => ⟨?_,?_⟩⟩
  · exact (h s hs x (contains_unit hx)).1.trans (le_max_left _ _)
  intro y hy
  have hd : ContDiff ℝ 2 (fun x => R.D (s,x)) :=
    R.hD.comp (contDiff_const.prodMk contDiff_id)
  exact (convex_closedBall (0:V3) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable (by norm_num) z)
    (fun z hz => (h s hs z hz).2.1.trans (le_max_left _ _)) (contains_unit hx) (contains_unit hy)

lemma smul_bound {B C d a b : ℝ} {x y : Endo}
    (ha : ‖a‖ ≤ B) (hb : ‖a-b‖ ≤ B*d) (hy : ‖y‖ ≤ C) (hx : ‖x-y‖ ≤ C*d) :
    ‖a • x - b • y‖ ≤ (B*C+B*C) * d := by
  have he : a • x - b • y = a • (x-y) + (a-b) • y :=
    ((congrArg₂ (· + ·) (smul_sub a x y) (sub_smul a b y)).trans (sub_add_sub_cancel ..)).symm
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,add_mul]
  have hB := (norm_nonneg _).trans ha
  have hd := (norm_nonneg _).trans hb
  exact add_le_add ((mul_le_mul ha hx (norm_nonneg _) hB).trans_eq (mul_assoc ..).symm)
    ((mul_le_mul hb hy (norm_nonneg _) hd).trans_eq (mul_right_comm ..))

lemma BoundedCuts.step (P : Shape) : BoundedCuts (Layers.step P) := by
  obtain ⟨B,hB,h⟩ := uniform_C1 (isCompact_closedBall (0:V3) 1)
    (convex_closedBall ..) P.time
  obtain ⟨C,hC,k⟩ := uniform_C1 (isCompact_Icc.prod (isCompact_closedBall (0:V3) 1))
    ((convex_Icc (0:ℝ) B).prod (convex_closedBall ..)) P.smooth
  have hBC := mul_pos hB hC
  refine ⟨B*C+B*C,add_pos hBC hBC,fun s hs => ?_⟩
  have ht (x) (hx : x ∈ S2) : P.T x ≤ B :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (h x (contains_unit hx)).1)
  by_cases hb : s ≤ B
  · have hk (x) (hx : x ∈ S2) :
        ‖P.D s x‖ ≤ C ∧ ∀ y ∈ S2, ‖P.D s y - P.D s x‖ ≤ C * ‖y-x‖ := by
      have h₁ := k (s,x) ⟨⟨hs,hb⟩,contains_unit hx⟩
      refine ⟨h₁.1,fun y hy => ?_⟩
      simpa [Function.uncurry,Prod.norm_def] using
        h₁.2 (s,y) ⟨⟨hs,hb⟩,contains_unit hy⟩
    have hq (x) (hx : x ∈ S2) : ‖max 0 (P.T x - s)‖ ≤ B := by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
      exact max_le hB.le ((sub_le_self _ hs).trans (ht x hx))
    intro x hx
    refine ⟨?_,fun y hy => ?_⟩
    · rw [Layers.step,norm_smul]
      exact (mul_le_mul (hq _ hx) (hk _ hx).1 (norm_nonneg _) hB.le).trans
        (le_add_of_nonneg_right hBC.le)
    apply smul_bound (hq _ hy) _ (hk _ hx).1 ((hk _ hx).2 y hy)
    rw [Real.norm_eq_abs,max_comm,max_comm 0]
    refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [sub_sub_sub_cancel_right,← Real.norm_eq_abs]
    exact (h x (contains_unit hx)).2 y (contains_unit hy)
  have he (x) (hx : x ∈ S2) : Layers.step P s x = 0 := by
    rw [Layers.step,max_eq_left (sub_nonpos.mpr ((ht _ hx).trans (not_le.mp hb).le)),zero_smul]
  intro x hx
  rw [he x hx,norm_zero]
  refine ⟨(add_pos hBC hBC).le,fun y hy => ?_⟩
  rw [he y hy,sub_zero,norm_zero]
  positivity

theorem amplitude_exists (S : SkyInput) : ∃ B, S.Amplitude B := by
  have h : ContDiff ℝ 2 (fun x => (S.u x - mean S.u) • ContinuousLinearMap.id ℝ V3) :=
    (S.delay.sub contDiff_const).smul contDiff_const
  have hk : BoundedCuts S.deviation :=
    ((BoundedCuts.base S.atlas.B).add
      (BoundedCuts.sum Finset.univ (fun i => BoundedCuts.step (S.atlas.P i)))).add
      (BoundedCuts.fixed h)
  obtain ⟨B,hB,hk⟩ := hk
  exact ⟨B,hB,fun s hs x hx => (hk s hs x hx).1,fun s hs x hx => (hk s hs x hx).2⟩

end SkyInput

end

end NullPenrose.ShearedFit.RN.BanachFit
