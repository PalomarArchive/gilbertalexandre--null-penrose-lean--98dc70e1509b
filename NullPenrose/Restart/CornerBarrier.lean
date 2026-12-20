module

public import Mathlib

/-!
# The two null barriers for finite propagation
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff


namespace Barrier

/-- A variation estimate against the product null matrix on a leg
implies the one-sided speed bound for all normalized causal vectors.
No prior bound on angular or longitudinal velocity is needed. -/
theorem speed {a b c m d : ℝ} (ht : a+b = 1) (hc : 0 ≤ c) (h₀ : 0 ≤ d)
    (hm : d ≤ m) (hd : d ≤ 1/2)
    (hg : -2*a*b + m*c ≤ d*(a^2+b^2+c)) :
    -d ≤ a := by
  have ha : b = 1-a := by linarith
  subst b
  by_cases h : a ≤ 0
  · have hp : 0 ≤ 2*a^2 - 2*a := by nlinarith [sq_nonneg a]
    nlinarith [mul_le_mul_of_nonneg_right hd hp,mul_le_mul_of_nonneg_right hm hc,
      sq_nonneg a]
  linarith

theorem outside {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  rcases h with h|h
  · apply IsLocalMin.deriv_eq_zero
    exact Eventually.of_forall fun y => by
      rw [Real.smoothTransition.zero_of_nonpos h]
      exact Real.smoothTransition.nonneg _
  · apply IsLocalMax.deriv_eq_zero
    exact Eventually.of_forall fun y => by
      rw [Real.smoothTransition.one_of_one_le h]
      exact Real.smoothTransition.le_one _

/-- A barrier only requires derivative control in a collar of its level. -/
theorem comparison {f : ℝ → ℝ} {a b L H : ℝ} (hab : a ≤ b) (h : L < H)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hm : ∀ t ∈ Ioo a b, f t ∈ Ioo L H → 0 ≤ deriv f t)
    (hb : f b ≤ L) : f a ≤ L := by
  let g := fun t => Real.smoothTransition ((f t - L)/(H-L))
  have hh : 0 < H-L := sub_pos.mpr h
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hg : ContinuousOn g (Icc a b) := ht.continuous.comp_continuousOn
    ((hc.sub continuousOn_const).div_const _)
  have hdg (t : ℝ) (ht' : t ∈ Ioo a b) :
      HasDerivAt g (deriv Real.smoothTransition ((f t-L)/(H-L)) * (deriv f t/(H-L))) t :=
    (ht.differentiable (by simp) _).hasDerivAt.comp t
      (((hd t ht').hasDerivAt.sub_const _).div_const _)
  have hmon : MonotoneOn g (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg ?_ ?_
    · rw [interior_Icc]
      exact fun t ht' => (hdg t ht').differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht'
    rw [(hdg t ht').deriv]
    by_cases hf : f t ∈ Ioo L H
    · exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
        (div_nonneg (hm t ht' hf) hh.le)
    have ho : (f t-L)/(H-L) ≤ 0 ∨ 1 ≤ (f t-L)/(H-L) := by
      by_cases he : L < f t
      · have h' : H ≤ f t := le_of_not_gt fun hh => hf ⟨he,hh⟩
        exact .inr ((one_le_div hh).mpr (by linarith))
      · exact .inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt he)) hh.le)
    rw [outside ho,zero_mul]
  have hw := hmon (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold g at hw
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hh.le)] at hw
  exact le_of_not_gt fun h' => (not_lt.mpr hw)
    (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr h') hh))


theorem weighted {u : ℝ → ℝ} {t : ℝ} (ht : DifferentiableAt ℝ u t) (k a : ℝ) :
    HasDerivAt (fun x => u x * Real.exp (k*(x-a)))
      ((deriv u t + k*u t) * Real.exp (k*(t-a))) t := by
  have h := ht.hasDerivAt.fun_mul (((hasDerivAt_id' t).sub_const a).const_mul k).exp
  exact h.congr_deriv (by ring)

section

variable {u : ℝ → ℝ} {a b C δ : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hc : ContinuousOn u (Icc a b)) (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ u t)
    (hm : ∀ t ∈ Ioo a b, |u t| < δ → -C * |u t| ≤ deriv u t)
include hab hC hc hd hm

/-- A future causal curve cannot leave the positive side through the null axis. -/
theorem future (hδ : 0 < δ) (ha : 0 ≤ u a) : 0 ≤ u b := by
  by_contra! hn
  let f := fun t => u t * Real.exp (-C*(t-b))
  let L := max (f b) (-δ)
  have hl : L < 0 := max_lt (mul_neg_of_neg_of_pos hn (exp_pos _)) (neg_neg_of_pos hδ)
  have hfa : 0 ≤ f a := mul_nonneg ha (exp_pos _).le
  refine (not_lt.mpr hfa) ((comparison (f := f) hab hl ?_ ?_ ?_
    (le_max_left _ _)).trans_lt hl)
  · exact hc.mul (by fun_prop)
  · exact fun t ht => (weighted (hd t ht) (-C) b).differentiableAt
  intro t ht hf
  have he : 1 ≤ Real.exp (-C*(t-b)) := Real.one_le_exp_iff.mpr
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hC) (sub_nonpos.mpr ht.2.le))
  have hu : u t < 0 := neg_of_mul_neg_left hf.2 (exp_pos _).le
  have hh : -δ < u t := ((le_max_right _ _).trans_lt hf.1).trans_le
    (by change u t * _ ≤ _; nlinarith)
  have hs := hm t ht (by rw [abs_of_neg hu]; linarith)
  rw [abs_of_neg hu] at hs
  rw [(weighted (hd t ht) (-C) b).deriv]
  exact mul_nonneg (by linarith) (exp_pos _).le


/-- On a short past slab the possible past width grows by at most the
ordinary Gronwall factor. -/
theorem past (hb : 0 ≤ u b) (hδ : u b * Real.exp (C*(b-a)) < δ) :
    u a ≤ u b * Real.exp (C*(b-a)) := by
  let f := fun t => u t * Real.exp (C*(t-a))
  have hfa : f a = u a := by simp [f]
  rw [← hfa]
  apply comparison (f := f) hab hδ _ _ _ le_rfl
  · exact hc.mul (by fun_prop)
  · exact fun t ht => (weighted (hd t ht) C a).differentiableAt
  intro t ht hf
  have he : 1 ≤ Real.exp (C*(t-a)) := Real.one_le_exp_iff.mpr
    (mul_nonneg hC (sub_nonneg.mpr ht.1.le))
  have hu : 0 < u t := pos_of_mul_pos_left
    ((mul_nonneg hb (exp_pos _).le).trans_lt hf.1) (exp_pos _).le
  have hh := (le_mul_of_one_le_right hu.le he).trans_lt hf.2
  have hs := hm t ht (by rwa [abs_of_pos hu])
  rw [abs_of_pos hu] at hs
  rw [(weighted (hd t ht) C a).deriv]
  exact mul_nonneg (by linarith) (exp_pos _).le

end


structure Path (C δ a b : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  rate : 0 ≤ C
  collar : 0 < δ
  clock : ∀ t ∈ Icc a b, u t + v t = t
  hu : ContinuousOn u (Icc a b)
  hv : ContinuousOn v (Icc a b)
  du : ∀ t ∈ Ioo a b, DifferentiableAt ℝ u t
  dv : ∀ t ∈ Ioo a b, DifferentiableAt ℝ v t
  bu : ∀ t ∈ Ioo a b, |u t| < δ → -C * |u t| ≤ deriv u t
  bv : ∀ t ∈ Ioo a b, |v t| < δ → -C * |v t| ≤ deriv v t

namespace Path

variable {C δ a b : ℝ} (P : Path C δ a b)

theorem advancing {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (hu : 0 ≤ P.u s) (hv : 0 ≤ P.v s) : 0 ≤ P.u t ∧ 0 ≤ P.v t := by
  have hm := Ioo_subset_Ioo hs ht
  exact ⟨future hst P.rate (P.hu.mono (Icc_subset_Icc hs ht))
      (fun _ h => P.du _ (hm h)) (fun _ h => P.bu _ (hm h)) P.collar hu,
    future hst P.rate (P.hv.mono (Icc_subset_Icc hs ht))
      (fun _ h => P.dv _ (hm h)) (fun _ h => P.bv _ (hm h)) P.collar hv⟩

/-- Every part of the past lying in the quadrant stays inside the
unforced region if the observation is on the narrower slab. -/
theorem narrower {ε V : ℝ} (hV : b ≤ V) (he : ε ≤ δ) (hb : 0 ≤ P.u b)
    (hε : P.u b * Real.exp (C*(b-a)) < ε) {s : ℝ} (hs : s ∈ Icc a b)
    (hu : 0 ≤ P.u s) (hv : 0 ≤ P.v s) :
    P.u s ∈ Ico 0 ε ∧ P.v s ∈ Icc 0 V := by
  have hr : P.u b * Real.exp (C*(b-s)) < ε := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb) hε
    exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) P.rate
  have hm : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo hs.1 le_rfl
  have ht := past hs.2 P.rate (P.hu.mono (Icc_subset_Icc hs.1 le_rfl))
    (fun _ h => P.du _ (hm h)) (fun _ h => P.bu _ (hm h)) hb (hr.trans_le he)
  exact ⟨⟨hu,ht.trans_lt hr⟩,hv,by linarith [P.clock s hs,hs.2]⟩

end Path

end Barrier

end

end NullPenrose.Characteristic.Goursat
