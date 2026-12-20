module

public import NullPenrose.ShearedComplete.GraphCoframe

/-!
# Optical rigidity for a sheared ray with a round continuation

When the initial area radius reaches the tail intercept, focusing is saturated. Thus
`μ = β/α` is constant and equals zero. The complex twist equation now makes `α` affine
on the inner branch as well. The argument includes the two traces at the join.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)

namespace Optical

variable {X : ShearRay} (heq : X.r 0 = X.u)

include heq

lemma radius {s : ℝ} (hs : 0 ≤ s) : X.r s = s + X.u := by
  rcases le_or_gt X.T s with ht | ht
  · exact X.r_tail ht
  have hm := monotone_excess X
  have hlo : X.r 0 - 0 ≤ X.r s - s :=
    hm ⟨le_rfl, X.hT.le⟩ ⟨hs, ht.le⟩ hs
  have hhi : X.r s - s ≤ X.r X.T - X.T :=
    hm ⟨hs, ht.le⟩ ⟨X.hT.le, le_rfl⟩ ht.le
  linarith [X.r_tail le_rfl]

lemma expansion {s : ℝ} (hs : 0 < s) : X.r₁ s = 1 := by
  rcases lt_or_ge s X.T with ht | ht
  · refine (X.hasDerivAt_r hs.le ht.ne).unique ?_
    refine ((hasDerivAt_id' s).add_const X.u).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht'
    exact radius heq (le_of_lt ht')
  · exact X.r₁_tail ht

lemma shear_and_density {s : ℝ} (hs : s ∈ Ioo 0 X.T) :
    X.μ₁ s = 0 ∧ X.j s = 0 := by
  have hd : HasDerivAt X.r₁ 0 s := by
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs.1] with t ht
    exact expansion heq ht
  have hz := (X.hasDerivAt_r₁ hs.1 hs.2.ne).unique hd
  rw [X.focus_off hs.1 hs.2.ne] at hz
  have hσ := (mul_eq_zero.mp hz).resolve_right (X.r_pos hs.1.le).ne'
  have hn : 0 ≤ X.σ2 s := div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  have hj := X.hj0 s
  have h0 : X.σ2 s = 0 := by linarith
  exact ⟨Complex.normSq_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right
    (pow_ne_zero 2 (X.ϖ_pos hs.1.le).ne')), by linarith⟩

lemma density {s : ℝ} (hs : 0 ≤ s) : X.j s = 0 := by
  rcases le_or_gt s X.T with ht | ht
  · have h : EqOn X.j (fun _ => 0) (Ioo 0 X.T) :=
      fun _ h => (shear_and_density heq h).2
    exact (h.of_subset_closure X.hjc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo X.hT.ne])) ⟨hs, ht⟩
  · exact X.hjtail _ ht

omit heq in
lemma constant_inner {T : ℝ} {f : ℝ → ℂ} (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t)
    {s : ℝ} (hs : s ∈ Icc 0 T) : f s = f T := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
    (hc.mono (Icc_subset_Icc_left hs.1)) (fun t ht => hd t ⟨hs.1.trans_lt ht.1, ht.2⟩)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

lemma anticonformal {s : ℝ} (hs : 0 ≤ s) : X.β s = 0 := by
  rcases le_or_gt X.T s with ht | ht
  · exact X.hβtail s ht
  have hd : ∀ t ∈ Ioo 0 X.T, HasDerivAt X.μ 0 t := by
    intro t ht
    rw [← (shear_and_density heq ht).1]
    exact X.hasDerivAt_μ ht.1.le ht.2.ne
  have hz := (constant_inner (X.continuousOn_μ.mono Icc_subset_Ici_self) hd ⟨hs, ht.le⟩).trans
    (X.μ_tail le_rfl)
  exact (div_eq_zero_iff.mp hz).resolve_right (X.α_ne hs)

lemma conformal_second {s : ℝ} (hs : s ∈ Ioo 0 X.T) : X.α₂ s = 0 := by
  have h := X.htwist s hs
  rw [anticonformal heq hs.1.le, density heq hs.1.le] at h
  have ha := X.α_ne hs.1.le
  simpa [ha] using h

lemma conformal_first {s : ℝ} (hs : 0 ≤ s) : X.α₁ s = 1 := by
  rcases le_or_gt X.T s with ht | ht
  · exact X.α₁_tail ht
  have hd : ∀ t ∈ Ioo 0 X.T, HasDerivAt X.α₁ 0 t := by
    intro t ht
    rw [← conformal_second heq ht]
    exact X.hα₂ t ht
  exact (constant_inner (X.hα₁c.mono Icc_subset_Ici_self) hd ⟨hs, ht.le⟩).trans
    (X.α₁_tail le_rfl)

lemma conformal {s : ℝ} (hs : 0 ≤ s) : X.α s = ((s + X.u : ℝ) : ℂ) := by
  rcases le_or_gt X.T s with ht | ht
  · exact X.hαtail s ht
  let f (t : ℝ) := X.α t - ((t + X.u : ℝ) : ℂ)
  have hc : ContinuousOn f (Icc 0 X.T) :=
    (X.continuousOn_α.mono Icc_subset_Ici_self).sub
      (Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).continuousOn
  have hd : ∀ t ∈ Ioo 0 X.T, HasDerivAt f 0 t := by
    intro t ht
    refine ((X.hα t ht.1.le).sub ((hasDerivAt_id' t).add_const X.u).ofReal_comp).congr_deriv ?_
    simp [conformal_first heq ht.1.le]
  have hh := constant_inner hc hd ⟨hs, ht.le⟩
  simpa [f, X.α_T, sub_eq_zero] using hh

lemma anticonformal_first {s : ℝ} (hs : 0 ≤ s) : X.β₁ s = 0 := by
  rcases le_or_gt s X.T with ht | ht
  · have h : EqOn X.β₁ (fun _ => 0) (Ioo 0 X.T) := by
      intro t ht
      refine (X.hβ t ⟨ht.1.le, ht.2⟩).unique ?_
      refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht.1] with r hr
      exact anticonformal heq (le_of_lt hr)
    exact (h.of_subset_closure X.hβ₁c continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo X.hT.ne])) ⟨hs, ht⟩
  · exact X.hβ₁tail s ht

end Optical

lemma frame_round (N : NonzeroImpactRay) (heq : N.X.r 0 = N.X.u) {s : ℝ} (hs : 0 ≤ s) :
    frame N s = !![s + N.X.u, 0; 0, s + N.X.u] := by
  rw [frame, Optical.conformal heq hs, Optical.anticonformal heq hs]
  simp [ofPM]

end

end NullPenrose.Characteristic.Momentum
