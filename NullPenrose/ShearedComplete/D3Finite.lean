module

public import NullPenrose.ShearedComplete.RNConvergent

/-!
# A finite set of moving breaks in a one-sided fundamental theorem
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


open scoped NNReal ENNReal

lemma ae_off_finite {D : Set ℝ} (hD : D.Finite) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict (Ioi (0:ℝ)), x ∉ D := by
  rw [ae_iff]
  simpa using hD.measure_zero (MeasureTheory.volume.restrict (Ioi (0:ℝ)))

lemma finite_segment {D : Set ℝ} (hD : D.Finite) {g f u : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn g (Icc a b)) (hi : IntegrableOn u (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ D → HasDerivAt g (f x) x)
    (hu : ∀ x ∈ Ioo a b, x ∉ D → f x ≤ u x) :
    g b - g a ≤ ∫ x in a..b, u x := by
  induction D, hD using Set.Finite.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hc
      (g' := f) (fun x hx => (hd x hx (by simp)).hasDerivWithinAt) hi
      (fun x hx => hu x hx (by simp))
  | @insert p D _ _ ih =>
    by_cases h : p ∈ Ioo a b
    · have h₁ : Icc a p ⊆ Icc a b := Icc_subset_Icc_right h.2.le
      have h₂ : Icc p b ⊆ Icc a b := Icc_subset_Icc_left h.1.le
      have ha := ih h.1.le (hc.mono h₁) (hi.mono_set h₁)
        (fun x hx hn => hd x ⟨hx.1,hx.2.trans h.2⟩ (by simp [hn,hx.2.ne]))
        (fun x hx hn => hu x ⟨hx.1,hx.2.trans h.2⟩ (by simp [hn,hx.2.ne]))
      have hb := ih h.2.le (hc.mono h₂) (hi.mono_set h₂)
        (fun x hx hn => hd x ⟨h.1.trans hx.1,hx.2⟩ (by simp [hn,hx.1.ne']))
        (fun x hx hn => hu x ⟨h.1.trans hx.1,hx.2⟩ (by simp [hn,hx.1.ne']))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h.1.le).mpr (hi.mono_set h₁))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h.2.le).mpr (hi.mono_set h₂))]
      linarith
    · have hne (x : ℝ) (hx : x ∈ Ioo a b) (hn : x ∉ D) : x ∉ insert p D := by
        have hm : x ≠ p := fun he => h (he ▸ hx)
        simp [hm,hn]
      exact ih hab hc hi (fun x hx hn => hd x hx (hne x hx hn))
        (fun x hx hn => hu x hx (hne x hx hn))


lemma finite_jump {D : Set ℝ} {b : ℝ} {g φ r : ℝ → ℝ}
    (hD : D.Finite) (hc : ContinuousOn g (Ici 0)) (ht : Tendsto g atTop (𝓝 b))
    (hd : ∀ s, 0 < s → s ∉ D → HasDerivAt g (r s) s)
    (hi : IntegrableOn φ (Ioi 0)) (hle : ∀ s, 0 < s → s ∉ D → r s ≤ φ s) :
    b - g 0 ≤ ∫ s in Ioi (0:ℝ), φ s := by
  refine le_of_tendsto_of_tendsto (ht.sub_const (g 0))
    (intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  refine finite_segment hD hx (hc.mono Icc_subset_Ici_self) ?_
    (fun _ hs => hd _ hs.1) (fun _ hs => hle _ hs.1)
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  exact hi.mono_set (fun _ hs => hs.1)

/-- Absolute integrability of the nonnegative remainder follows from one-sided
control and convergence of the current at both endpoints. This avoids imposing
regularity at the extremal horizon or across the cut on any of its summands. -/
theorem finite_remainder {D : Set ℝ} {b : ℝ} {g φ R : ℝ → ℝ}
    (hD : D.Finite) (hc : ContinuousOn g (Ici 0)) (ht : Tendsto g atTop (𝓝 b))
    (hd : ∀ s, 0 < s → s ∉ D → HasDerivAt g (φ s - R s) s)
    (hi : IntegrableOn φ (Ioi 0)) (hr : ∀ s, 0 < s → s ∉ D → 0 ≤ R s) :
    IntegrableOn R (Ioi 0) ∧
      (∫ s in Ioi (0:ℝ), φ s) = b - g 0 + ∫ s in Ioi (0:ℝ), R s := by
  have hm : AEMeasurable R (MeasureTheory.volume.restrict (Ioi 0)) := by
    refine (hi.aemeasurable.sub (aemeasurable_deriv g _)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_off_finite hD]
      with s hs hn
    exact (congrArg (φ s - ·) (hd s hs hn).deriv).trans (sub_sub_cancel _ _)
  have hu : (∫⁻ s in Ioi (0:ℝ), (‖R s‖₊:ℝ≥0∞)) ≤
      ENNReal.ofReal ((∫ s in Ioi (0:ℝ), φ s) - (b - g 0)) := by
    by_contra! h
    obtain ⟨f, hle, hf, he⟩ := exists_lt_lintegral_simpleFunc_of_lt_lintegral h
    let F : ℝ → ℝ := (↑) ∘ f
    have hf' : IntegrableOn F (Ioi 0) := by
      refine ⟨f.measurable.coe_nnreal_real.aestronglyMeasurable, ?_⟩
      simpa only [F,hasFiniteIntegral_iff_eNorm,Function.comp_apply,NNReal.eNorm_eq] using hf
    have hl : b - g 0 ≤ ∫ s in Ioi (0:ℝ), φ s - F s := by
      refine finite_jump hD hc ht hd (hi.sub hf') ?_
      intro s hs hn
      refine sub_le_sub_left ?_ _
      have hx := NNReal.coe_le_coe.mpr (hle s)
      rw [coe_nnNorm, Real.norm_of_nonneg (hr s hs hn)] at hx
      exact hx
    rw [integral_sub hi hf'] at hl
    rw [lintegral_coe_eq_integral _ hf'] at he
    exact he.not_ge (ENNReal.ofReal_le_ofReal (le_sub_comm.mpr hl))
  have hr' : IntegrableOn R (Ioi 0) :=
    ⟨hm.aestronglyMeasurable,hu.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hr',?_⟩
  have hl : b - g 0 ≤ ∫ s in Ioi (0:ℝ), φ s - R s :=
    finite_jump hD hc ht hd (hi.sub hr') (fun _ _ _ => le_rfl)
  have hg : -b - -g 0 ≤ ∫ s in Ioi (0:ℝ), -(φ s - R s) :=
    finite_jump hD hc.neg ht.neg (fun s hs hn => (hd s hs hn).neg) (hi.sub hr').neg
      (fun _ _ _ => le_rfl)
  rw [integral_neg,integral_sub hi hr'] at hg
  rw [integral_sub hi hr'] at hl
  linarith



lemma finite_nonincreasing {D : Set ℝ} (hD : D.Finite) {g f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ D → HasDerivAt g (f x) x)
    (hu : ∀ x ∈ Ioo a b, x ∉ D → f x ≤ 0) :
    g b ≤ g a := by
  have he := finite_segment hD hab hc (u := fun _ => 0)
    (by simp) hd hu
  simpa [sub_nonpos] using he

lemma finite_constant {D : Set ℝ} (hD : D.Finite) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ D → HasDerivAt g 0 x) :
    g b = g a := by
  refine le_antisymm (finite_nonincreasing hD hab hc (f := fun _ => 0) hd
    (fun _ _ _ => le_rfl)) ?_
  have he := finite_nonincreasing hD hab hc.neg (f := fun _ => -0)
    (fun _ hx hn => (hd _ hx hn).neg) (by simp)
  simpa using he

end RN


end

end NullPenrose.ShearedFit
