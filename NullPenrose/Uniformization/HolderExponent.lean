module

public import NullPenrose.Potential.SphereSchauderBootstrap

/-!
# Hölder exponents and polar Green-kernel estimates

We use chord distance and a real exponent in the open unit interval. At
exponent `a`, a cut-off derivative at scale `d` costs a near contribution
proportional to `d^a/a`. Moving its center costs a term proportional to
`d^a/(1-a)` from the complementary cap.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereGreenOperator NullPenrose.Potential.Schauder

abbrev Exponent := Ioo (0 : ℝ) 1

def halfExponent : Exponent := ⟨1/2, by norm_num, by norm_num⟩

/-- Hölder inequality in chord distance. -/
def HolderPower (a : Exponent) {E : Type*} [SeminormedAddCommGroup E]
    (f : Sph → E) (H : ℝ) : Prop :=
  ∀ x y, ‖f x - f y‖ ≤ H * ‖(x : Fit.E3) - y‖ ^ a.val

def HasPower (a : Exponent) {E : Type*} [SeminormedAddCommGroup E]
    (f : Sph → E) : Prop :=
  ∃ H, 0 ≤ H ∧ HolderPower a f H

variable {a : Exponent}

lemma exponent_pos (a : Exponent) : 0 < a.val := a.property.1
lemma exponent_lt (a : Exponent) : a.val < 1 := a.property.2

lemma pow_ge_self (a : Exponent) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) : d ≤ d ^ a.val := by
  simpa using Real.rpow_le_rpow_of_exponent_ge' hd hd1 (exponent_pos a).le (exponent_lt a).le

lemma chord_le_power (a : Exponent) (x y : Sph) :
    ‖(x : Fit.E3) - y‖ ≤ 2 * ‖(x : Fit.E3) - y‖ ^ a.val := by
  rcases le_or_gt ‖(x : Fit.E3) - y‖ 1 with hd | hd
  · exact (pow_ge_self a (norm_nonneg _) hd).trans (by linarith [Real.rpow_nonneg (norm_nonneg ((x : Fit.E3) - y)) a.val])
  · exact (norm_sub_le_two x y).trans (le_mul_of_one_le_right (by norm_num)
      (Real.one_le_rpow hd.le (exponent_pos a).le))

section Basic

variable {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
  {f g : Sph → E} {H K : ℝ}

lemma HolderPower.half_iff : HolderPower halfExponent f H ↔ HolderHalf f H := by
  simp only [HolderPower, HolderHalf, halfExponent, Real.sqrt_eq_rpow]

lemma HolderPower.continuous (h : HolderPower a f H) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp (continuous_subtype_val.tendsto x)
  have hpow := (Real.continuous_rpow_const (exponent_pos a).le).tendsto 0
  rw [Real.zero_rpow (exponent_pos a).ne'] at hpow
  have hb := (hpow.comp ht).const_mul H
  rw [mul_zero] at hb
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => h y x) hb

lemma HolderPower.add (hf : HolderPower a f H) (hg : HolderPower a g K) :
    HolderPower a (fun x => f x + g x) (H + K) := by
  intro x y
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf x y) (hg x y))

lemma HasPower.continuous (h : HasPower a f) : Continuous f := h.choose_spec.2.continuous

lemma HasPower.add (hf : HasPower a f) (hg : HasPower a g) :
    HasPower a (fun x => f x + g x) := by
  obtain ⟨H, hH, hf⟩ := hf
  obtain ⟨K, hK, hg⟩ := hg
  exact ⟨_, add_nonneg hH hK, hf.add hg⟩

lemma HasPower.const (a : Exponent) (c : E) : HasPower a (fun _ : Sph => c) :=
  ⟨0, le_rfl, by intro x y; simp⟩

lemma HasPower.coe (a : Exponent) : HasPower a (fun x : Sph => (x : Fit.E3)) :=
  ⟨2, by norm_num, chord_le_power a⟩

lemma HasPower.bounded (hf : HasPower a f) : ∃ M, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := Sph)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x => (hM x (mem_univ x)).trans (le_max_left _ _)⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ G]

lemma HasPower.clm (hf : HasPower a f) (L : E →L[ℝ] G) :
    HasPower a (fun x => L (f x)) := by
  obtain ⟨H, hH, hf⟩ := hf
  refine ⟨_, mul_nonneg (norm_nonneg L) hH, fun x y => ?_⟩
  rw [← map_sub, mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf x y) (norm_nonneg _))

lemma HasPower.apply {A : Sph → E →L[ℝ] G} (hA : HasPower a A) (hf : HasPower a f) :
    HasPower a (fun x => A x (f x)) := by
  obtain ⟨M, hM, hMf⟩ := hf.bounded
  obtain ⟨N, hN, hNA⟩ := hA.bounded
  obtain ⟨H, hH, hf⟩ := hf
  obtain ⟨K, hK, hA⟩ := hA
  refine ⟨K * M + N * H, by positivity, fun x y => ?_⟩
  rw [show A x (f x) - A y (f y) = (A x - A y) (f x) + A y (f x - f y) by
    rw [map_sub, sub_apply]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, mul_assoc, mul_assoc, mul_comm M, ← mul_assoc]
  exact add_le_add (((A x - A y).le_opNorm _).trans
    (mul_le_mul (hA x y) (hMf x) (norm_nonneg _) (by positivity)))
    (((A y).le_opNorm _).trans (mul_le_mul (hNA y) (hf x y) (norm_nonneg _) hN))

lemma HasPower.mul {f g : Sph → ℝ} (hf : HasPower a f) (hg : HasPower a g) :
    HasPower a (fun x => f x * g x) :=
  (hf.clm (ContinuousLinearMap.mul ℝ ℝ)).apply hg

end Basic

namespace Power

/-- Cap estimate for the subtracted singular kernel. -/
theorem cap (a : Exponent) (x : Sph) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun y : Sph => indicator (Iic R) (fun ρ => ρ ^ a.val / ρ ^ 2)
      ‖(y : Fit.E3) - x‖) skyMeasure ∧
      ∫ y, indicator (Iic R) (fun ρ => ρ ^ a.val / ρ ^ 2) ‖(y : Fit.E3) - x‖
        ∂skyMeasure ≤ R ^ a.val / (2 * a.val) := by
  have hp := exponent_pos a
  have he : -1 < a.val - 1 := by linarith
  have hm : IntegrableOn (fun ρ : ℝ => ρ ^ (a.val - 1)) (Icc 0 R) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
      (intervalIntegral.intervalIntegrable_rpow' he)
  obtain ⟨hi, hb⟩ := integral_cap_le x hR (k := fun ρ => ρ ^ a.val / ρ ^ 2)
    (m := fun ρ => ρ ^ (a.val - 1)) (by fun_prop) (fun ρ hρ => by positivity)
    (fun ρ hρ => by
      rcases hρ.1.eq_or_lt with h | h
      · rw [← h, zero_mul]
        positivity
      · rw [Real.rpow_sub h, Real.rpow_one]
        exact le_of_eq (by field_simp)) hm
  refine ⟨hi, hb.trans_eq ?_⟩
  rw [integral_rpow (Or.inl he), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  ring

/-- Off-cap estimate for the change of center. -/
theorem far (a : Exponent) (x : Sph) {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    Integrable (fun y : Sph => indicator (Ioi R) (fun ρ => ρ ^ a.val / ρ ^ 3)
      ‖(y : Fit.E3) - x‖) skyMeasure ∧
      ∫ y, indicator (Ioi R) (fun ρ => ρ ^ a.val / ρ ^ 3) ‖(y : Fit.E3) - x‖
        ∂skyMeasure ≤ R ^ (a.val - 1) / (2 * (1 - a.val)) := by
  have ht := exponent_lt a
  have hc : ContinuousOn (fun ρ : ℝ => ρ ^ (a.val - 2)) (Icc R 2) := by
    intro ρ hρ
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (hR.trans_le hρ.1).ne')).continuousWithinAt
  obtain ⟨hi, hb⟩ := integral_far_le x hR.le hR2
    (k := fun ρ => ρ ^ a.val / ρ ^ 3) (m := fun ρ => ρ ^ (a.val - 2))
    (by fun_prop) (fun ρ hρ => by positivity) (fun ρ hρ => by
      have h := hR.trans hρ.1
      rw [Real.rpow_sub h, Real.rpow_two]
      exact le_of_eq (by field_simp))
    ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  refine ⟨hi, hb.trans ?_⟩
  rw [integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le hR2]; exact fun h => hR.not_ge h.1⟩),
    show a.val - 2 + 1 = a.val - 1 by ring]
  have hd : 0 < 1 - a.val := by linarith
  rw [show a.val - 1 = -(1 - a.val) by ring, div_neg]
  field_simp
  linarith [show (0 : ℝ) ≤ 2 ^ (-(1 - a.val)) by positivity]

end Power

end

end NullPenrose.Uniformization
