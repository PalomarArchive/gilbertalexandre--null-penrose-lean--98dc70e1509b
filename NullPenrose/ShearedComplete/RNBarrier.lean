module

public import NullPenrose.ShearedComplete.RNModels

/-!
# The charged optical barrier and a uniform collar below the horizon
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

variable {θ : Voltage} {a y r z ρ : ℝ}

lemma voltage_sq (θ : Voltage) : θ.val^2 ≤ 1 := by
  nlinarith [θ.property.1,θ.property.2]

lemma factor_bounds (θ : Voltage) (hz : z ∈ Icc (0:ℝ) 1) :
    (1-z)^2 ≤ factor θ z ∧ factor θ z ≤ 1 := by
  have hu : 0 ≤ 1-z := sub_nonneg.mpr hz.2
  have hb := mul_le_mul_of_nonneg_right (voltage_sq θ) hz.1
  have hn := mul_nonneg (sq_nonneg θ.val) hz.1
  unfold factor
  rw [sq]
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) hu
  · exact (mul_le_of_le_one_right hu (by linarith)).trans (by linarith [hz.1])

lemma factor_nonneg (θ : Voltage) (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ factor θ z :=
  (sq_nonneg _).trans (factor_bounds θ hz).1

lemma barrier_nonneg (θ : Voltage) (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ barrier θ z :=
  mul_nonneg (sq_nonneg _) (factor_nonneg θ hz)

lemma barrier_le_one (θ : Voltage) (hz : z ∈ Icc (0:ℝ) 1) : barrier θ z ≤ 1 :=
  (mul_le_of_le_one_right (sq_nonneg z) (factor_bounds θ hz).2).trans
    (by nlinarith [hz.1,hz.2])

lemma barrier_cont (θ : Voltage) : Continuous (barrier θ) := by
  unfold barrier factor
  fun_prop

lemma barrier_le (θ : Voltage) (hz : z ∈ Icc (0:ℝ) 1) : barrier θ z ≤ peak θ :=
  le_csSup (isCompact_Icc.image (barrier_cont θ)).bddAbove ⟨z,hz,rfl⟩

lemma peak_lower (θ : Voltage) : 1/16 ≤ peak θ := by
  have hh : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  apply le_trans _ (barrier_le θ hh)
  unfold barrier
  linarith [(factor_bounds θ hh).1]

lemma peak_pos (θ : Voltage) : 0 < peak θ := lt_of_lt_of_le (by norm_num) (peak_lower θ)

lemma peak_upper (θ : Voltage) : peak θ ≤ 1 :=
  csSup_le ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨_,hz,h⟩ =>
    h ▸ barrier_le_one θ hz

lemma critical_point (θ : Voltage) :
    ∃ z ∈ Ioo (0:ℝ) 1, barrier θ z = peak θ := by
  have hn := (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)).image (barrier θ)
  obtain ⟨z,hz,he⟩ := (isCompact_Icc.image (barrier_cont θ)).sSup_mem hn
  have hp := peak_pos θ
  change barrier θ z = peak θ at he
  refine ⟨z,⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩,he⟩
  · intro e
    rw [← e] at he
    simp [barrier] at he
    exact hp.ne he
  · intro e
    rw [e] at he
    simp [barrier,factor] at he
    exact hp.ne he

lemma collar (θ : Voltage) (hz : z ∈ Icc (0:ℝ) (21/20)) :
    -(1:ℝ)/2 ≤ barrier θ z ∧ barrier θ z ≤ peak θ := by
  rcases le_or_gt z 1 with h|h
  · exact ⟨le_trans (by norm_num) (barrier_nonneg θ ⟨hz.1,h⟩),barrier_le θ ⟨hz.1,h⟩⟩
  have hz' := hz.2
  have h₂ : z^2 ≤ 2 := by nlinarith
  have hf : 1-z ≤ factor θ z := by
    have := mul_nonneg (sq_nonneg θ.val) hz.1
    unfold factor
    nlinarith
  have hg : factor θ z ≤ (1-z)^2 := by
    have := mul_le_mul_of_nonneg_right (voltage_sq θ) hz.1
    unfold factor
    nlinarith
  unfold barrier
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (sq_nonneg z))
    nlinarith
  · refine le_trans (mul_le_mul_of_nonneg_left hg (sq_nonneg z)) ?_
    exact le_trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg (1-z))) (le_trans
      (by nlinarith : (2:ℝ)*(1-z)^2 ≤ 1/16) (peak_lower θ))

def Range (θ : Voltage) (a y : ℝ) : Prop := 0 < a ∧ -a^2 < y ∧ y < limit2 θ a

namespace Sub

variable (h : Sub θ a y)
include h

lemma range : Range θ a y := ⟨h.ha,(neg_neg_of_pos (pow_pos h.ha 2)).trans_le h.hy,h.lt⟩

lemma ratio_lt : y / a^2 < 1 / peak θ := by
  rw [div_lt_div_iff₀ (pow_pos h.ha 2) (peak_pos θ), one_mul]
  exact (lt_div_iff₀ (peak_pos θ)).mp h.lt

lemma ratio_nonneg : 0 ≤ y / a^2 := div_nonneg h.hy (sq_nonneg _)

lemma coarse : y ≤ 16 * a^2 := by
  have := (lt_div_iff₀ (peak_pos θ)).mp h.lt
  nlinarith [mul_le_mul_of_nonneg_left (peak_lower θ) h.hy]

end Sub

lemma speed_pos (h : ρ < 1 / peak θ) (hz : z ∈ Icc (0:ℝ) 1) :
    0 < speed θ ρ z := by
  apply Real.sqrt_pos.mpr
  rcases le_total ρ 0 with h0|h0
  · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg h0
      (barrier_nonneg θ hz)).trans_lt zero_lt_one)
  · exact sub_pos.mpr ((mul_le_mul_of_nonneg_left (barrier_le θ hz) h0).trans_lt
      ((lt_div_iff₀ (peak_pos θ)).mp h))

lemma Q_eq (θ : Voltage) (ha : 0 < a) (y r : ℝ) :
    Q θ a y r = 1 - y / a^2 * barrier θ (a/r) := by
  unfold Q f barrier
  rw [div_pow]
  field_simp

lemma Q_pos (h : Range θ a y) (hr : 20*a/21 ≤ r) : 0 < Q θ a y r := by
  obtain ⟨ha,hn,hp⟩ := h
  have h0 : 0 < r := by linarith
  have hz : a/r ∈ Icc (0:ℝ) (21/20) :=
    ⟨div_nonneg ha.le h0.le,(div_le_iff₀ h0).mpr (by linarith)⟩
  obtain ⟨hl,hu⟩ := collar θ hz
  rw [Q_eq θ ha, sub_pos]
  by_cases hb : 0 ≤ y
  · exact (mul_le_mul_of_nonneg_left hu (div_nonneg hb (sq_nonneg _))).trans_lt
      ((lt_div_iff₀ (peak_pos θ)).mp (Sub.ratio_lt ⟨ha,hb,hp⟩))
  · have h₂ : -1 < y / a^2 := (lt_div_iff₀ (pow_pos ha 2)).mpr (by linarith)
    exact lt_of_le_of_lt (mul_le_mul_of_nonpos_left hl
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) (sq_nonneg a))) (by linarith)

lemma D_pos (h : Range θ a y) (hr : 20*a/21 ≤ r) : 0 < D θ a y r :=
  Real.sqrt_pos.mpr (Q_pos h hr)

lemma D_sq (h : Range θ a y) (hr : 20*a/21 ≤ r) :
    D θ a y r ^ 2 = Q θ a y r := Real.sq_sqrt (Q_pos h hr).le

lemma D_eq (h : Range θ a y) (r : ℝ) :
    D θ a y r = speed θ (y/a^2) (a/r) := by rw [D,speed,Q_eq θ h.1]

lemma f_nonneg (θ : Voltage) (ha : 0 < a) (hr : a ≤ r) : 0 ≤ f θ a r :=
  factor_nonneg θ ⟨div_nonneg ha.le (ha.trans_le hr).le,div_le_one_of_le₀ hr (ha.trans_le hr).le⟩

lemma f_pos (θ : Voltage) (ha : 0 < a) (hr : a < r) : 0 < f θ a r := by
  have hh : a/r < 1 := (div_lt_one (ha.trans hr)).mpr hr
  exact lt_of_lt_of_le (pow_pos (sub_pos.mpr hh) _) (factor_bounds θ
    ⟨div_nonneg ha.le (ha.trans hr).le,hh.le⟩).1

end RN


end

end NullPenrose.ShearedFit
