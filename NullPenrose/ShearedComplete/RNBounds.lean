module

public import NullPenrose.ShearedComplete.RNKernel

/-!
# Bounds on the normalized charged angular weights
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

variable {θ : Voltage} {a y r s l : ℝ}

lemma charge_bounds (θ : Voltage) (ha : 0 < a) :
    0 ≤ charge θ a ∧ charge θ a ≤ a :=
  ⟨mul_nonneg θ.property.1 ha.le,mul_le_of_le_one_left ha.le θ.property.2⟩

lemma mass_bounds (θ : Voltage) (ha : 0 < a) :
    0 ≤ mass2 θ a ∧ mass2 θ a ≤ 2*a :=
  ⟨mul_nonneg (by positivity) ha.le,mul_le_mul_of_nonneg_right (by linarith [voltage_sq θ]) ha.le⟩

lemma k_bound (θ : Voltage) (ha : 0 < a) (hr : a ≤ r) : |k θ a r| ≤ 4 / r^2 := by
  obtain ⟨hm,hb⟩ := mass_bounds θ ha
  obtain ⟨h₀,hq⟩ := charge_bounds θ ha
  have h := ha.trans_le hr
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ mass2 θ a / r^3),
    abs_of_nonneg (by positivity : 0 ≤ 2 * charge θ a ^ 2 / r^4)]
  calc
    _ ≤ 2*r / r^3 + 2*r^2 / r^4 :=
      add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (div_le_div_of_nonneg_right (by gcongr; exact hq.trans hr) (by positivity))
    _ = _ := by field_simp; ring

lemma tidal_bound (θ : Voltage) (ha : 0 < a) (hr : a ≤ r) : |tidal θ a r| ≤ 7 / r^4 := by
  obtain ⟨hm,hb⟩ := mass_bounds θ ha
  obtain ⟨h₀,hq⟩ := charge_bounds θ ha
  have h := ha.trans_le hr
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 3*mass2 θ a / (2*r^5)),
    abs_of_nonneg (by positivity : 0 ≤ 4 * charge θ a ^ 2 / r^6)]
  calc
    _ ≤ 3*(2*r) / (2*r^5) + 4*r^2 / r^6 :=
      add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (div_le_div_of_nonneg_right (by gcongr; exact hq.trans hr) (by positivity))
    _ = _ := by field_simp; ring

namespace Sub

variable (h : Sub θ a y)
include h

lemma g_le (hs : 0 ≤ s) : gY θ a y s ≤ R θ a y s :=
  mul_le_of_le_one_right (h.pos hs).le (h.D_le (h.ge hs))

lemma sqrt_le : Real.sqrt y ≤ 4*a :=
  (Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) h.ha.le,by nlinarith [h.coarse]⟩)

lemma normalized_k (hl : 0 < l) (ha : l ≤ a) (hs : 0 ≤ s) :
    |kY θ a y s / (2*Lker θ a y)| ≤ 2 / (l * length θ 0) := by
  have hr := h.pos hs
  have hh := h.ha
  have hh' := length_pos (θ := θ) (one_div_pos.mpr (peak_pos θ))
  have hb := length_mono h.ratio_nonneg h.ratio_lt
  rw [abs_div,abs_of_pos (mul_pos two_pos h.L_pos)]
  calc
    _ ≤ (4 / a^2) / (2*(length θ 0 / a)) := by
      refine div_le_div₀ (by positivity) ((k_bound θ hh (h.ge hs)).trans ?_) (by positivity) ?_
      · gcongr
        exact h.ge hs
      unfold Lker
      gcongr
    _ = 2 / (a * length θ 0) := by field_simp; norm_num
    _ ≤ _ := by gcongr

lemma normalized_h (hl : 0 < l) (ha : l ≤ a) (hs : 0 ≤ s) :
    |hY θ a y s / (2*Lker θ a y)| * Real.sqrt y ^ 2 ≤ 112 / l := by
  have hr := h.pos hs
  have ht := h.ge hs
  have hL := h.L_pos
  obtain ⟨h₀,h₁⟩ := h.l_bounds_s hs
  have hh : y ≤ 16 * R θ a y s^2 :=
    h.coarse.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.ha.le ht 2) (by norm_num))
  rw [Real.sq_sqrt h.hy,abs_div,abs_of_pos (mul_pos two_pos hL),hY,
    abs_mul,abs_of_nonneg h₀,abs_mul,abs_of_pos (h.g_pos hs),abs_mul,abs_of_pos two_pos]
  have hg := h.g_pos hs
  have hy := h.hy
  calc
    _ ≤ 2 * (7 / R θ a y s ^ 4) * R θ a y s * Lker θ a y /
        (2 * Lker θ a y) * (16 * R θ a y s ^ 2) := by
      gcongr
      · exact tidal_bound θ h.ha ht
      · exact h.g_le hs
    _ = 112 / R θ a y s := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hl (ha.trans ht)

lemma normalized_w (hs : 0 ≤ s) :
    |wY θ a y s / (2*Lker θ a y)| * Real.sqrt y ≤ 4 := by
  have hr := h.pos hs
  have ht := h.ge hs
  have hL := h.L_pos
  have hg := h.g_pos hs
  obtain ⟨h₀,h₁⟩ := h.l_bounds_s hs
  obtain ⟨hq,hq'⟩ := charge_bounds θ h.ha
  rw [wY,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * R θ a y s * R θ a y s * Lker θ a y / R θ a y s ^ 3 /
      (2 * Lker θ a y)) * (4*R θ a y s) := by
      gcongr
      · exact hq'.trans ht
      · exact h.g_le hs
      · exact h.sqrt_le.trans (by gcongr)
    _ = _ := by field_simp

end Sub

end RN


end

end NullPenrose.ShearedFit
