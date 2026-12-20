module

public import NullPenrose.ShearedComplete.AxisMetric

/-!
# Strict focusing and a nonzero shear on an open angular set

The same data satisfy a strict focusing inequality all the way to
the two polar generators. Away from the poles, every interior level
has unequal meridional and azimuthal logarithmic rates.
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


namespace AxisSheet

lemma diag_mul (x y u w : ℝ) : diag x y * diag u w = diag (x*u) (y*w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,Matrix.mul_apply,Fin.sum_univ_two]

lemma diag_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    inverse (diag x y) = diag x⁻¹ y⁻¹ := by
  rw [inverse,det_diag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,adj] <;> field_simp

lemma diag_shape {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (u w : ℝ) :
    metricShape (diag x y) (diag u w) = diag (u/(2*x)) (w/(2*y)) := by
  rw [metricShape,diag_inv hx hy,diag_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag] <;> ring

def rate (k s : ℝ) : ℝ := v k s / (2*g k s)

lemma rate_pos {k s : ℝ} (hk : k ∈ Icc 0 1) (hs : s ∈ Icc 0 1) : 0 < rate k s :=
  div_pos (v_pos hk hs) (mul_pos (by norm_num) (g_pos hk hs))

lemma rate_lt {k s : ℝ} (hk : k ∈ Ico 0 1) (hs : s ∈ Ico 0 1) :
    rate k s < rate 1 s := by
  have hm := Ico_subset_Icc_self hs
  rw [rate,rate,div_lt_div_iff₀ (mul_pos (by norm_num)
    (g_pos (Ico_subset_Icc_self hk) hm)) (mul_pos (by norm_num) (g_pos azimuth hm))]
  rw [← sub_pos,show v 1 s * (2 * g k s) - v k s * (2 * g 1 s) =
      16 * (1-k) * (1-s) * (s+3) by unfold v g; ring]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hk.2)) (sub_pos.mpr hs.2))
    (add_pos_of_nonneg_of_pos hs.1 (by norm_num))

lemma shape (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    metric.B ω s = diag (rate (cos ω.1 ^ 2) s) (rate 1 s) := by
  change metricShape (skyBlock q ω s) (skyBlock (radial q) ω s) = _
  rw [block_q,block_velocity,diag_shape (g_pos (meridian ω) hs) (g_pos azimuth hs)]
  rfl

theorem nonzero_shear (ω : ℝ × ℝ) (hω : sin ω.1 ≠ 0) {s : ℝ} (hs : s ∈ Ico 0 1) :
    metric.B ω s 0 0 < metric.B ω s 1 1 := by
  have hk : cos ω.1 ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq ω.1,sq_pos_of_ne_zero hω]
  rw [shape ω (Ico_subset_Icc_self hs)]
  exact rate_lt ⟨sq_nonneg _,hk⟩ hs


lemma acc_nonpos {k s : ℝ} (hk : k ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    a k / (2*g k s) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hk.1)
    (mul_pos (by norm_num) (g_pos hk hs)).le

theorem focusing : metric.StrictFocusing := by
  intro ω s hs
  change s ∈ Icc (0:ℝ) 1 at hs
  change 0 < metricFocus (skyBlock q ω s) (skyBlock (radial q) ω s)
    (skyBlock (radial (radial q)) ω s)
  rw [metricFocus,block_q,block_velocity,block_acceleration,
    diag_shape (g_pos (meridian ω) hs) (g_pos azimuth hs),
    diag_shape (g_pos (meridian ω) hs) (g_pos azimuth hs),diag_mul,trace_diag,trace_diag]
  have h1 := add_nonpos (acc_nonpos (meridian ω) hs) (acc_nonpos azimuth hs)
  have h2 := add_pos (mul_pos (rate_pos (meridian ω) hs) (rate_pos (meridian ω) hs))
    (mul_pos (rate_pos azimuth hs) (rate_pos azimuth hs))
  exact div_pos (neg_pos.mpr (sub_neg.mpr (h1.trans_lt h2))) (by norm_num)

end AxisSheet


end

end NullPenrose.ShearedFit
