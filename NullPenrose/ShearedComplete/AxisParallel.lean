module

public import NullPenrose.ShearedComplete.AxisCurrent

/-!
# Diagonal parallel coframe for the polynomial screen

The metric alone fixes the row lengths and terminal frame. The radial
transport equation fixes each column throughout the segment.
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

lemma root_deriv (k t : ℝ) (hk : k ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun z => Real.sqrt (g k z)) (Real.sqrt (g k t) * rate k t) t := by
  have hi := (hasDerivAt_id' t).sub_const 1
  have hd : HasDerivAt (g k) (v k t) t := by
    refine ((((hi.const_mul 8).const_add 16).sub ((hi.pow 2).const_mul k))).congr_deriv ?_
    unfold v
    ring
  have hp := g_pos hk ht
  have hq := Real.sqrt_pos.mpr hp
  refine (hd.sqrt hp.ne').congr_deriv ?_
  rw [rate]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp.le]

lemma column_solution {k s : ℝ} (hk : k ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ t ∈ Ioo 0 1, HasDerivAt f (f t * rate k t) t) :
    f s / Real.sqrt (g k s) = f 1 / 4 := by
  let z := fun t => f t / Real.sqrt (g k t)
  have hg : Continuous (g k) := by unfold g; fun_prop
  have hz : ContinuousOn z (Icc s 1) := hc.continuousOn.div hg.sqrt.continuousOn
    (fun t ht => (Real.sqrt_pos.mpr (g_pos hk ⟨hs.1.trans ht.1,ht.2⟩)).ne')
  have hv (t : ℝ) (ht : t ∈ Ioo s 1) : HasDerivAt z 0 t := by
    have hm : t ∈ Ioo 0 1 := ⟨hs.1.trans_lt ht.1,ht.2⟩
    have hmc := Ioo_subset_Icc_self hm
    refine ((hd t hm).div (root_deriv k t hk hmc)
      (Real.sqrt_pos.mpr (g_pos hk hmc)).ne').congr_deriv ?_
    ring
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hz hv intervalIntegrable_const
  have hg1 : Real.sqrt (g k 1) = 4 := by norm_num [g]
  simp only [intervalIntegral.integral_zero,z,hg1] at ht
  exact (sub_eq_zero.mp ht.symm).symm

lemma Q_deriv (ω : ℝ × ℝ) (t : ℝ) (ht : t ∈ Icc 0 1) :
    HasMatrixDerivAt (skyBlock metric.Q ω)
      (skyBlock metric.Q ω t * diag (rate (cos ω.1 ^ 2) t) (rate 1 t)) t := by
  rw [← shape ω ht,metric.B_eq ω ht,← Matrix.mul_assoc,
    inverse_right _ (metric.Q_positive ω ht).ne',Matrix.one_mul]
  exact block_radial (metric.Q_C3.of_le (by norm_num)) (axes ω)

lemma Q_final (ω : ℝ × ℝ) : skyBlock metric.Q ω 1 = (4:ℝ) • (1 : M2) :=
  metric.Q_graph ω

lemma Q_entry (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (i j : Fin 2) :
    skyBlock metric.Q ω s i j =
      (1 : M2) i j * Real.sqrt (g (if j = 0 then cos ω.1 ^ 2 else 1) s) := by
  let k := if j = 0 then cos ω.1 ^ 2 else 1
  have hk : k ∈ Icc 0 1 := by
    unfold k
    split
    · exact meridian ω
    · exact azimuth
  have hd (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt (fun z => skyBlock metric.Q ω z i j)
      (skyBlock metric.Q ω t i j * rate k t) t := by
    refine (Q_deriv ω t (Ioo_subset_Icc_self ht) i j).congr_deriv ?_
    fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,diag,k]
  have hh := column_solution hk hs (block_cont metric.Q_C3.continuous ω i j) hd
  rw [Q_final,Matrix.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hh
  exact (div_eq_iff (Real.sqrt_pos.mpr (g_pos hk hs)).ne').mp hh

theorem Q_diagonal (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    skyBlock metric.Q ω s =
      diag (Real.sqrt (g (cos ω.1 ^ 2) s)) (Real.sqrt (g 1 s)) := by
  ext i j
  rw [Q_entry ω hs]
  fin_cases i <;> fin_cases j <;> simp [diag]

end AxisSheet


end

end NullPenrose.ShearedFit
