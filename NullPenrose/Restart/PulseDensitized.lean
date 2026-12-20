module

public import NullPenrose.Restart.PulseAlternating

/-!
# First variation of the densitized Maxwell tensor
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Fit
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

open Component Stereo

namespace Electromagnetic

def weighted (g H : Mat) : Mat := Real.sqrt |g.det| • raised g H

theorem hodge_dual (g H : Mat) : hodge g H = dual (weighted g H) := by
  ext i j
  simp only [hodge,dual,Matrix.of_apply,weighted,Matrix.smul_apply,smul_eq_mul]
  rw [div_mul_eq_mul_div]
  simp only [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

open scoped Matrix.Norms.Operator

theorem deriv_dual {M : ℝ → Mat} {D : Mat} {t : ℝ} (h : HasDerivAt M D t)
    (i j : Index) : HasDerivAt (fun x => dual (M x) i j) (dual D i j) t := by
  have hd (k l : Index) := (hasDerivAt_pi.mp (hasDerivAt_pi.mp h k) l).const_mul
    (alternating i j k l)
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun l _ => hd k l).div_const 2

theorem closed {g H : Coord → Mat} {p : Coord} (D : Index → Mat)
    (hd : ∀ i, HasDerivAt
      (fun t => weighted (g (update p i t)) (H (update p i t))) (D i) (p i))
    (ht : ∀ k, trace D k = 0) :
    ClosedAt (fun z => hodge (g z) (H z)) p := by
  intro i j k
  simp only [hodge_dual,pd,(deriv_dual (hd _) _ _).deriv]
  exact cyclic D ht i j k

theorem det_slots (l b c e f h : ℝ) : (slots l b c e f h).det = -(e*h-f*f) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three,slots,Fin.succAbove,Matrix.submatrix_apply]
  ring


def jac (J : Coefficients) (i : Index) := (J.dg i 2 2 + J.dg i 3 3) / 2

def derivative (J : Coefficients) (i : Index) :=
  let U := J.g⁻¹
  let W := J.changeInverse i
  J.a • ((W * J.F + U * J.dF i) * Uᵀ + (U * J.F) * Wᵀ) +
    jac J i • (U * J.F * Uᵀ)

section

variable {g H : Coord → Mat} {p : Coord} {J : Coefficients}
  (hg : matrixSmooth g) (ha : 0 < J.a)
  (hJ : metricJet g p = J.jet)
  (hs : ∀ z, g z = slots (g z 0 0) (g z 0 2) (g z 0 3) (g z 2 2) (g z 2 3) (g z 3 3))
include hg ha hJ hs

theorem density_derivative (i : Index) :
    HasDerivAt (fun t => Real.sqrt |(g (update p i t)).det|) (jac J i) (p i) := by
  let m := fun t => g (update p i t)
  let f := fun t => m t 2 2 * m t 3 3 - m t 2 3 * m t 2 3
  have hv : g p = J.g := congrArg MetricJet.value hJ
  have hd : pdM g p = J.dg := congrArg MetricJet.first hJ
  have hv' : m (p i) = metricTable 0 J.a := by
    rw [show m (p i) = g p by simp [m],hv]
    rfl
  have hf : f (p i) = J.a ^ 2 := by simp [f,hv',metricTable,pow_two]
  have hr (j k : Index) : HasDerivAt (fun t => m t j k) (J.dg i j k) (p i) := by
    rw [← hd]
    exact pd_spec (hg j k) p i
  have ht := ((hr 2 2).fun_mul (hr 3 3)).fun_sub ((hr 2 3).fun_mul (hr 2 3))
  have hp : 0 < f (p i) := hf.symm ▸ sq_pos_of_pos ha
  have hl := HasDerivAt.sqrt (f := f) ht hp.ne'
  have he : ∀ᶠ t in 𝓝 (p i), Real.sqrt |(g (update p i t)).det| = Real.sqrt (f t) := by
    filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hp)] with t ht'
    rw [hs,det_slots,abs_neg,abs_of_pos ht']
  apply (hl.congr_of_eventuallyEq he).congr_deriv
  rw [hf,Real.sqrt_sq ha.le,hv']
  simp [metricTable,jac]
  field_simp


theorem weighted_derivative (hH : matrixSmooth H)
    (hF : H p = J.F) (hD : pdM H p = J.dF) (i : Index) :
    HasDerivAt (fun t => weighted (g (update p i t)) (H (update p i t)))
      (derivative J i) (p i) := by
  have hv : g p = J.g := congrArg MetricJet.value hJ
  have hi : IsUnit (g p) := hv.symm ▸ J.invertible ha.ne'
  have hw : (metricJet g p).variation i = J.changeInverse i := by rw [hJ,J.variation_eq ha.ne']
  have hu := (inv_diff hg hi i).congr_deriv hw
  have ht : HasDerivAt (fun t => ((g (update p i t))⁻¹)ᵀ) (J.changeInverse i)ᵀ (p i) :=
    hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun k =>
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hu k) j
  have hf := pdM_spec hH p i
  rw [hD] at hf
  have he := (density_derivative hg ha hJ hs i).fun_smul ((hu.fun_mul hf).fun_mul ht)
  have hm : Real.sqrt |J.g.det| = J.a := by
    rw [Coefficients.g,metricTable_det,abs_neg,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq ha.le]
  simpa only [update_eq_self,hv,hF,hm] using! he

end

end Electromagnetic

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
