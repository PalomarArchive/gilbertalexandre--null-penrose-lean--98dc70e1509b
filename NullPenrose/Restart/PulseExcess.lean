module

public import NullPenrose.Restart.PulseObservation

/-!
# Strict mean excess for charged electrovacuum pulses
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

theorem divergence_integral {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry) (δ y : ℝ) :
    (∫ x in (-1:ℝ)..1, divergence f (δ,x) y) = 0 := by
  have hd (x : ℝ) :
      HasDerivAt (fun u => (1-u^2) * f (δ,u) y) (divergence f (δ,x) y) x := by
    have h := ((hasDerivAt_const x 1).sub ((hasDerivAt_id' x).fun_pow 2)).fun_mul
      (dx_spec hf (δ,x) y)
    convert h using 1
    simp only [divergence,Pi.sub_apply]
    ring
  have hc : Continuous (fun x => divergence f (δ,x) y) := by
    have h := (divergence_smooth hf).continuous.comp (show Continuous
      (fun x : ℝ => ((δ,x),y)) by fun_prop)
    simpa only [comp_def,uncurry] using! h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  norm_num

namespace Amplitude

variable (C : Amplitude) (Q ν : ℝ)

/-- The three exact angular divergences in the charged density. -/
def boundary (p : Params) (y : ℝ) :=
  divergence C.conformal p y + divergence (C.connection Q) p y +
    2*Q/(C.free p y)^2 * divergence C.vectorPotential p y

def remainder (p : Params) (y : ℝ) := C.deviation Q ν p y - C.boundary Q p y

theorem boundary_smooth : ContDiff ℝ ∞ (C.boundary Q).uncurry :=
  ((divergence_smooth C.conformal_smooth).add
    (divergence_smooth (C.connection_smooth Q))).add
    ((contDiff_const.div (C.free_smooth.pow 2)
      (fun z => pow_ne_zero _ (C.free_pos z.1 z.2).ne')).mul
        (divergence_smooth C.vectorPotential_smooth))

theorem remainder_smooth : ContDiff ℝ ∞ (C.remainder Q ν).uncurry :=
  (C.deviation_smooth Q ν).sub (C.boundary_smooth Q)

theorem remainder_eq (p : Params) (y : ℝ) :
    let r := C.r p y
    let R := C.free p y
    C.remainder Q ν p y =
      (1-p.2^2) * (C.connection Q p y)^2 +
      (C.flux Q p y / r - Q*r/R^2)^2 +
      (Q^2/R^4 + 3*ν)*(R^2-r^2) := by
  have hr := C.r_pos p y
  have hR := C.free_pos p y
  dsimp only
  rw [remainder,boundary,deviation,transverse,reference,flux]
  field_simp
  ring


variable {δ x y : ℝ}

theorem coordinate_weight (hx : x ∈ Icc (-1:ℝ) 1) : 0 ≤ C.weight x := by
  have h := C.weight_nonneg (show nVec (Real.arccos x) 0 ∈ S2 from nVec_dot_self _ _)
  change 0 ≤ C.weight (Real.cos (Real.arccos x)) at h
  rwa [Real.cos_arccos hx.1 hx.2] at h

theorem below_free (hδ : 0 ≤ δ) (hx : x ∈ Icc (-1:ℝ) 1) (hy : 0 ≤ y) :
    C.r (δ,x) y ≤ C.free (δ,x) y := by
  rw [C.r_eq hδ hy,C.free_eq hδ hy]
  exact sub_le_self _ (mul_nonneg (C.coordinate_weight hx)
    (mixture_nonneg (Ioo_subset_Icc_self (C.choice_mem _)) y))

theorem remainder_nonneg (hν : 0 ≤ ν) (hδ : 0 ≤ δ)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : 0 ≤ y) : 0 ≤ C.remainder Q ν (δ,x) y := by
  have hx' : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have hg : 0 ≤ C.free (δ,x) y ^ 2 - C.r (δ,x) y ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (C.r_pos _ _).le (C.below_free hδ hx hy) _)
  rw [C.remainder_eq]
  exact add_nonneg (add_nonneg (mul_nonneg hx' (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (by positivity) hg)

theorem remainder_pos (hν : 0 ≤ ν) (hQ : Q ≠ 0) (hδ : 0 ≤ δ) :
    0 < C.remainder Q ν (δ,0) 0 := by
  have h₁ : C.weight 0 = C.d := by
    erw [C.weight_eq (u := ![1,0,0]) (by
      change (![1,0,0] : V3) ⬝ᵥ ![1,0,0] = 1
      simp [dotProduct,Fin.sum_univ_three])]
    simp [raw,zero_pow (by exact mul_ne_zero (by norm_num) C.hN.ne' : 2*C.N ≠ 0)]
  have h₂ : C.r (δ,0) 0 < C.free (δ,0) 0 := by
    rw [C.r_initial hδ,C.free_eq hδ le_rfl,h₁,mul_zero,add_zero]
    exact sub_lt_self _ C.hd
  have h₃ := sub_pos.mpr (pow_lt_pow_left₀ h₂ (C.r_pos _ _).le (by norm_num : 2 ≠ 0))
  have h₄ := C.free_pos (δ,0) 0
  rw [C.remainder_eq]
  apply add_pos_of_nonneg_of_pos
  · simp only [zero_pow (by norm_num : 2 ≠ 0),sub_zero]
    positivity
  exact mul_pos (by positivity) h₃


lemma coordinate_continuous {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry) (δ y : ℝ) :
    Continuous (fun x => f (δ,x) y) := by
  have h := hf.continuous.comp (show Continuous (fun x : ℝ => ((δ,x),y)) by fun_prop)
  simpa only [comp_def,uncurry] using! h

theorem boundary_integral (δ y : ℝ) :
    (∫ x in (-1:ℝ)..1, C.boundary Q (δ,x) y) = 0 := by
  have hc := coordinate_continuous (divergence_smooth C.conformal_smooth) δ y
  have hw := coordinate_continuous (divergence_smooth (C.connection_smooth Q)) δ y
  have hA := coordinate_continuous (divergence_smooth C.vectorPotential_smooth) δ y
  let k := 2*Q/(C.free (δ,0) y)^2
  change (∫ x in (-1:ℝ)..1, (divergence C.conformal (δ,x) y +
    divergence (C.connection Q) (δ,x) y + k * divergence C.vectorPotential (δ,x) y)) = 0
  have hh : Continuous (fun x => divergence C.conformal (δ,x) y +
      divergence (C.connection Q) (δ,x) y) := hc.add hw
  have hk : Continuous (fun x => k * divergence C.vectorPotential (δ,x) y) :=
    continuous_const.mul hA
  rw [intervalIntegral.integral_add (hh.intervalIntegrable _ _) (hk.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hw.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,divergence_integral C.conformal_smooth,
    divergence_integral (C.connection_smooth Q),divergence_integral C.vectorPotential_smooth]
  ring

theorem remainder_mean (δ y : ℝ) :
    (∫ x in (-1:ℝ)..1, C.deviation Q ν (δ,x) y) =
      ∫ x in (-1:ℝ)..1, C.remainder Q ν (δ,x) y := by
  unfold remainder
  rw [intervalIntegral.integral_sub
    ((coordinate_continuous (C.deviation_smooth Q ν) δ y).intervalIntegrable _ _)
    ((coordinate_continuous (C.boundary_smooth Q) δ y).intervalIntegrable _ _),
    C.boundary_integral,sub_zero]


def excessMean (δ : ℝ) := (∫ x in (-1:ℝ)..1, C.excess Q ν (δ,x)) / 4

theorem excessMean_cont : Continuous (C.excessMean Q ν) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun δ x => C.excess Q ν (δ,x)) (C.excess_smooth Q ν).continuous _ _).div_const _

lemma swapped_mean (δ : ℝ) :
    C.excessMean Q ν δ =
      (∫ y in (0:ℝ)..2, ∫ x in (-1:ℝ)..1, C.remainder Q ν (δ,x) y) / 4 := by
  have hc : Continuous (uncurry (fun x y => C.deviation Q ν (δ,x) y)) := by
    have h := (C.deviation_smooth Q ν).continuous.comp
      (show Continuous (fun z : ℝ × ℝ => ((δ,z.1),z.2)) by fun_prop)
    simpa only [comp_def,uncurry] using! h
  rw [excessMean]
  unfold excess
  rw [intervalIntegral_intervalIntegral_swap (integrableOn_uIoc_prod hc _ _ _ _)]
  simp_rw [C.remainder_mean]

theorem excessMean_pos (hν : 0 ≤ ν) (hQ : Q ≠ 0) (hδ : 0 ≤ δ) :
    0 < C.excessMean Q ν δ := by
  have hc : Continuous (uncurry (fun y x => C.remainder Q ν (δ,x) y)) := by
    have h := (C.remainder_smooth Q ν).continuous.comp
      (show Continuous (fun z : ℝ × ℝ => ((δ,z.2),z.1)) by fun_prop)
    simpa only [comp_def,uncurry] using! h
  rw [C.swapped_mean]
  refine div_pos (intervalIntegral.integral_pos zero_lt_two
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hc _ _).continuousOn ?_ ?_) (by norm_num)
  · intro y hy
    exact intervalIntegral.integral_nonneg (by norm_num)
      (fun x hx => C.remainder_nonneg Q ν hν hδ hx hy.1.le)
  · refine ⟨0,⟨le_rfl,zero_le_two⟩,intervalIntegral.integral_pos (by norm_num)
      (coordinate_continuous (C.remainder_smooth Q ν) δ 0).continuousOn ?_
      ⟨0,by constructor <;> norm_num,C.remainder_pos Q ν hν hQ hδ⟩⟩
    exact fun x hx => C.remainder_nonneg Q ν hν hδ (Ioc_subset_Icc_self hx) le_rfl

theorem linear_gap (hν : 0 ≤ ν) (hQ : Q ≠ 0) :
    ∃ c > 0, ∀ δ ∈ Icc (0:ℝ) 1, c ≤ C.excessMean Q ν δ := by
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (C.excessMean_cont Q ν).continuousOn
  exact ⟨_,C.excessMean_pos Q ν hν hQ ht.1,fun _ hδ => h hδ⟩

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
