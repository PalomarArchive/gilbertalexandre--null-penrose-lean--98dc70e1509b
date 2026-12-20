module

public import NullPenrose.Restart.PulseCross

/-!
# The measured E7 identity with a smooth bounded error coefficient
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

namespace Amplitude

variable (C : Amplitude) (Q ν : ℝ)

/-- A positive smooth extension of b + δy off the closed parameter quadrant. -/
def free (p : Params) (y : ℝ) := C.b * Fid ((C.b+p.1*y)/C.b)

/-- Radial derivative of the doubled RN mass, with the physical thickness
factor suppressed. -/
def reference (p : Params) (y : ℝ) :=
  1 - Q^2/(C.free p y)^2 + 3*ν*(C.free p y)^2

def deviation (p : Params) (y : ℝ) := C.transverse Q ν p y + C.reference Q ν p y

def excess (p : Params) := ∫ y in (0:ℝ)..2, C.deviation Q ν p y

theorem free_smooth : ContDiff ℝ ∞ C.free.uncurry :=
  contDiff_const.mul (smooth_Fid.comp ((contDiff_const.add
    (contDiff_fst.fst.mul contDiff_snd)).div_const _))

theorem free_pos (p : Params) (y : ℝ) : 0 < C.free p y := mul_pos C.b_pos (Fid_pos _)

theorem free_eq {p : Params} {y : ℝ} (hp : 0 ≤ p.1) (hy : 0 ≤ y) :
    C.free p y = C.b+p.1*y := by
  have h := (one_le_div C.b_pos).mpr (le_add_of_nonneg_right (mul_nonneg hp hy))
  rw [free,Fid_eq (by linarith : 1/2 ≤ (C.b+p.1*y)/C.b),
    mul_div_cancel₀ _ C.b_pos.ne']

theorem reference_smooth : ContDiff ℝ ∞ (C.reference Q ν).uncurry :=
  (contDiff_const.sub (contDiff_const.div (C.free_smooth.pow 2)
    (fun z => pow_ne_zero _ (C.free_pos z.1 z.2).ne'))).add
      (contDiff_const.mul (C.free_smooth.pow 2))

theorem deviation_smooth : ContDiff ℝ ∞ (C.deviation Q ν).uncurry :=
  (C.transverse_smooth Q ν).add (C.reference_smooth Q ν)

theorem excess_smooth : ContDiff ℝ ∞ (C.excess Q ν) :=
  twice_smooth (C.deviation_smooth Q ν)

theorem deviation_tail {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 2 ≤ y) (x : ℝ) :
    C.deviation Q ν (δ,x) y = 0 := by
  rw [deviation,C.transverse_tail Q ν hδ hy,reference,C.free_eq hδ (zero_le_two.trans hy)]
  ring

theorem uniform_excess :
    ∃ K > 0, ∀ δ ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (-1:ℝ) 1, |C.excess Q ν (δ,x)| ≤ K := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((C.excess_smooth Q ν).continuous.continuousOn
      (s := Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1))
  exact ⟨max K 1,zero_lt_one.trans_le (le_max_right _ _),
    fun δ hδ x hx => (hK (δ,x) ⟨hδ,hx⟩).trans (le_max_left _ _)⟩


lemma scalar_slice {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry) (p : Params) :
    Continuous (f p) := by
  have h := hf.continuous.comp (show Continuous (fun t : ℝ => (p,t)) from
    continuous_const.prodMk continuous_id)
  simpa only [Function.comp_def,uncurry] using! h

variable {δ T : ℝ} (hδ : 0 < δ) (hT : 2*δ ≤ T)
include hδ hT

lemma reference_integral (x : ℝ) :
    δ * (∫ t in (0:ℝ)..T/δ, C.reference Q ν (δ,x) t) =
      phiQ ν Q (C.b+T) - phiQ ν Q C.b := by
  have ht := zero_le_two.trans ((le_div_iff₀ hδ).mpr hT)
  have he (t : ℝ) (ht' : t ∈ uIcc 0 (T/δ)) :
      HasDerivAt (fun y => phiQ ν Q (C.b+δ*y))
        (δ * C.reference Q ν (δ,x) t) t := by
    rw [uIcc_of_le ht] at ht'
    have hp := add_pos_of_pos_of_nonneg C.b_pos (mul_nonneg hδ.le ht'.1)
    have hd := ((hasDerivAt_id' t).const_mul δ).const_add C.b
    have hh := (hd.add ((hd.pow 3).const_mul ν)).add
      ((hasDerivAt_const t (Q^2)).div hd hp.ne')
    rw [reference,C.free_eq hδ.le ht'.1]
    convert hh using 1
    · rfl
    · ring
  have hc := (continuous_const (y := δ)).mul (scalar_slice (C.reference_smooth Q ν) (δ,x))
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    he (hc.intervalIntegrable _ _),mul_div_cancel₀ _ hδ.ne',mul_zero,add_zero]

lemma excess_eq (x : ℝ) :
    C.excess Q ν (δ,x) =
      (∫ t in (0:ℝ)..T/δ, C.transverse Q ν (δ,x) t) +
        ∫ t in (0:ℝ)..T/δ, C.reference Q ν (δ,x) t := by
  have ht := (le_div_iff₀ hδ).mpr hT
  have hc := scalar_slice (C.deviation_smooth Q ν) (δ,x)
  have hz : (∫ t in (2:ℝ)..T/δ, C.deviation Q ν (δ,x) t) = 0 := by
    calc
      _ = ∫ _ in (2:ℝ)..T/δ, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t hu
        exact C.deviation_tail Q ν hδ.le (le_trans (by rw [inf_eq_left.mpr ht]) hu.1) x
      _ = 0 := by simp
  rw [excess,← add_zero (∫ t in (0:ℝ)..2, C.deviation Q ν (δ,x) t),← hz,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  exact intervalIntegral.integral_add
    ((scalar_slice (C.transverse_smooth Q ν) (δ,x)).intervalIntegrable _ _)
    ((scalar_slice (C.reference_smooth Q ν) (δ,x)).intervalIntegrable _ _)

theorem observed_e7 (θ φ : ℝ) :
    (C.screen hδ hT).chargedAspect (C.W δ Q) (C.pressure δ Q ν) (C.maxwell δ Q) ν θ φ =
      phiQ ν Q C.b + δ * C.excess Q ν (δ,cos θ) := by
  rw [C.screen_aspect,C.excess_eq Q ν hδ hT,mul_add δ,C.reference_integral Q ν hδ hT]
  unfold phiQ
  ring

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
