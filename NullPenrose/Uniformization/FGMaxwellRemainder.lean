module

public import NullPenrose.Uniformization.FGMaxwellCoulomb


/-!
# Pointwise remainder above a radial Maxwell field

We subtract the radial electric and magnetic contribution from the affine
rate, and complete the square on the two flux densities. The resulting
nonnegative expression controls the initial pressure, the discrepancy
of the local charge magnitude and the remaining rate on any subinterval.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace BoundaryMaxwell

open NullPenrose.ChargedPenrose
open RN RN.Maxwell RN.Maxwell.Field
open NullPenrose.ShearedSkyTransport (divZS)
open Polar

namespace Coulomb

variable {S : Physical} {D : Maxwell.Field} (h : S.Saturated) (m : D.Equations S)

variable (S D) in
def paired (x : Sph) := D.Q S * first S D x + D.magneticCharge S * second S D x

variable (S D) in
def tail (x : Sph) := total S D x / (time S x + intercept S x)

variable (S D) in
def remainder (a : ℝ) (x : Sph) :=
  excess S x + tail S D x - 2 / a * paired S D x + (D.totalCharge S / a)^2 * intercept S x

variable (S D) in
def reduced (x : Sph) (s : ℝ) :=
  rate S x s - total S D x / (s + intercept S x)^2

lemma total_nonnegative (x : Sph) : 0 ≤ total S D x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma norm_identity :
    D.totalCharge S ^ 2 = D.Q S ^ 2 + D.magneticCharge S ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma paired_bound (x : Sph) : paired S D x ≤ D.totalCharge S * Real.sqrt (total S D x) := by
  apply le_of_sq_le_sq _ (mul_nonneg (D.total_nonneg S) (Real.sqrt_nonneg _))
  rw [mul_pow,norm_identity,Real.sq_sqrt (total_nonnegative x),paired,total]
  nlinarith [sq_nonneg (D.Q S * second S D x - D.magneticCharge S * first S D x)]

lemma first_cont : Continuous (first S D) :=
  (S.q_C2.continuous.mul D.hp).comp (continuous_const.prodMk continuous_pt)

lemma second_cont : Continuous (second S D) :=
  (S.q_C2.continuous.mul D.hb).comp (continuous_const.prodMk continuous_pt)

lemma paired_cont : Continuous (paired S D) :=
  (continuous_const.mul first_cont).add (continuous_const.mul second_cont)

lemma total_cont : Continuous (total S D) :=
  (first_cont.pow 2).add (second_cont.pow 2)

lemma tail_cont : Continuous (tail S D) :=
  total_cont.div (((S.time.continuous.comp continuous_pt).add (intercept_cont S)))
    fun _ => (add_pos (time_pos _ _) (Rest.intercept_pos _ _)).ne'

lemma remainder_cont (a : ℝ) : Continuous (remainder S D a) :=
  (((excess_cont S).add tail_cont).sub (continuous_const.mul paired_cont)).add
    (continuous_const.mul (intercept_cont S))

lemma coulomb_cont (x : Sph) :
    ContinuousOn (fun s : ℝ => total S D x/(s+intercept S x)^2) (Ici 0) :=
  continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
    fun _ hs => pow_ne_zero _ (add_pos_of_nonneg_of_pos hs (Rest.intercept_pos _ _)).ne'

lemma reduced_cont (x : Sph) : ContinuousOn (reduced S D x) (Ici 0) :=
  (rate_cont S x).continuousOn.sub (coulomb_cont x)

lemma coulomb_integral (x : Sph) :
    (∫ s in (0:ℝ)..time S x, total S D x/(s+intercept S x)^2) =
      total S D x / intercept S x - tail S D x := by
  let F (s : ℝ) := -(total S D x / (s + intercept S x))
  have hd (s : ℝ) (hs : s ∈ uIcc 0 (time S x)) :
      HasDerivAt F (total S D x/(s+intercept S x)^2) s := by
    rw [uIcc_of_le (time_pos _ _).le] at hs
    have hr := add_pos_of_nonneg_of_pos hs.1 (Rest.intercept_pos S x)
    refine (((hasDerivAt_const s (total S D x)).div
      ((hasDerivAt_id' s).add_const _) hr.ne').neg).congr_deriv ?_
    ring
  have hc := (coulomb_cont (D := D) (S := S) x).mono
    (show Icc 0 (time S x) ⊆ Ici 0 from Icc_subset_Ici_self)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc (time_pos S x).le)
  rw [hi]
  unfold F tail
  ring

include h m

lemma reduced_nonnegative (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    0 ≤ reduced S D x s := sub_nonneg.mpr (rate_bound h m x hs)

lemma reduced_estimate (x : Sph) {t : ℝ} (ht : t ∈ Icc 0 (time S x)) :
    initial S x ^ 2 * S.p (pt x) + (∫ s in (0:ℝ)..t, reduced S D x s) ≤
      excess S x + tail S D x - total S D x / intercept S x := by
  have ht' := (time_pos S x).le
  have hi := intervalIntegral.integral_mono_interval (μ := volume) (f := reduced S D x)
    le_rfl ht.1 ht.2 (ae_restrict_of_forall_mem measurableSet_Ioc
      fun _ hs => reduced_nonnegative h m x (Ioc_subset_Icc_self hs))
    (((reduced_cont x).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht')
  unfold reduced at hi ⊢
  rw [intervalIntegral.integral_sub ((rate_cont S x).intervalIntegrable _ _)
      (((coulomb_cont x).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht'),
    coulomb_integral] at hi
  linarith [excess_lower S x ⟨ht',le_rfl⟩]

lemma pointwise {a : ℝ} (ha : 0 < a) (x : Sph) {t : ℝ}
    (ht : t ∈ Icc 0 (time S x)) :
    initial S x ^ 2 * S.p (pt x) + (∫ s in (0:ℝ)..t, reduced S D x s) +
      (Real.sqrt (total S D x) - D.totalCharge S / a * intercept S x)^2 / intercept S x ≤
      remainder S D a x := by
  have hh := reduced_estimate h m x ht
  have hb := mul_le_mul_of_nonneg_left (paired_bound (S := S) (D := D) x)
    (by positivity : 0 ≤ 2/a)
  have hp := Rest.intercept_pos S x
  have hs : (Real.sqrt (total S D x) - D.totalCharge S / a * intercept S x)^2 / intercept S x =
      total S D x / intercept S x -
        2/a * (D.totalCharge S * Real.sqrt (total S D x)) +
        (D.totalCharge S/a)^2 * intercept S x := by
    rw [sub_sq,Real.sq_sqrt (total_nonnegative _)]
    field_simp
  rw [hs,remainder]
  linarith

lemma pressure_and_field {a : ℝ} (ha : 0 < a) (x : Sph) :
    initial S x ^ 2 * S.p (pt x) +
      (Real.sqrt (total S D x) - D.totalCharge S / a * intercept S x)^2 / intercept S x ≤
      remainder S D a x := by
  simpa using pointwise h m ha x ⟨le_rfl,(time_pos S x).le⟩

lemma remainder_nonnegative {a : ℝ} (ha : 0 < a) (x : Sph) :
    0 ≤ remainder S D a x :=
  (add_nonneg (mul_nonneg (sq_nonneg _) (S.hp _ (pt_dot_self x)))
    (div_nonneg (sq_nonneg _) (Rest.intercept_pos _ _).le)).trans (pressure_and_field h m ha x)

lemma integrated {a : ℝ} (ha : 0 < a) (x : Sph) {t : ℝ}
    (ht : t ∈ Icc 0 (time S x)) :
    (∫ s in (0:ℝ)..t, reduced S D x s) ≤ remainder S D a x :=
  ((le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (S.hp _ (pt_dot_self x)))).trans
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (Rest.intercept_pos _ _).le))).trans
    (pointwise h m ha x ht)

end Coulomb
end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
