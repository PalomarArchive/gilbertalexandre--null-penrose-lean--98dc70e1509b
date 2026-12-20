module

public import NullPenrose.Uniformization.FGMaxwellPrice


/-!
# Local control by the AdS volume loss

At a positive affine level s the missing volume controls s times the
squared distance of the radius from its terminal tangent line. Monotonicity
of the optical delay gives the estimate on the whole preceding interval.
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

open RN (rms rms_pos)
variable (S : Physical) (x : Sph)

/-- Pointwise volume loss on the true sphere, including the variation
of the intercept around its root mean square. -/
def loss (S : Physical) (x : Sph) :=
  (intercept S x - rms S) ^ 2 * (2 * intercept S x + rms S) +
    2 * (volumePrice S x - intercept S x ^ 3)

lemma loss_nonnegative : 0 ≤ loss S x := by
  have hu := intercept_pos S x
  have h₂ := rms_pos S
  exact add_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (volume_lower S x)))

lemma loss_cont : Continuous (loss S) :=
  ((((intercept_cont S).sub continuous_const).pow 2).mul
    ((continuous_const.mul (intercept_cont S)).add continuous_const)).add
    (continuous_const.mul ((volumePrice_cont S).sub ((intercept_cont S).pow 3)))

lemma loss_defect (w : ℝ × ℝ) : loss S (skyPt w) = RN.defect S w := by
  dsimp only [loss,intercept,volumePrice]
  rw [show pt (skyPt w) = Observer.n w from pt_skyPt w,← S.datum_volume w 0,
    ← show (S.X w).u = S.u (Observer.n w) from S.radius w]
  let D := datum S.fitted_smooth 0
  change ((S.X w).u - rms S)^2 * (2 * (S.X w).u + rms S) +
    2 * ((D.u w.1 w.2 ^ 3 + 3 * D.Cc w.1 w.2) - (S.X w).u ^ 3) =
      ((S.X w).u - rms S)^2 * (2 * (S.X w).u + rms S) + 6 * D.Cc w.1 w.2
  rw [show D.u w.1 w.2 = (S.X w).u from (observed S.fitted_smooth 0).u_eq w]
  ring

lemma loss_integral : (∫ x, loss S x ∂skyMeasure) = 2 * RN.surplus S := by
  rw [integral_skyMeasure (loss_cont S).aestronglyMeasurable]
  simp_rw [loss_defect]
  exact RN.integral_defect S

def residual (S : Physical) (x : Sph) (s : ℝ) :=
  s + intercept S x - ray S x s

def volumeIntegrand (S : Physical) (x : Sph) (s : ℝ) :=
  (s + intercept S x)^2 - S.q (s,pt x)

lemma residual_nonnegative {s : ℝ} (hs : s ∈ Icc 0 (time S x)) : 0 ≤ residual S x s := by
  unfold residual
  linarith [(ray_trapped S x hs).2]

lemma residual_decreasing : AntitoneOn (residual S x) (Icc 0 (time S x)) := by
  intro s hs t ht hst
  obtain ⟨w,hw⟩ := represents x
  rw [residual,residual,ray_eq S hw hs,ray_eq S hw ht]
  rw [Rest.time_eq S hw] at hs ht
  linarith [monotone_excess (S.X w) hs ht hst]

lemma volume_cont : Continuous (volumeIntegrand S x) :=
  ((continuous_id'.add continuous_const).pow 2).sub
    (S.q_C2.continuous.comp (continuous_id'.prodMk continuous_const))

lemma volume_controls {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    residual S x s ^ 2 ≤ volumeIntegrand S x s := by
  have h : S.q (s,pt x) = ray S x s ^ 2 :=
    (Real.sq_sqrt (S.q_pos _).le).symm
  rw [volumeIntegrand,h]
  have hp := mul_nonneg (ray_pos S x s).le (residual_nonnegative S x hs)
  unfold residual at *
  nlinarith

lemma volume_integral :
    3 * (∫ s in (0:ℝ)..time S x, volumeIntegrand S x s) =
      volumePrice S x - intercept S x ^ 3 := by
  have hc : Continuous (fun t : ℝ => (t + intercept S x)^2) :=
    (continuous_id'.add continuous_const).pow 2
  have hq : Continuous (fun t : ℝ => S.q (t,pt x)) :=
    S.q_C2.continuous.comp (continuous_id'.prodMk continuous_const)
  unfold volumeIntegrand
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (hq.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right (fun t => t^2) (intercept S x),
    integral_pow,zero_add]
  unfold volumePrice Physical.volumeDensity intercept time
  norm_num
  ring

lemma delay_cost {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    s * residual S x s ^ 2 ≤ ∫ t in (0:ℝ)..time S x, volumeIntegrand S x t := by
  have hc := volume_cont S x
  have hb : 0 ≤ᵐ[volume.restrict (Ioc 0 (time S x))] volumeIntegrand S x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (sq_nonneg _).trans (volume_controls S x (Ioc_subset_Icc_self ht))
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 hb
    (hc.intervalIntegrable _ _))
  have hp : (∫ _ in (0:ℝ)..s, residual S x s ^ 2) ≤ ∫ t in (0:ℝ)..s, volumeIntegrand S x t := by
    apply intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const (hc.intervalIntegrable _ _)
    intro t ht
    have ht' : t ∈ Icc 0 (time S x) := ⟨ht.1,ht.2.trans hs.2⟩
    exact (pow_le_pow_left₀ (residual_nonnegative S x hs)
      (residual_decreasing S x ht' hs ht.2) _).trans (volume_controls S x ht')
  simpa [intervalIntegral.integral_const] using hp

lemma delay_control {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    s * residual S x s ^ 2 ≤ loss S x := by
  have hu := intercept_pos S x
  have h₂ := rms_pos S
  have h := mul_nonneg (sq_nonneg (intercept S x - rms S)) (by
    positivity : 0 ≤ 2 * intercept S x + rms S)
  unfold loss
  linarith [delay_cost S x hs,volume_integral S x,volume_lower S x]

lemma variance_control :
    S.aC * (intercept S x - rms S)^2 ≤ loss S x := by
  have hu := intercept_pos S x
  have h : S.aC ≤ 2 * intercept S x + rms S := by linarith [RN.area_le_rms S]
  rw [loss,mul_comm S.aC]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr (volume_lower _ _))))

theorem loss_subsequence {Y : ℕ → Physical}
    (hl : Tendsto (fun n => RN.surplus (Y n)) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂skyMeasure, Tendsto (fun i => loss (Y (k i)) x) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => ∫ x, loss (Y n) x ∂skyMeasure) atTop (𝓝 0) := by
    simp_rw [loss_integral]
    simpa using hl.const_mul 2
  have h := ENNReal.tendsto_ofReal hi
  rw [ENNReal.ofReal_zero] at h
  have hm : TendstoInMeasure skyMeasure (fun n => loss (Y n)) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    refine h.congr (fun n => ?_)
    have h' := compact_integrable (loss_cont (Y n))
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm h'.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal h' (Eventually.of_forall
        fun x => loss_nonnegative (Y n) x)]
    exact lintegral_congr fun x => by
      rw [← ofReal_norm,Real.norm_of_nonneg (loss_nonnegative (Y n) x)]
  exact hm.exists_seq_tendsto_ae

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
