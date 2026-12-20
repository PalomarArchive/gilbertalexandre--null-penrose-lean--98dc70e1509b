module

public import NullPenrose.Restart.Coulomb
public import NullPenrose.ChargedPenrose
public import NullPenrose.ShearedComplete.PhysicalRigidity

/-!
# The electric cost of every discarded interval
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

open NullPenrose.ChargedPenrose

variable (S : Physical)

/-- Root mean square of the optical intercept. -/
def rms : ℝ := Real.sqrt (∫ ω, (S.X ω).u ^ 2 ∂skyProb)

theorem intercept_pos (ω : Angle) : 0 < (S.X ω).u :=
  ((S.X ω).r_pos le_rfl).trans_le (radius_le_intercept _)

theorem intercept_integrable : Integrable (fun ω => (S.X ω).u) skyProb :=
  integrable_skyProb (Current.u_cont S).continuousOn

theorem intercept_power (n : ℕ) : Integrable (fun ω => (S.X ω).u ^ n) skyProb :=
  integrable_skyProb ((Current.u_cont S).pow n).continuousOn

theorem rms_square : rms S ^ 2 = ∫ ω, (S.X ω).u ^ 2 ∂skyProb :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem area_sq : S.aC ^ 2 = ∫ ω, (S.X ω).r 0 ^ 2 ∂skyProb :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem area_le_rms : S.aC ≤ rms S := by
  apply Real.sqrt_le_sqrt
  exact integral_mono S.area_integrable (intercept_power S 2)
    fun ω => pow_le_pow_left₀ ((S.X ω).r_pos le_rfl).le (radius_le_intercept _) _

theorem rms_pos : 0 < rms S := S.aC_pos.trans_le (area_le_rms S)

theorem radius_bound (ω : Angle) {s : ℝ} (hs : 0 ≤ s) : (S.X ω).r s ≤ s + (S.X ω).u := by
  rcases le_total s (S.X ω).T with h | h
  · have ht := monotone_excess (S.X ω) ⟨hs,h⟩ ⟨(S.X ω).hT.le,le_rfl⟩ h
    simp only [(S.X ω).r_tail le_rfl] at ht
    linarith
  · exact ((S.X ω).r_tail h).le

theorem radius_sq_cont {s : ℝ} (hs : 0 ≤ s) : Continuous (fun ω => (S.X ω).r s ^ 2) := by
  have h := (basisCoframe S).Dt_continuous.comp ((continuous_const (y := s)).prodMk continuous_id)
  simp only [Function.comp_def, max_eq_left hs] at h
  exact h.congr fun ω => S.determinant axesTrial ω hs

theorem radius_sq_integrable {s : ℝ} (hs : 0 ≤ s) : Integrable (fun ω => (S.X ω).r s ^ 2) skyProb :=
  integrable_skyProb (radius_sq_cont S hs).continuousOn

namespace Current

def average (A : Current) (S : Physical) (s : ℝ) := ∫ ω, A.price S 0 ω s ∂skyProb

/-- Electric energy domination and conservation are stated level by level.
In particular the electric field can jump across a tilted graph. -/
structure Electric (A : Current) (S : Physical) (Q : ℝ) : Prop where
  measurable : ∀ s, 0 ≤ s → Measurable (fun ω => A.electric (s,sky ω))
  bound : ∀ ω s, 0 ≤ s → A.electric (s,sky ω) ^ 2 ≤ A.e S 0 ω s
  conserved : ∀ s, 0 ≤ s →
    (∫ ω, (S.X ω).r s ^ 2 * A.electric (s,sky ω) ∂skyProb) = Q

variable {S} {A : Current} {H : V3 → ℝ} {Q s : ℝ}

theorem Electric.dominated (e : A.Electric S Q) (ω : Angle) (hs : 0 ≤ s) :
    (S.X ω).r s ^ 2 * A.electric (s,sky ω) ^ 2 ≤ A.price S 0 ω s := by
  have h := mul_le_mul_of_nonneg_left (e.bound ω s hs) (sq_nonneg ((S.X ω).r s))
  have hk : 0 ≤ kinetic S 0 ω s := by unfold kinetic volume; positivity
  rw [price, volume, zero_add]
  exact le_add_of_nonneg_of_le hk h

namespace Coulomb

variable (h : A.Coulomb S H) (e : A.Electric S Q)
include h e

theorem electric_sq (hs : 0 ≤ s) :
    Integrable (fun ω => (S.X ω).r s ^ 2 * A.electric (s,sky ω) ^ 2) skyProb := by
  apply (h.level_cost hs).mono'
  · exact ((radius_sq_cont S hs).measurable.mul ((e.measurable s hs).pow_const 2)).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact e.dominated ω hs

theorem electric_flux (hs : 0 ≤ s) :
    Integrable (fun ω => (S.X ω).r s ^ 2 * A.electric (s,sky ω)) skyProb := by
  apply ((radius_sq_integrable S hs).add (h.electric_sq e hs)).mono'
  · exact ((radius_sq_cont S hs).measurable.mul (e.measurable s hs)).aestronglyMeasurable
  filter_upwards with ω
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  change _ ≤ (S.X ω).r s ^ 2 + (S.X ω).r s ^ 2 * A.electric (s,sky ω) ^ 2
  have hp : |A.electric (s,sky ω)| ≤ 1 + A.electric (s,sky ω) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (A.electric (s,sky ω) + 1),
      sq_nonneg (A.electric (s,sky ω) - 1)]
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg ((S.X ω).r s))]

/-- The average price on every discarded level dominates the Coulomb cost
at the optical RMS radius. -/
theorem flux (s : ℝ) (hs : 0 ≤ s) : Q ^ 2 / (s + rms S) ^ 2 ≤ A.average S s := by
  have hb := level_flux_bound (P := skyProb) (Pm := fun ω => A.electric (s,sky ω))
    (r := fun ω => (S.X ω).r s) (u := fun ω => (S.X ω).u) hs (rms_pos S)
    (fun ω => ((S.X ω).r_pos hs).le) (fun ω => radius_bound S ω hs)
    (radius_sq_integrable S hs) (h.electric_flux e hs) (h.electric_sq e hs)
    (intercept_integrable S) (intercept_power S 2) (rms_square S).symm (e.conserved s hs)
  exact hb.trans (integral_mono (h.electric_sq e hs) (h.level_cost hs) (fun ω => e.dominated ω hs))

/-- Energy that has already been paid before the translated cut. -/
theorem discarded (τ : ℝ) (hτ : 0 ≤ τ) :
    Q ^ 2 * (1 / rms S - 1 / (rms S + τ)) ≤
      (∫ ω, (∫ s in Ioi (0:ℝ), A.price S 0 ω s) ∂skyProb) -
      (∫ ω, (∫ s in Ioi (0:ℝ), A.price S τ ω s) ∂skyProb) := by
  have hi : IntegrableOn (A.average S) (Ioi 0) := h.price_level
  have ht : IntervalIntegrable (A.average S) MeasureTheory.volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mpr (hi.mono_set Ioc_subset_Ioi_self)
  have hu := rms_pos S
  have hc : ContinuousOn (fun s => Q ^ 2 / (s + rms S) ^ 2) (Icc 0 τ) :=
    continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      (fun s hs => pow_ne_zero _ (add_pos_of_nonneg_of_pos hs.1 hu).ne')
  rw [h.price_swap 0 le_rfl,h.price_swap τ hτ,← restart_integral hu hτ]
  change _ ≤ (∫ s in Ioi 0, A.average S s) - ∫ s in Ioi τ, A.average S s
  rw [← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hτ)),
    add_sub_cancel_right]
  exact intervalIntegral.integral_mono_on hτ (hc.intervalIntegrable_of_Icc hτ) ht
    fun s hs => h.flux e s hs.1

/-- The extremal comparison is needed only at the single chosen restart
level. The pressure at this interior cut does not occur. -/
theorem optimized
    (ht : 2*Q ≤ (∫ ω, (S.X ω).u ∂skyProb) + max 0 (Q-rms S) +
      ∫ ω, (∫ s in Ioi (0:ℝ), A.price S (max 0 (Q-rms S)) ω s) ∂skyProb) :
    2*Q + (max 0 (Q-rms S))^2 / rms S ≤ (∫ ω, (S.X ω).u ∂skyProb) +
      ∫ ω, (∫ s in Ioi (0:ℝ), A.price S 0 ω s) ∂skyProb := by
  have hd := h.discarded e (max 0 (Q-rms S)) (le_max_left _ _)
  rcases le_or_gt Q (rms S) with hq | hq
  · rw [max_eq_left (sub_nonpos.mpr hq)] at ht ⊢
    simpa using ht
  · rw [max_eq_right (sub_nonneg.mpr hq.le)] at ht hd ⊢
    have hu := rms_pos S
    have hq' := hu.trans hq
    have he : Q^2 * (1 / rms S - 1 / (rms S + (Q-rms S))) =
        (Q-rms S) + (Q-rms S)^2 / rms S := by
      rw [add_sub_cancel]
      field_simp
      ring
    linarith

end Coulomb

end Current

end RN


end

end NullPenrose.ShearedFit
