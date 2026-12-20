module

public import NullPenrose.Restart.LayerSharpness

/-!
# Smooth transverse lapse and exterior mass of a charged layer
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

namespace Layer

namespace Parameters

variable (L : Parameters) (Q ν : ℝ)

theorem positive_derivative {s : ℝ} (hs : 0 ≤ s) : HasDerivAt L.positive (L.speed s) s := by
  have ht : 1 / 2 < L.radius s / L.a :=
    (by norm_num : (1:ℝ)/2 < 1).trans_le ((one_le_div L.ha).mpr
      ((le_add_of_nonneg_left hs).trans (cutoff.rδ_bounds L.hδ L.hab hs).1))
  have hg : Continuous (fun t => L.radius t / L.a) := L.radius_smooth.continuous.div_const _
  have hr : HasDerivAt L.radius (L.speed s) s := cutoff.hasDerivAt_rδ s
  apply hr.congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually (lt_mem_nhds ht)] with t h
  rw [positive,Fid_eq (le_of_lt h),mul_div_cancel₀ _ L.ha.ne']

theorem speed_pos (s : ℝ) : 0 < L.speed s := one_pos.trans_le (cutoff.one_le_rδ' L.hδ L.hab s)

theorem speed_derivative (s : ℝ) :
    HasDerivAt L.speed (L.acceleration s) s := cutoff.hasDerivAt_rδ' s

def source (s : ℝ) := 1 + 3 * ν * L.positive s ^ 2 - Q ^ 2 / L.positive s ^ 2

def total (s : ℝ) := ∫ t in (0:ℝ)..s, L.source Q ν t

def lapse (s : ℝ) := L.total Q ν s / (L.positive s * L.speed s)

def mass := observed (L.physical Q) ((L.field Q).H (L.physical Q)) ν

theorem source_smooth : ContDiff ℝ ∞ (L.source Q ν) :=
  (contDiff_const.add (contDiff_const.mul (L.positive_smooth.pow 2))).sub
    (contDiff_const.div (L.positive_smooth.pow 2)
      fun s => pow_ne_zero _ (L.positive_pos s).ne')

theorem total_derivative (s : ℝ) : HasDerivAt (L.total Q ν) (L.source Q ν s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((L.source_smooth Q ν).continuous.intervalIntegrable _ _)
    ((L.source_smooth Q ν).continuous.stronglyMeasurableAtFilter _ _)
    (L.source_smooth Q ν).continuous.continuousAt

theorem total_smooth : ContDiff ℝ ∞ (L.total Q ν) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (L.total_derivative Q ν x).differentiableAt,?_⟩
  rw [show deriv (L.total Q ν) = L.source Q ν from funext fun x => (L.total_derivative Q ν x).deriv]
  exact L.source_smooth Q ν

theorem lapse_smooth : ContDiff ℝ ∞ (L.lapse Q ν) :=
  (L.total_smooth Q ν).div (L.positive_smooth.mul L.speed_smooth)
    fun s => (mul_pos (L.positive_pos s) (L.speed_pos s)).ne'

theorem lapse_zero : L.lapse Q ν 0 = 0 := by simp [lapse,total]

theorem transverse (s : ℝ) :
    L.lapse Q ν s * (L.positive s * L.speed s) = L.total Q ν s :=
  div_mul_cancel₀ _ (mul_pos (L.positive_pos s) (L.speed_pos s)).ne'

theorem transverse_derivative {s : ℝ} (hs : 0 ≤ s) :
    deriv (L.lapse Q ν) s * (L.positive s * L.speed s) +
      L.lapse Q ν s * (L.speed s ^ 2 + L.positive s * L.acceleration s) =
      1 + 3 * ν * L.positive s ^ 2 - Q ^ 2 / L.positive s ^ 2 := by
  have hh := (((L.lapse_smooth Q ν).differentiable (by simp) s).hasDerivAt.mul
    ((L.positive_derivative hs).mul (L.speed_derivative s)))
  simp only [Pi.mul_def,L.transverse,← pow_two] at hh
  exact hh.unique (L.total_derivative Q ν s)


lemma layer_integral :
    L.total Q ν L.δ + (∫ t in (0:ℝ)..L.δ, Q ^ 2 / L.radius t ^ 2) +
      3 * ν * (∫ t in (0:ℝ)..L.δ, ((t + L.b)^2 - L.radius t ^ 2)) =
      L.δ + ν * (L.δ + L.b)^3 - ν * L.b ^ 3 := by
  have hs := (L.source_smooth Q ν).continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 L.δ
  have hi : IntervalIntegrable (fun t => Q ^ 2 / L.radius t ^ 2) MeasureTheory.volume 0 L.δ :=
    ContinuousOn.intervalIntegrable_of_Icc L.hδ.le (continuousOn_const.div
      (L.radius_smooth.continuous.continuousOn.pow 2)
      fun _ ht => pow_ne_zero _ (L.radius_pos ht.1).ne')
  have hv : IntervalIntegrable (fun t => 3 * ν * ((t + L.b)^2 - L.radius t ^ 2))
      MeasureTheory.volume 0 L.δ :=
    (continuous_const.mul (((continuous_id.add continuous_const).pow 2).sub
      (L.radius_smooth.continuous.pow 2))).intervalIntegrable _ _
  let F := fun t => t + ν * (t + L.b)^3
  have he (t : ℝ) (ht : t ∈ uIcc 0 L.δ) :
      HasDerivAt F (L.source Q ν t + Q ^ 2 / L.radius t ^ 2 +
        3 * ν * ((t + L.b)^2 - L.radius t ^ 2)) t := by
    rw [uIcc_of_le L.hδ.le] at ht
    have hd := (hasDerivAt_id' t).add ((((hasDerivAt_id' t).add_const L.b).pow 3).const_mul ν)
    rw [source,L.positive_eq ht.1]
    convert hd using 1
    ring
  rw [total,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hs hi,
    ← intervalIntegral.integral_add (hs.add hi) hv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt he ((hs.add hi).add hv)]
  simp [F]

theorem at_join :
    L.total Q ν L.δ =
      L.δ + L.b - 2 * L.mass Q ν + Q ^ 2 / (L.δ + L.b) + ν * (L.δ + L.b)^3 := by
  rw [mass,L.observation,ConvexCutoff.obs]
  have hi := L.split Q
  unfold radius at hi
  rw [← hi]
  have h := L.layer_integral Q ν
  unfold radius at h
  linarith only [h]


theorem beyond {s : ℝ} (hs : L.δ ≤ s) :
    L.total Q ν s =
      s + L.b - 2 * L.mass Q ν + Q ^ 2 / (s + L.b) + ν * (s + L.b)^3 := by
  let F := fun t => t + L.b - 2 * L.mass Q ν + Q ^ 2 / (t + L.b) + ν * (t + L.b)^3
  have he (t : ℝ) (ht : t ∈ uIcc L.δ s) : HasDerivAt F (L.source Q ν t) t := by
    rw [uIcc_of_le hs] at ht
    have hp := add_pos (L.hδ.trans_le ht.1) (L.ha.trans_le L.hab)
    have hd := (hasDerivAt_id' t).add_const L.b
    have hh := ((hd.sub_const (2 * L.mass Q ν)).add
      ((hasDerivAt_const t (Q ^ 2)).div hd hp.ne')).add ((hd.pow 3).const_mul ν)
    rw [source,L.positive_eq (L.hδ.le.trans ht.1),L.radius_outer ht.1]
    convert hh using 1
    ring
  have hc := (L.source_smooth Q ν).continuous
  have hi := hc.intervalIntegrable (μ := MeasureTheory.volume) L.δ s
  have heq : L.total Q ν L.δ + (F s - F L.δ) = L.total Q ν s := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt he hi]
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 L.δ) hi
  rw [← heq,show L.total Q ν L.δ = F L.δ from L.at_join Q ν,add_sub_cancel]

theorem exterior {s : ℝ} (hs : L.δ ≤ s) :
    L.lapse Q ν s =
      1 - 2 * L.mass Q ν / (s + L.b) + Q ^ 2 / (s + L.b)^2 + ν * (s + L.b)^2 := by
  have hp := add_pos (L.hδ.trans_le hs) (L.ha.trans_le L.hab)
  rw [lapse,L.beyond Q ν hs,L.positive_eq (L.hδ.le.trans hs),L.radius_outer hs,L.speed_outer hs]
  field_simp


theorem exterior_second {s : ℝ} (hs : L.δ < s) :
    deriv (deriv (L.lapse Q ν)) s * L.positive s + 2 * deriv (L.lapse Q ν) s =
      6 * ν * L.positive s + 2 * Q ^ 2 / L.positive s ^ 3 := by
  have hh := (L.lapse_smooth Q ν).differentiable (by simp) s
  have hd := (contDiff_infty_iff_deriv.mp (L.lapse_smooth Q ν)).2.differentiable (by simp) s
  have hp := L.positive_derivative (L.hδ.le.trans hs.le)
  rw [L.speed_outer hs.le] at hp
  have h0 := L.positive_pos s
  have hc := ((hasDerivAt_const s (1:ℝ)).add ((hp.pow 2).const_mul (3*ν))).sub
    ((hasDerivAt_const s (Q ^ 2)).div (hp.pow 2) (pow_ne_zero _ h0.ne'))
  have he := ((hd.hasDerivAt.mul hp).add hh.hasDerivAt).congr_of_eventuallyEq
    (f₁ := L.source Q ν) (by
      filter_upwards [Ioi_mem_nhds hs] with t (ht : L.δ < t)
      have h := L.transverse_derivative Q ν (L.hδ.le.trans ht.le)
      rw [L.speed_outer ht.le,L.acceleration_outer ht.le,mul_one,one_pow,mul_zero,add_zero,mul_one]
        at h
      exact h.symm)
  have h1 := he.unique hc
  simp only [Pi.pow_apply] at h1
  rw [two_mul,← add_assoc]
  rw [mul_one] at h1
  rw [h1]
  field_simp
  ring

end Parameters

end Layer

end RN


end

end NullPenrose.ShearedFit
