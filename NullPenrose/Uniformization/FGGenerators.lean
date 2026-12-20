module

public import NullPenrose.Uniformization.FGDeficits

/-!
# From an AdS energy gap to a common subsequence of generators

Vanishing energy gap gives convergence in mean of all the errors measured
by the positive characteristic densities. Along one subsequence, almost
every direction has small error, uniformly on its entire finite ray.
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

namespace Rest


variable {S : ℕ → Physical} {a ν : ℝ}

theorem error_tendsto (ha : 0 < a) (hν : 0 < ν) (hs : ∀ n, (S n).aC = a)
    (he : Tendsto (fun n => (S n).fitted.fixedEnergy ν) atTop (𝓝 (mν ν a))) :
    Tendsto (fun n => ∫ x, error a (S n) x ∂skyMeasure) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => deficit a ν (S n)) atTop (𝓝 0) := by
    simpa [deficit] using (he.const_mul 2).sub_const (2 * mν ν a)
  have hb := (hd.div_const (ν*a/2)).add (hd.add (hd.div_const (ν*a/2)).sqrt)
  simp only [zero_div,Real.sqrt_zero,zero_add] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => integral_nonneg fun x => error_nonneg (S n) x a)
    (fun n => total_error (S n) ha hν (hs n))

/-- A single sequence works for almost all finite sky coordinates. -/
theorem error_subsequence (ha : 0 < a) (hν : 0 < ν) (hs : ∀ n, (S n).aC = a)
    (he : Tendsto (fun n => (S n).fitted.fixedEnergy ν) atTop (𝓝 (mν ν a))) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂skyMeasure, Tendsto (fun i => error a (S (k i)) x) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (error_tendsto ha hν hs he)
  rw [ENNReal.ofReal_zero] at h
  have hm : TendstoInMeasure skyMeasure (fun n => error a (S n)) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    refine h.congr (fun n => ?_)
    have hi := compact_integrable (error_cont (S n) a)
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
        fun x => error_nonneg (S n) x a)]
    exact lintegral_congr fun x => by
      rw [← ofReal_norm,Real.norm_of_nonneg (error_nonneg (S n) x a)]
  exact hm.exists_seq_tendsto_ae

variable {x : Sph}

/-- Good directions are defined on a sequence or subsequence of cuts. -/
def Good (S : ℕ → Physical) (a : ℝ) (x : Sph) : Prop :=
  Tendsto (fun n => error a (S n) x) atTop (𝓝 0)

namespace Good
variable (h : Good S a x)
include h

lemma excess_zero : Tendsto (fun n => excess (S n) x) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => excess_nonneg _ _) (fun _ => le_add_of_nonneg_left (gap_nonneg _ _ _))

lemma trapped_limit {y : ℕ → ℝ}
    (hy : ∀ᶠ n in atTop, initial (S n) x ≤ y n ∧ y n ≤ intercept (S n) x) :
    Tendsto y atTop (𝓝 a) := by
  have hd : Tendsto (fun n => Real.sqrt (2 * error a (S n) x)) atTop (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero] using (Tendsto.const_mul 2 h).sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall (fun _ => norm_nonneg _))
  filter_upwards [hy] with n hn
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((gap_ge (S n) x a _ hn.1 hn.2).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (excess_nonneg (S n) x)) (by norm_num)))

lemma intercept_limit : Tendsto (fun n => intercept (S n) x) atTop (𝓝 a) :=
  h.trapped_limit (Eventually.of_forall (fun _ => ⟨initial_le _ _,le_rfl⟩))

lemma initial_limit : Tendsto (fun n => initial (S n) x) atTop (𝓝 a) :=
  h.trapped_limit (Eventually.of_forall (fun _ => ⟨le_rfl,initial_le _ _⟩))

lemma pressure_limit (ha : 0 < a) : Tendsto (fun n => (S n).p (pt x)) atTop (𝓝 0) := by
  have hb := h.excess_zero.div (h.initial_limit.pow 2) (by positivity)
  rw [zero_div] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => (S n).hp _ (pt_dot_self x)) (fun n =>
      (le_div_iff₀ (sq_pos_of_pos (initial_pos (S n) x))).mpr
        ((mul_comm _ _).trans_le (pressure_lower (S n) x)))

lemma rate_limit {t : ℝ} (ht : 0 ≤ t) (hT : ∀ᶠ n in atTop, t ≤ time (S n) x) :
    Tendsto (fun n => ∫ s in (0:ℝ)..t, rate (S n) x s) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.excess_zero
  · filter_upwards [hT] with n hn
    exact intervalIntegral.integral_nonneg ht fun s hs => rate_nonneg (S n) x ⟨hs.1,hs.2.trans hn⟩
  · filter_upwards [hT] with n hn
    exact integral_rate_le _ _ ⟨ht,hn⟩

end Good

/-- Convergence of the kinetic and matter cost on compact time intervals
forces every continuous pointwise limit to vanish there. -/
theorem Good.rate_vanish (h : Good S a x)
    (hT : Tendsto (fun n => time (S n) x) atTop atTop)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hl : ∀ t, 0 ≤ t → Tendsto (fun n => rate (S n) x t) atTop (𝓝 (f t)))
    {t : ℝ} (ht : 0 ≤ t) : f t = 0 := by
  let T := t + 1
  have hpos : 0 < T := by unfold T; positivity
  have hlarge : ∀ᶠ n in atTop, T ≤ time (S n) x := hT.eventually (eventually_ge_atTop _)
  have hi := ENNReal.tendsto_ofReal (h.rate_limit hpos.le hlarge)
  rw [ENNReal.ofReal_zero] at hi
  have hm : TendstoInMeasure (volume.restrict (Icc 0 T)) (fun n => rate (S n) x) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    refine hi.congr' ?_
    filter_upwards [hlarge] with n hn
    have hint := (rate_cont (S n) x).integrableOn_Icc (μ := volume) (a := 0) (b := T)
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      intervalIntegral.integral_of_le hpos.le,setIntegral_congr_set Ioc_ae_eq_Icc]
    have hp : 0 ≤ᵐ[volume.restrict (Icc 0 T)] rate (S n) x :=
      ae_restrict_of_forall_mem measurableSet_Icc fun s hs =>
        rate_nonneg _ _ ⟨hs.1,hs.2.trans hn⟩
    rw [ofReal_integral_eq_lintegral_ofReal hint hp]
    refine lintegral_congr_ae ?_
    filter_upwards [hp] with s hs
    rw [← ofReal_norm,Real.norm_of_nonneg hs]
  obtain ⟨k,hk,hae⟩ := hm.exists_seq_tendsto_ae
  have hf : f =ᵐ[volume.restrict (Icc 0 T)] (fun _ => 0) := by
    filter_upwards [hae,ae_restrict_mem measurableSet_Icc] with s hs hs'
    exact tendsto_nhds_unique ((hl s hs'.1).comp hk.tendsto_atTop) hs
  exact Measure.eqOn_Icc_of_ae_eq volume hpos.ne hf (hc.mono Icc_subset_Ici_self) continuousOn_const
    (show t ∈ Icc 0 T from ⟨ht,le_add_of_nonneg_right zero_le_one⟩)

end Rest

end NullPenrose.Uniformization.FG
end
