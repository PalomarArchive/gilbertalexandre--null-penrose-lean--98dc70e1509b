module

public import NullPenrose.ShearedComplete.CutCone

/-!
# # Radially averaged electric densities

The compensation is an integral against a nonnegative density of mass
1−χ. Its derivative cancels exactly the extra derivative of χ in the
electric constraint.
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


namespace Radiation.Cut

def drop (T s : ℝ) := Real.smoothTransition (s-T)
def factor (T s : ℝ) := 1 - drop T s
def average (T : ℝ) (p : ℝ → ℝ) (s : ℝ) := ∫ t in (0:ℝ)..s, deriv (drop T) t * p t
def electric (T : ℝ) (p : ℝ → ℝ) (s : ℝ) := factor T s * p s + average T p s

variable {T s C : ℝ} {p : ℝ → ℝ}

lemma drop_smooth (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (drop T) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma factor_smooth (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (factor T) :=
  contDiff_const.sub (drop_smooth T)

lemma drop_zero (hs : s ≤ T) : drop T s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

lemma factor_one (hs : s ≤ T) : factor T s = 1 := by rw [factor,drop_zero hs,sub_zero]

lemma factor_zero (hs : T+1 ≤ s) : factor T s = 0 := by
  rw [factor,drop,Real.smoothTransition.one_of_one_le (by linarith),sub_self]

lemma factor_mem (T s : ℝ) : factor T s ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

lemma drop_nonneg (T s : ℝ) : 0 ≤ deriv (drop T) s :=
  (show Monotone (drop T) from Real.smoothTransition.monotone.comp
    (show Monotone (fun t => t-T) from fun _ _ h => sub_le_sub h le_rfl)).deriv_nonneg


lemma deriv_continuous (T : ℝ) : Continuous (deriv (drop T)) :=
  (drop_smooth T).continuous_deriv (by norm_num)

lemma average_bound (hT : 0 ≤ T) (hs : 0 ≤ s) (hp : ContinuousOn p (Ici 0))
    (hC : ∀ t ≥ 0, |p t| ≤ C) : |average T p s| ≤ (1-factor T s) * C := by
  have hd := deriv_continuous T
  have hi := (hd.continuousOn.mul hp).abs
  have hv : IntervalIntegrable (fun t => |deriv (drop T) t * p t|) MeasureTheory.volume 0 s :=
    (hi.mono (uIcc_of_le hs ▸ Icc_subset_Ici_self)).intervalIntegrable
  apply (intervalIntegral.abs_integral_le_integral_abs hs (μ := MeasureTheory.volume)).trans
  refine (intervalIntegral.integral_mono_on (g := fun t => deriv (drop T) t * C) hs hv
    ((hd.mul continuous_const).intervalIntegrable _ _ (μ := MeasureTheory.volume)) ?_).trans ?_
  · intro t ht
    rw [abs_mul,abs_of_nonneg (drop_nonneg T t)]
    exact mul_le_mul_of_nonneg_left (hC t ht.1) (drop_nonneg T t)
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (drop_smooth T).differentiable (by norm_num) t)
    (hd.intervalIntegrable _ _),drop_zero hT,factor]
  exact le_of_eq (by ring)


lemma average_deriv (T : ℝ) (hs : 0 < s) (hp : ContinuousOn p (Ici 0)) :
    HasDerivAt (average T p) (deriv (drop T) s * p s) s := by
  have hv := (deriv_continuous T).continuousOn.mul hp
  have hm : Ici (0:ℝ) ∈ 𝓝 s := Ici_mem_nhds hs
  have hi : IntervalIntegrable (fun t => deriv (drop T) t * p t) MeasureTheory.volume 0 s :=
    (hv.mono (by rw [uIcc_of_le hs.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hi
    ((hv.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs) (hv.continuousAt hm)


lemma electric_deriv {v : ℝ} (T : ℝ) (hs : 0 < s) (hp : ContinuousOn p (Ici 0))
    (hd : HasDerivAt p v s) : HasDerivAt (electric T p) (factor T s * v) s := by
  have hχ : HasDerivAt (factor T) (-deriv (drop T) s) s :=
    ((drop_smooth T).differentiable (by norm_num) s).hasDerivAt.const_sub _
  refine ((hχ.mul hd).add (average_deriv T hs hp)).congr_deriv ?_
  ring

lemma electric_eq (hT : 0 ≤ T) (hs : 0 ≤ s) (ht : s ≤ T)
    (hp : ContinuousOn p (Ici 0)) (hC : ∀ t ≥ 0, |p t| ≤ C) :
    electric T p s = p s := by
  have ha := average_bound hT hs hp hC
  rw [factor_one ht,sub_self,zero_mul,abs_nonpos_iff] at ha
  rw [electric,factor_one ht,one_mul,ha,add_zero]


lemma electric_continuous (hT : 0 < T) (hp : ContinuousOn p (Ici 0))
    (hC : ∀ t ≥ 0, |p t| ≤ C) (hd : ∀ t > 0, DifferentiableAt ℝ p t) :
    ContinuousOn (electric T p) (Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl|ht
  · refine (hp _ le_rfl).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hT)] with y hy hy'
      exact electric_eq hT.le hy hy' hp hC
    exact electric_eq hT.le le_rfl hT.le hp hC
  exact (electric_deriv T ht hp (hd t ht).hasDerivAt).continuousAt.continuousWithinAt


lemma compensated {ρ : ℝ} (hT : 0 ≤ T) (hs : 0 < s) (hρ : s^2 ≤ ρ)
    (hp : ContinuousOn p (Ici 0)) (hC : ∀ t ≥ 0, |p t| ≤ C) :
    ∃ q, electric T p s / ρ = factor T s * (p s / ρ) + (1-factor T s)*q ∧
      (1-factor T s)*q^2 ≤ ((1-factor T s)*C^2/s^2)/ρ := by
  have h₀ : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hd : 0 ≤ 1-factor T s := sub_nonneg.mpr (factor_mem T s).2
  have ha := average_bound hT hs.le hp hC
  rcases hd.eq_or_lt with ht|hd
  · rw [← ht,zero_mul,abs_nonpos_iff] at ha
    exact ⟨0,by rw [electric,ha,add_zero,← ht,zero_mul,add_zero,mul_div_assoc],
      by rw [← ht,zero_mul,zero_mul,zero_div,zero_div]⟩
  let b := average T p s / (1-factor T s)
  have hb : |b| ≤ C := by
    unfold b
    rw [abs_div,abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (by rw [mul_comm]; exact ha)
  refine ⟨b/ρ,by unfold b electric; field_simp,?_⟩
  rw [div_pow,← mul_div_assoc]
  have h : b^2 ≤ C^2 := by nlinarith [abs_le.mp hb]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg s),
    mul_le_mul_of_nonneg_left hρ (sq_nonneg C)]

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
