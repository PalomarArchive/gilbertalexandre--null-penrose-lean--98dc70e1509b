module

public import NullPenrose.Uniformization.FGRadialPressure

/-!
# The converse AdS equality and the limiting pressure

At equality finite angular relabelings need not be isometries. The
finite-sky intercept, its gradient, the matter and pressure are treated
in that actual gauge. The two exact prices give the limiting rest energy,
and the pressure formula tends to the Schwarzschild–AdS law.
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


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


variable {S : ℕ → Physical} {C : Clock S} {G : Gauge C} {a : ℝ}

lemma integral_limit_const {f : ℕ → Sph → ℝ} {M c : ℝ}
    (hc : ∀ n, Continuous (f n)) (hb : ∀ᶠ n in atTop, ∀ x, ‖f n x‖ ≤ M)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ x, f n x ∂skyMeasure) atTop (𝓝 c) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := f) (μ := skyMeasure) (f := fun _ => c) (fun _ => M)
    (Eventually.of_forall fun n => (hc n).aestronglyMeasurable)
    (hb.mono fun _ h => Eventually.of_forall h)
    (integrable_const M) (Eventually.of_forall ht)
  rwa [integral_const,probReal_univ,one_smul] at h

lemma cost_le {v : V3} {b : ℝ} (h : ‖v‖ ≤ b) : v ⬝ᵥ v ≤ 3*b^2 := by
  have hh (i : Fin 3) : v i * v i ≤ b^2 := by
    have hi := (norm_le_pi_norm v i).trans h
    rw [Real.norm_eq_abs] at hi
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  calc v ⬝ᵥ v ≤ ∑ _ : Fin 3, b^2 := Finset.sum_le_sum fun i _ => hh i
       _ = 3*b^2 := by simp

namespace Gauge.Radial

variable (h : G.Radial a)
include h

lemma intercept_limit (x : Sph) : Tendsto (fun n => intercept (S n) x) atTop (𝓝 a) := by
  simp only [h.affine.intercept_affine]
  simpa using (C.measure_limit x).mul_const a

lemma gradient_limit (x : Sph) : Tendsto (fun n => tilt (S n) x) atTop (𝓝 0) := by
  simp only [tilt,G.delay_gradient h.affine]
  simpa using (G.grad_limit x).const_smul a

lemma cost_limit (x : Sph) : Tendsto (fun n => angularCost (S n) x) atTop (𝓝 0) := by
  simpa [angularCost] using dot_limit (h.gradient_limit x) (h.gradient_limit x)

lemma bounds (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ x, ‖price (S n) x‖ ≤ 8*a ∧ ‖volumePrice (S n) x‖ ≤ (2*a)^3 := by
  filter_upwards [G.bounded] with n hn
  intro x
  obtain ⟨hl,hu,hg⟩ := hn x
  have h₁ : a/2 ≤ intercept (S n) x := by
    rw [h.affine.intercept_affine]
    nlinarith
  have h₂ : intercept (S n) x ≤ 2*a := by
    rw [h.affine.intercept_affine]
    exact mul_le_mul_of_nonneg_right hu ha.le
  have h₃ : angularCost (S n) x ≤ 3*a^2 := by
    apply cost_le
    rw [tilt,G.delay_gradient h.affine,norm_smul,Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_right ha.le hg
  have h₄ : 0 ≤ angularCost (S n) x := by
    unfold angularCost dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hi := intercept_pos (S n) x
  rw [(h.branch n).price_eq,(h.branch n).volume_eq,Real.norm_of_nonneg
    (add_nonneg hi.le (div_nonneg h₄ hi.le)),Real.norm_of_nonneg (pow_nonneg hi.le 3)]
  refine ⟨?_,pow_le_pow_left₀ hi.le h₂ _⟩
  have hc : angularCost (S n) x / intercept (S n) x ≤ 6*a := by
    rw [div_le_iff₀ hi]
    nlinarith
  linarith

theorem energy_limit (ha : 0 < a) (ν : ℝ) :
    Tendsto (fun n => (S n).fitted.fixedEnergy ν) atTop (𝓝 (mν ν a)) := by
  have hp := integral_limit_const (fun n => price_cont (S n))
    ((h.bounds ha).mono fun _ hb x => (hb x).1) (c := a) (by
      intro x
      simp only [(h.branch _).price_eq]
      simpa using (h.intercept_limit x).add ((h.cost_limit x).div (h.intercept_limit x) ha.ne'))
  have hv := integral_limit_const (fun n => volumePrice_cont (S n))
    ((h.bounds ha).mono fun _ hb x => (hb x).2) (c := a^3) (by
      intro x
      simp only [(h.branch _).volume_eq]
      exact (h.intercept_limit x).pow 3)
  refine ((hp.add (hv.const_mul ν)).div_const 2).congr fun n => ?_
  rw [integral_total,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem pressure_limit (ha : 0 < a) (ν : ℝ) (w : ℝ × ℝ)
    (hT : Tendsto (fun n => time (S n) (skyPt w)) atTop atTop)
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => (S n).fitted.levelP ν s w.1 w.2) atTop
      (𝓝 (-(1 - 2*mν ν a/(s+a) + ν*(s+a)^2)/(s+a))) := by
  have hp := add_pos_of_nonneg_of_pos hs ha
  have hu := h.intercept_limit (skyPt w)
  have hc := h.cost_limit (skyPt w)
  have hr := hu.const_add s
  have hl := ((((hc.div hu ha.ne').const_add (-s)).sub (hc.div hr hp.ne')).sub
    (((hr.pow 3).sub (hu.pow 3)).const_mul ν)).div (hr.pow 2) (pow_ne_zero 2 hp.ne')
  rw [zero_div,zero_div,add_zero,sub_zero] at hl
  have he : (-s - ν*((s+a)^3-a^3))/(s+a)^2 =
      -(1 - 2*mν ν a/(s+a) + ν*(s+a)^2)/(s+a) := by
    unfold mν
    field_simp
    ring
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [hT.eventually (eventually_ge_atTop s)] with n hn
  rw [time_eq (S n) (pt_skyPt w).symm] at hn
  exact ((h.branch n).pressure w ν ⟨hs,hn⟩).symm

end Gauge.Radial

variable {A : Data} {B : A.Atlas} {O : Observer}

theorem AtRest.energy_iff (h : AtRest A a O) (ha : 0 < a) :
    observedEnergy A O = mν A.nu a ↔
      A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mν A.nu a ^ 2) := by
  refine ⟨?_,h.energy ha⟩
  intro he
  have hν := A.nu_pos
  have hm : 0 < mν A.nu a := by unfold mν; positivity
  have hp := mul_pos (Real.cosh_pos O.t) hm
  have hyp := Real.cosh_sq_sub_sinh_sq O.t
  rw [h.rapidity] at hyp
  field_simp at hyp
  have hc : (Real.cosh O.t * mν A.nu a)^2 = ‖A.boundaryDipole‖^2 + mν A.nu a^2 := by
    nlinarith
  rw [← hc,Real.sqrt_sq hp.le]
  rw [observedEnergy,h.axis,h.rapidity] at he
  field_simp at he
  apply mul_left_cancel₀ hp.ne'
  linarith

namespace Exhaustion

variable (D : Exhaustion B a)

/-- Equality characterized on the common affine sheet. -/
theorem equality_iff (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O)
    {C : Clock (D.boosted O)} (G : Gauge C) :
    A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mν A.nu a ^ 2) ↔ G.Radial a := by
  refine ⟨fun he => D.radial_of_equality hn ha ho he G,fun h => (ho.energy_iff ha).mp ?_⟩
  exact tendsto_nhds_unique (D.boosted_limit hn O) (h.energy_limit ha A.nu)

end Exhaustion

end Rest

end NullPenrose.Uniformization.FG
end
