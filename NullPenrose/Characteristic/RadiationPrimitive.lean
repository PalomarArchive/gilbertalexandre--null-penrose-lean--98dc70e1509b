module

public import NullPenrose.Characteristic.RadiationPotential

/-!
# Integration by parts at the infinite end

The angular flux divergence is O(1/s). Integrating the weaker bound
O(1/√s) avoids a logarithmic primitive and still gives both absolute
convergence and a vanishing terminal contribution.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential.Unconditional
open Polar FiniteInequality

namespace RN

open NullPenrose.ShearedSkyTransport (divZS)

namespace Tail

lemma sqrt_time (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun t => √(1+t)) (1/(2*√(1+s))) s :=
  ((hasDerivAt_id' s).const_add 1).sqrt (show 1+s ≠ 0 by positivity)

lemma sqrt_infinite : Tendsto (fun s : ℝ => √(1+s)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)

lemma above_one {s : ℝ} (hs : 0 ≤ s) : √(1+s) ≤ 1+s := by
  have hu := (Real.one_le_sqrt (x := 1+s)).mpr (by linarith)
  nlinarith [Real.sq_sqrt (show 0 ≤ 1+s by positivity)]

lemma three_halves {C : ℝ} (hC : 0 ≤ C) :
    IntegrableOn (fun t : ℝ => C/((1+t)*√(1+t))) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (g := fun s => (-2*C)/√(1+s)) (l := 0) ?_ ?_
    (tendsto_const_nhds.div_atTop sqrt_infinite)
  · intro s hs
    have ht : 0 < 1+s := add_pos_of_pos_of_nonneg one_pos hs
    have hr := Real.sqrt_pos.mpr ht
    refine ((hasDerivAt_const s (-2*C)).div (sqrt_time s hs) hr.ne').congr_deriv ?_
    rw [Real.sq_sqrt ht.le]
    field_simp
    ring
  · intro s hs
    have hp : 0 < s := hs
    positivity

variable {f g : ℝ → ℝ} {C : ℝ}

lemma growth_le (hc : ContinuousOn f (Ici 0))
    (hd : ∀ s, 0 < s → HasDerivAt f (g s) s)
    (hC : 0 ≤ C) (hg : ∀ s, 0 < s → g s ≤ C/(1+s))
    {s : ℝ} (hs : 0 ≤ s) :
    f s ≤ (|f 0|+2*C)*√(1+s) := by
  have hm : MonotoneOn (fun s => 2*C*√(1+s)-f s) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t =>
      2*C*(1/(2*√(1+t))) - g t) (convex_Ici _) (ContinuousOn.sub (by fun_prop) hc) ?_ ?_
    · rw [interior_Ici]
      exact fun t ht => (((sqrt_time t (le_of_lt ht)).const_mul (2*C)).sub (hd t ht)).hasDerivWithinAt
    rw [interior_Ici]
    intro t ht
    rw [sub_nonneg]
    have hp : 0 < t := ht
    refine (hg t ht).trans ?_
    calc
      _ ≤ C / √(1+t) := div_le_div_of_nonneg_left hC (by positivity) (above_one hp.le)
      _ = _ := by ring
  have he := hm (mem_Ici.mpr le_rfl) hs hs
  simp only [add_zero,Real.sqrt_one,mul_one] at he
  have hu := (Real.one_le_sqrt (x := 1+s)).mpr (by linarith)
  nlinarith [le_abs_self (f 0),abs_nonneg (f 0)]

lemma primitive_growth (hc : ContinuousOn f (Ici 0))
    (hd : ∀ s, 0 < s → HasDerivAt f (g s) s)
    (hC : 0 ≤ C) (hg : ∀ s, 0 < s → |g s| ≤ C/(1+s))
    {s : ℝ} (hs : 0 ≤ s) :
    |f s| ≤ (|f 0|+2*C)*√(1+s) := by
  rw [abs_le]
  refine ⟨?_,growth_le hc hd hC (fun t ht => (le_abs_self _).trans (hg t ht)) hs⟩
  have he := growth_le (f := fun t => -f t) (g := fun t => -g t) hc.neg
    (fun t ht => (hd t ht).neg) hC (fun t ht => (neg_le_abs _).trans (hg t ht)) hs
  rw [abs_neg] at he
  linarith

lemma primitive_integral {θ : Voltage} (Z : Test θ) (ω : Angle)
    (hc : ContinuousOn f (Ici 0)) (hv : ContinuousOn g (Ici 0))
    (hd : ∀ s, 0 < s → HasDerivAt f (g s) s)
    (hC : 0 ≤ C) (hg : ∀ s, 0 < s → |g s| ≤ C/(1+s)) :
    IntegrableOn (fun t => Z.φ₁ t (sky ω) * f t + Z.φ t (sky ω) * g t) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), Z.φ₁ t (sky ω) * f t + Z.φ t (sky ω) * g t) = θ.val * f 0 := by
  obtain ⟨B,hB,hb⟩ := Z.potential_decay
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  have ha := Z.ha
  let K := |f 0|+2*C
  have hk : 0 ≤ K := by unfold K; positivity
  have hf (s : ℝ) (hs : 0 ≤ s) : |f s| ≤ K*√(1+s) := primitive_growth hc hd hC hg hs
  have hφ : ContinuousOn (fun t => Z.φ t (sky ω)) (Ici 0) :=
    fun _ ht => (Z.φ_deriv ht hx).continuousAt.continuousWithinAt
  have hw := Maxwell.voltage_weight Z
  have hι : Ioi (0:ℝ) ⊆ Ici 0 := Ioi_subset_Ici_self
  have hi : IntegrableOn (fun t => Z.φ₁ t (sky ω) * f t + Z.φ t (sky ω) * g t) (Ioi 0) := by
    apply Integrable.add
    · refine (three_halves (C := B^2/Z.a*K) (by positivity)).mono'
        (((hw.cont ω).mul hc).mono hι |>.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      rw [Real.norm_eq_abs,abs_mul]
      refine (mul_le_mul (hb ω t ht'.le).2.2 (hf t ht'.le) (abs_nonneg _) (by positivity)).trans ?_
      apply le_of_eq
      field_simp
      rw [Real.sq_sqrt (show 0 ≤ 1+t by positivity)]
      ring
    · refine (quadratic (B*C)).mono'
        (((hφ.mul hv).mono hι).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      rw [Real.norm_eq_abs,abs_mul]
      refine (mul_le_mul (hb ω t ht'.le).1 (hg t ht') (abs_nonneg _) (by positivity)).trans ?_
      exact (show B/(1+t)*(C/(1+t)) = B*C/(1+t)^2 by rw [div_mul_div_comm,_root_.sq]).le

  have hz : Tendsto (fun t => Z.φ t (sky ω) * f t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      ((tendsto_const_nhds (x := B*K)).div_atTop sqrt_infinite)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul (hb ω t ht).1 (hf t ht) (abs_nonneg _) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt (show 0 ≤ 1+t by positivity)]
    ring
  have h₀ : Z.φ 0 (sky ω) = -θ.val := by
    simpa only [Maxwell.potential,max_self] using hw.start _ (Z.domain ω).lt
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t => Z.φ t (sky ω) * f t)
    ((hφ.mul hc) 0 (by simp))
    (fun t ht => (Z.φ_deriv (le_of_lt ht) hx).mul (hd t ht)) hi hz,h₀]
  ring

end Tail

end RN

end

end NullPenrose.ShearedFit
