module

public import NullPenrose.ShearedComplete.RNPicone

/-!
# The optical boundary term at a possibly extremal horizon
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


lemma pair_cont {f g : ℝ → ℂ} {D : Set ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    ContinuousOn (fun t => pair (f t) (g t)) D := by
  unfold pair
  fun_prop

namespace Beam

variable (N : Beam) {s : ℝ}

lemma F_zero : N.F 0 = 0 := N.h.horizon
lemma l_zero : N.l 0 = 0 := N.h.l_zero
lemma F_mono : MonotoneOn N.F (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) N.F_cont
    (f' := N.F₁) (fun _ hs => (N.F_diff (interior_subset hs)).hasDerivWithinAt)
  intro s hs
  rw [interior_Ici] at hs
  exact mul_nonneg (k_nonneg _ N.h.ha (N.h.gt hs).le) (N.G_pos hs.le).le

lemma ρ_cont : ContinuousOn N.ρ (Ici 0) := N.X.continuousOn_ρ
lemma weight_cont : ContinuousOn N.weight (Ici 0) :=
  N.F_cont.div (N.G_cont.pow 2) (fun _ hs => pow_ne_zero _ (N.G_pos hs).ne')

lemma dh_cont : ContinuousOn N.dh (Icc 0 N.T) :=
  (Complex.continuous_ofReal.comp_continuousOn (N.weight_cont.mono Icc_subset_Ici_self)).neg.mul N.PC_cont

lemma h₀_integral (hs : 0 ≤ s) (ht : s ≤ N.T) :
    N.h₀ s = ∫ t in (0:ℝ)..s, N.dh t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := N.dh) hs
    (N.h₀_cont.mono Icc_subset_Ici_self)
    (fun _ h => N.h₀_diff h.1 (N.X.before (h.2.trans_le ht)))
    ((N.dh_cont.mono (Icc_subset_Icc_right ht)).intervalIntegrable_of_Icc hs),N.h₀_zero,sub_zero]

lemma h₀_bound :
    ∃ C, ∀ s ∈ Icc 0 N.T, ‖N.h₀ s / (N.F s : ℂ)‖ ≤ C * s := by
  have hc : ContinuousOn (fun s => N.PC s / (N.G s : ℂ)^2) (Icc 0 N.T) :=
    N.PC_cont.div ((Complex.continuous_ofReal.comp_continuousOn
      (N.G_cont.mono Icc_subset_Ici_self)).pow 2)
      (fun _ hs => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (N.G_pos hs.1).ne'))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C,fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with h|h
  · simp [← h,N.h₀_zero]
  have hf := N.F_pos h
  have hb : ∀ x ∈ uIoc 0 s, ‖N.dh x‖ ≤ N.F s * C := by
    rw [uIoc_of_le h.le]
    intro x hx
    have he : N.dh x = -(N.F x : ℂ) * (N.PC x / (N.G x : ℂ)^2) := by
      rw [dh,weight,Complex.ofReal_div,Complex.ofReal_pow]
      ring
    rw [he,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (N.F_pos hx.1).le]
    exact mul_le_mul (N.F_mono hx.1.le h.le hx.2)
      (hC x ⟨hx.1.le,hx.2.trans hs.2⟩) (norm_nonneg _) hf.le
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [← N.h₀_integral h.le hs.2,sub_zero,abs_of_pos h] at hh
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hf.le,div_le_iff₀ hf]
  exact hh.trans_eq (by ring)


lemma h₀_div_cont : ContinuousOn (fun s => N.h₀ s / (N.F s : ℂ)) (Ici 0) := by
  intro s hs
  rcases (mem_Ici.mp hs).eq_or_lt with h|h
  · subst s
    obtain ⟨C,hC⟩ := N.h₀_bound
    unfold ContinuousWithinAt
    simp only [N.h₀_zero,zero_div]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (show Tendsto (fun t => C*t) (𝓝[≥] (0:ℝ)) (𝓝 0) by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Ici 0) (show Tendsto (fun t => C*t) (𝓝 (0:ℝ)) (𝓝 (C*0)) from tendsto_id.const_mul C)))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds N.T_pos)] with t h₁ h₂ using hC t ⟨h₁,h₂⟩
  · exact (N.h₀_cont s hs).div ((Complex.continuous_ofReal.comp_continuousOn N.F_cont) s hs)
      (Complex.ofReal_ne_zero.mpr (N.F_pos h).ne')

lemma v_div_cont : ContinuousOn (fun s => N.v s / (N.F s : ℂ)) (Ici 0) := by
  refine (N.h₀_div_cont.div N.X.continuousOn_α (fun _ hs => N.X.α_ne hs)).congr ?_
  intro s _
  exact div_right_comm _ _ _

lemma pflux_cont : ContinuousOn N.pflux (Ici 0) := by
  have hc := N.G₁_cont.div N.G_cont (fun _ hs => (N.G_pos hs).ne')
  refine (((N.G_cont.pow 2).mul
    ((N.F_cont.mul (N.X.continuousOn_P.sub (N.ρ_cont.mul hc))).add
      ((N.ρ_cont.mul N.F₁_cont).div_const 2))).mul
       (Complex.continuous_normSq.comp_continuousOn N.v_div_cont)).congr ?_
  intro s hs
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.pow_apply,Function.comp_apply,
    pflux,shift,inverseWeight,Complex.normSq_div,Complex.normSq_ofReal]
  rcases (mem_Ici.mp hs).eq_or_lt with h|h
  · simp [← h,N.F_zero]
  have hf := N.F_pos h
  have hg := N.G_pos h.le
  field_simp
  ring



def joined (s : ℝ) :=
  (N.G s : ℂ) * N.X.W s - (N.G₁ s : ℂ) * N.ρ s +
    ((starRingEnd ℂ) (N.X.α s) * (plus (N.Cm s) - N.δ) -
      (starRingEnd ℂ) (N.X.β s) * minus (N.Cm s))

lemma joined_eq (s : ℝ) :
    N.joined s = (starRingEnd ℂ) (N.X.α s) * N.PC s -
      (starRingEnd ℂ) (N.X.β s) * N.Z s := by
  rw [joined,N.PC_eq,Z,Φ,minus_add,NonzeroImpactRay.minus_sub',minus_smul,minus_smul,
    M,Dm,D3Ray.M,D3Ray.Dm,GeneralCoframeReduction.minus_ofPM,
    GeneralCoframeReduction.minus_ofPM,ρ,D3Ray.ρ,D3Ray.W,δ,Complex.ofReal_sub,
    Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self]
  ring

lemma joined_cont : ContinuousOn N.joined (Ici 0) := by
  have hg := Complex.continuous_ofReal.comp_continuousOn N.G_cont
  have hg' := Complex.continuous_ofReal.comp_continuousOn N.G₁_cont
  have hr := Complex.continuous_ofReal.comp_continuousOn N.ρ_cont
  have ha := Complex.continuous_conj.comp_continuousOn N.X.continuousOn_α
  have hb := Complex.continuous_conj.comp_continuousOn N.X.continuousOn_β
  exact ((hg.mul N.X.flux).sub (hg'.mul hr)).add
    ((ha.mul ((NonzeroImpactRay.cont_plusOf N.Cm_cont).sub continuousOn_const)).sub
      (hb.mul (NonzeroImpactRay.cont_minusOf N.Cm_cont)))

/-- The separate complex flux components may jump. Their paired expression
only uses the matched area derivative. -/
lemma cross_cont : ContinuousOn N.cross (Ici 0) := by
  refine (pair_cont N.v_cont N.joined_cont).neg.congr ?_
  intro t ht
  simp only [Pi.neg_apply,cross,pair,← N.v_eq ht,m,N.joined_eq,map_mul]
  rw [mul_sub,Complex.sub_re]
  ring_nf

lemma tune_cont : ContinuousOn N.tune (Ici 0) :=
  (continuousOn_const.mul (pair_cont continuousOn_const N.h₀_cont)).sub
    (N.l_cont.mul continuousOn_const)

lemma concomitant_cont : ContinuousOn N.concomitant (Ici 0) :=
  (N.pflux_cont.sub (continuousOn_const.mul N.cross_cont)).add N.tune_cont

lemma concomitant_zero : N.concomitant 0 = 0 := by
  simp [concomitant,pflux,inverseWeight,N.F_zero,cross,pair,N.h₀_zero,m,v,tune,N.l_zero]

end Beam

end RN


end

end NullPenrose.ShearedFit
