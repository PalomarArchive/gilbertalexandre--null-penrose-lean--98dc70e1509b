module

public import NullPenrose.ShearedComplete.RNCritical
public import NullPenrose.ShearedComplete.RNWork

/-!
# Compactified radial primitives and their far limits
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

variable {θ : Voltage} {a y r s : ℝ}

lemma reciprocal_area (ha : 0 < a) (hr : a ≤ r) {F : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (0:ℝ) 1)) :
    (∫ z in a/r..1, F z) = ∫ t in a..r, a / t^2 * F (a/t) := by
  have ht : ∀ t ∈ uIcc a r, 0 < t := fun t h =>
    ha.trans_le ((uIcc_of_le hr ▸ h : t ∈ Icc a r).1)
  have hv := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := r)
    (f := fun t => a/t) (f' := fun t => -(a/t^2)) (g := F)
    (fun t h => ((hasDerivAt_const t a).div (hasDerivAt_id' t) (ht t h).ne').congr_deriv
      (by ring))
    ((continuousOn_const.div (continuousOn_id.pow 2) fun t h => pow_ne_zero _ (ht t h).ne').neg)
    (hf.mono (by
      rintro _ ⟨t,hh,rfl⟩
      rw [uIcc_of_le hr] at hh
      exact ⟨div_nonneg ha.le (ha.trans_le hh.1).le,div_le_one_of_le₀ hh.1 (ha.trans_le hh.1).le⟩))
  rw [div_self ha.ne', intervalIntegral.integral_symm (f := F)] at hv
  rw [← neg_inj, ← hv, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [Function.comp_apply]
  ring

namespace Sub

variable (h : Sub θ a y)
include h

lemma compact_travel (hr : a ≤ r) :
    travel θ a y r = r-a + a * ∫ z in a/r..1, drag θ (y/a^2) z := by
  have hi : IntervalIntegrable (fun t => 1 / D θ a y t) MeasureTheory.volume a r :=
    (h.range.continuous_inv.mono (Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr h.range.left.le))).intervalIntegrable_of_Icc hr
  rw [reciprocal_area h.ha hr (drag_cont h.ratio_lt),← intervalIntegral.integral_const_mul,
    ← sub_eq_iff_eq_add',show r-a = ∫ _t in a..r, (1:ℝ) by simp,travel,
    ← intervalIntegral.integral_sub hi intervalIntegrable_const]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hr] at ht
  have ha := h.ha
  have ht0 := ha.trans_le ht.1
  have hz : a/t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ha.le ht0.le,div_le_one_of_le₀ ht.1 ht0.le⟩
  rw [D_eq h.range,← drag_ratio h.ratio_lt hz]
  ring

lemma compact_l (hr : a ≤ r) :
    lker θ a y r = (∫ z in a/r..1, dist θ (y/a^2) z) / a := by
  rw [reciprocal_area h.ha hr (dist_cont h.ratio_lt),← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [D_eq h.range,dist,f]
  field_simp [h.ha.ne']

end Sub

namespace Sub

variable (h : Sub θ a y)
include h

lemma compact_limit {F : ℝ → ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 F.uncurry (y/a^2,t)) :
    Tendsto (fun s => ∫ z in a/R θ a y s..1, F (y/a^2) z)
      atTop (𝓝 (∫ z in (0:ℝ)..1, F (y/a^2) z)) := by
  have hG : ContDiffAt ℝ 2 (fun u : ℝ => ∫ z in u..1, F (y/a^2) z) 0 := by
    apply smooth_primitive (f := fun _ => F (y/a^2)) contDiffAt_id contDiffAt_const
    rw [id, uIcc_of_le zero_le_one]
    intro t ht
    have hh := (hf _ ht).comp (0,t)
      (show ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (y/a^2,p.2)) (0,t) by fun_prop)
    exact hh
  exact hG.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop h.tendsto_R)

lemma tendsto_c : Tendsto (fun s => R θ a y s - s) atTop (𝓝 (c θ a y)) := by
  have hc := h.compact_limit (F := drag θ) (fun _ ht => smooth_drag h.ratio_lt ht)
  refine (tendsto_const_nhds.mul (tendsto_const_nhds.sub hc)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  have he := h.compact_travel (h.ge hs)
  rw [(h.spec hs).2] at he
  linarith

lemma tendsto_l :
    Tendsto (fun s => lker θ a y (R θ a y s)) atTop (𝓝 (Lker θ a y)) := by
  have hc := h.compact_limit (F := dist θ) (fun _ ht => smooth_dist h.ratio_lt ht)
  exact (hc.div_const a).congr' (eventually_of_mem (Ici_mem_atTop 0)
    fun _ hs => (h.compact_l (h.ge hs)).symm)

end Sub

namespace Sub

variable (h : Sub θ a y)
include h

lemma l_bounds (hr : a ≤ r) :
    0 ≤ lker θ a y r ∧ lker θ a y r ≤ Lker θ a y := by
  have hu := (h.ha.trans_le hr)
  have h₁ := div_nonneg h.ha.le hu.le
  have h₂ := div_le_one_of_le₀ hr hu.le
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ dist θ (y/a^2) t :=
    div_nonneg (factor_nonneg θ ht) (pow_nonneg (speed_pos h.ratio_lt ht).le _)
  rw [h.compact_l hr]
  refine ⟨div_nonneg (intervalIntegral.integral_nonneg h₂ fun t ht =>
    hn t ⟨h₁.trans ht.1,ht.2⟩) h.ha.le, div_le_div_of_nonneg_right ?_ h.ha.le⟩
  exact intervalIntegral.integral_mono_interval h₁ h₂ le_rfl
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hn t (Ioc_subset_Icc_self ht))
    (dist_int h.ratio_lt)

lemma l_deriv (hs : 0 ≤ s) :
    HasDerivAt (fun t => lker θ a y (R θ a y t))
      (f θ a (R θ a y s) / g θ a y (R θ a y s)^2) s := by
  let F (t : ℝ) := f θ a t / (t^2 * D θ a y t^3)
  have hc : ContinuousOn F (Ioi (20*a/21)) := by
    intro t ht
    have h₁ := h.ha
    have ht0 : t ≠ 0 := (lt_trans (by linarith : 0 < 20*a/21) ht).ne'
    have hd := (h.range.smooth_D ht.le).comp t
      (show ContDiffAt ℝ 2 (fun u => (a,y,u)) t by fun_prop)
    refine (ContinuousAt.div ?_ ((continuousAt_id.pow 2).mul (hd.continuousAt.pow 3))
      (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ (RN.D_pos h.range ht.le).ne'))).continuousWithinAt
    unfold f factor
    fun_prop (disch := assumption)
  have hr := h.above hs
  have hv : HasDerivAt (lker θ a y) (F (R θ a y s)) (R θ a y s) := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hc.mono fun t (ht : t ∈ uIcc a (R θ a y s)) =>
        lt_of_lt_of_le (lt_min h.range.left hr) ht.1).intervalIntegrable
    · exact hc.stronglyMeasurableAtFilter isOpen_Ioi _ hr
    · exact hc.continuousAt (isOpen_Ioi.mem_nhds hr)
  refine (hv.comp s (h.diff_R hs)).congr_deriv ?_
  unfold F g
  field_simp [(h.D_pos hs).ne']

end Sub

end RN


end

end NullPenrose.ShearedFit
