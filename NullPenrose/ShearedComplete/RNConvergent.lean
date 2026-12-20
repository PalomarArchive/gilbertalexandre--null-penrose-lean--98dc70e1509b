module

public import NullPenrose.ShearedComplete.RNBase

/-!
# Absolute integrability of all the affine baselines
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

variable {θ : Voltage} {a y s : ℝ}

lemma eventually_positive_int {F : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn F (Ici 0))
    (hl : Tendsto (fun s => ∫ t in (0:ℝ)..s, F t) atTop (𝓝 c))
    (hp : ∀ᶠ s in atTop, 0 ≤ F s) : IntegrableOn F (Ioi 0) := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (hp.and (eventually_gt_atTop 0))
  have hr0 := (hr _ le_rfl).2
  have htail : IntegrableOn F (Ioi r) := by
    refine integrableOn_Ioi_deriv_of_nonneg' ?_ (fun s hs => (hr s hs.le).1) hl
    intro s hs
    have hs0 := hr0.trans_le hs
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs0.le
    · exact (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi _ hs0
    exact hc.continuousAt (Ici_mem_nhds hs0)
  rw [← Ioc_union_Ioi_eq_Ioi hr0.le]
  exact ((hc.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self).union htail

lemma Sub.tidal_eventually (h : Sub θ a y) :
    ∀ᶠ s in atTop, 0 ≤ tidal θ a (R θ a y s) := by
  have hm : 0 < 3 * mass2 θ a := by
    unfold mass2
    have := h.ha
    positivity
  filter_upwards [h.tendsto_R.eventually (eventually_ge_atTop
    (8*charge θ a^2/(3*mass2 θ a))),eventually_ge_atTop 0] with s hs hs0
  have hh := (div_le_iff₀ hm).mp hs
  unfold tidal
  have hp := h.pos hs0
  field_simp
  linarith

lemma Sub.integrableK (h : Sub θ a y) (u : ℝ) :
    IntegrableOn (shiftedK θ a y u) (Ioi 0) := by
  refine eventually_positive_int (h.shiftK_cont u) (h.tends_shiftK u) ?_
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-u)] with s hs hu
  exact mul_nonneg (k_nonneg θ h.ha (h.ge hs)) (by linarith)

lemma Sub.integrableY (h : Sub θ a y) (u : ℝ) :
    IntegrableOn (shiftedY θ a y u) (Ioi 0) := by
  refine eventually_positive_int (h.shiftY_cont u) (h.tends_shiftY u) ?_
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-u),h.tidal_eventually] with s hs hu ht
  have hk : 0 ≤ kY θ a y s := k_nonneg θ h.ha (h.ge hs)
  have hg := h.g_pos hs
  have hl := (h.l_bounds_s hs).1
  have hy := h.hy
  unfold shiftedY KY hY
  exact mul_nonneg (by positivity) (by linarith)

lemma Sub.integrable_dk (h : Sub θ a y) {d : ℝ} (hd : d^2 = y) (hd0 : 0 ≤ d) :
    IntegrableOn (fun s => d * kY θ a y s) (Ioi 0) := by
  refine eventually_positive_int (continuousOn_const.mul h.k_cont) (h.tends_dk hd) ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact mul_nonneg hd0 (k_nonneg θ h.ha (h.ge hs))

def driftY (θ : Voltage) (a y u s : ℝ) := 2 * lamY θ a y s * gY θ a y s * (s+u)

lemma Sub.drift_cont (h : Sub θ a y) (u : ℝ) :
    ContinuousOn (driftY θ a y u) (Ici 0) := by
  intro s hs
  have hr := (h.diff_R hs).continuousAt
  have hg := (h.g_diff hs).continuousAt
  have hp := h.pos hs
  refine ContinuousAt.continuousWithinAt ?_
  unfold driftY lamY tidal
  fun_prop (disch := positivity)

lemma Sub.integrable_driftY (h : Sub θ a y) (u : ℝ) :
    IntegrableOn (driftY θ a y u) (Ioi 0) := by
  refine eventually_positive_int (h.drift_cont u) (h.tends_ux u) ?_
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-u),h.tidal_eventually] with s hs hu ht
  have hg := h.g_pos hs
  have hy := h.hy
  unfold driftY lamY
  exact mul_nonneg (by positivity) (by linarith)

end RN


end

end NullPenrose.ShearedFit
