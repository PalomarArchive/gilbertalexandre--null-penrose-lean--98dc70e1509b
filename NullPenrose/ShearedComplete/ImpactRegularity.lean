module

public import NullPenrose.Potential.Theorem12Unconditional

/-!
# A second derivative of the delay

The non-round fitting map involves shifted sources with a factor `1/L`.
The second impact derivative of the delay is dominated locally by a multiple
of `R⁻⁶`. Working in the squared impact makes the estimate valid at zero.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional

open Metric

def l3Dens (a y R : ℝ) : ℝ := 15 * f a R ^ 3 / (4 * (R ^ 6 * DY a y R ^ 7))

def L2Y (a y : ℝ) : ℝ := ∫ R in Ioi a, l3Dens a y R

lemma hasDerivAt_l2Dens {a y R : ℝ} (hR : R ≠ 0) (hQ : 0 < QY a y R) :
    HasDerivAt (fun y => l2Dens a y R) (l3Dens a y R) y := by
  have hQd : HasDerivAt (fun y => QY a y R) (-(f a R / R ^ 2)) y := by
    have hh := ((hasDerivAt_id' y).const_mul (f a R / R ^ 2)).const_sub 1
    unfold QY
    convert hh using 1
    · funext y; ring
    · ring
  have hs := hQd.sqrt hQ.ne'
  have hD : 0 < Real.sqrt (QY a y R) := Real.sqrt_pos.mpr hQ
  have hd := (((hs.pow 5).const_mul (R ^ 4)).const_mul 2)
  have hh := (hasDerivAt_const y (3 * f a R ^ 2)).div hd
    (by positivity : 2 * (R ^ 4 * Real.sqrt (QY a y R) ^ 5) ≠ 0)
  refine hh.congr_deriv ?_
  simp only [l3Dens, DY, Pi.pow_apply]
  generalize Real.sqrt (QY a y R) = t at hD ⊢
  push_cast
  field_simp
  ring

variable {a : ℝ} (ha : 0 < a)

include ha

lemma l3Dens_cont {y : ℝ} (hy : y ∈ YD a) : ContinuousOn (l3Dens a y) (Ioi a) := by
  intro R hR
  have hp := ha.trans hR
  have hn := hp.ne'
  have hD := DY_pos ha hy (Ioi_subset_half ha hR)
  have hc : ContinuousAt (fun R => DY a y R) R :=
    ContinuousAt.comp_of_eq (g := fun q : ℝ × ℝ => DY a q.1 q.2) (f := fun R => (y, R))
      (continuousAt_DY_joint hn) (continuousAt_const.prodMk continuousAt_id) rfl
  exact ((continuousAt_const.mul ((continuousAt_f a hn).pow 3)).div
    (continuousAt_const.mul ((continuousAt_id.pow 6).mul (hc.pow 7)))
    (by positivity : 4 * (R ^ 6 * DY a y R ^ 7) ≠ 0)).continuousWithinAt

lemma l3Dens_bound {y R δ : ℝ} (hδ : 0 < δ) (hR : a ≤ R) (hQ : δ ≤ QY a y R) :
    |l3Dens a y R| ≤ (15 / (4 * Real.sqrt δ ^ 7)) / R ^ 6 := by
  have hR0 := ha.trans_le hR
  have hsq : Real.sqrt δ ≤ DY a y R := Real.sqrt_le_sqrt hQ
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hf := abs_f_le_one ha (show a / 2 ≤ R by linarith)
  have hD := hsδ.trans_le hsq
  rw [l3Dens, abs_div, abs_of_pos (by positivity : 0 < 4 * (R ^ 6 * DY a y R ^ 7)),
    abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 15)]
  calc
    _ ≤ 15 * (1 : ℝ) ^ 3 / (4 * (R ^ 6 * Real.sqrt δ ^ 7)) := by gcongr
    _ = _ := by field_simp

lemma integrableOn_l2Dens {y : ℝ} (hy : y ∈ YD a) :
    IntegrableOn (l2Dens a y) (Ioi a) := by
  have hδ := qlow_pos ha hy
  refine Integrable.mono' (integrableOn_inv_pow ha (by norm_num : 2 ≤ 4)
    (3 / (2 * Real.sqrt (qlow a y) ^ 5)))
    (((continuousOn_l2Dens ha hy).mono (Ioi_subset_half ha)).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with R (hr : a < R)
  rw [Real.norm_eq_abs]
  exact abs_l2Dens_le ha hδ hr.le (QY_ge_qlow ha (by linarith))

lemma hasDerivAt_L1Y {y₀ : ℝ} (hy : y₀ ∈ YD a) : HasDerivAt (L1Y a) (L2Y a y₀) y₀ := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_qlow ha hy
  let δ := qlow a y₀ / 2
  have hδ : 0 < δ := half_pos (qlow_pos ha hy)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi a))
    (F := fun y R => l2Dens a y R) (F' := fun y R => l3Dens a y R) (x₀ := y₀)
    (bound := fun R => (15 / (4 * Real.sqrt δ ^ 7)) / R ^ 6) (ball_mem_nhds y₀ hε) ?_
    (integrableOn_l2Dens ha hy) ((l3Dens_cont ha hy).aestronglyMeasurable measurableSet_Ioi)
    ?_ (integrableOn_inv_pow ha (by norm_num) _) ?_).2
  · filter_upwards [ball_mem_nhds y₀ hε] with y hy'
    exact ((continuousOn_l2Dens ha (hball y hy').1).mono (Ioi_subset_half ha)).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with R (hr : a < R) y hy'
    rw [Real.norm_eq_abs]
    exact l3Dens_bound ha hδ hr.le ((hball y hy').2.le.trans (QY_ge_qlow ha (by linarith)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with R (hr : a < R) y hy'
    exact hasDerivAt_l2Dens (ha.trans hr).ne' (QY_pos ha (hball y hy').1 (by linarith))

lemma continuousOn_L2Y : ContinuousOn (L2Y a) (YD a) := by
  intro y₀ hy
  obtain ⟨ε, hε, hball⟩ := exists_ball_qlow ha hy
  let δ := qlow a y₀ / 2
  have hδ : 0 < δ := half_pos (qlow_pos ha hy)
  refine (continuousAt_of_dominated (μ := volume.restrict (Ioi a))
    (F := fun y R => l3Dens a y R) (bound := fun R => (15 / (4 * Real.sqrt δ ^ 7)) / R ^ 6)
    ?_ ?_ (integrableOn_inv_pow ha (by norm_num) _) ?_).continuousWithinAt
  · filter_upwards [ball_mem_nhds y₀ hε] with y hy'
    exact (l3Dens_cont ha (hball y hy').1).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ball_mem_nhds y₀ hε] with y hy'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with R (hr : a < R)
    rw [Real.norm_eq_abs]
    exact l3Dens_bound ha hδ hr.le ((hball y hy').2.le.trans (QY_ge_qlow ha (by linarith)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with R (hr : a < R)
    have hR := Ioi_subset_half ha hr
    have hD := DY_pos ha hy hR
    have hc : ContinuousAt (fun y => DY a y R) y₀ :=
      ContinuousAt.comp_of_eq (g := fun q : ℝ × ℝ => DY a q.1 q.2) (f := fun y => (y, R))
        (continuousAt_DY_joint (ha.trans hr).ne') (continuousAt_id.prodMk continuousAt_const) rfl
    exact continuousAt_const.div (continuousAt_const.mul (continuousAt_const.mul (hc.pow 7)))
      (by have := ha.trans hr; positivity)

theorem contDiffOn_LY_two : ContDiffOn ℝ 2 (LY a) (YD a) := by
  have h1 : ContDiffOn ℝ 1 (L1Y a) (YD a) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen (isOpen_YD a)]
    refine ⟨fun y hy => (hasDerivAt_L1Y ha hy).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (continuousOn_L2Y ha).congr fun _ hy => (hasDerivAt_L1Y ha hy).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen (isOpen_YD a)]
  exact ⟨fun y hy => (hasDerivAt_LY ha hy).differentiableAt.differentiableWithinAt,
    by simp, h1.congr fun _ hy => (hasDerivAt_LY ha hy).deriv⟩

end

end NullPenrose.ShearedFit
