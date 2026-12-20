module

public import NullPenrose.Uniformization.BondiJacobiBasis

/-!
# Inverse radius quadratures for the subcritical electrovac generators

The impact variable is squared. The compact integrals give the
backwards angle divided by impact, its longitudinal sensitivity, and
the shift in retarded time. The formulas are regular at the horizon
and at zero impact.

-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Function

variable {θ : Voltage} {a y r s : ℝ}

def lens (f : ℝ → ℝ → ℝ) (a y r : ℝ) := (∫ z in (0:ℝ)..a/r, f (y/a^2) z) / a

def osc (θ : Voltage) (ρ z : ℝ) := 1 / speed θ ρ z
def stretch (θ : Voltage) (ρ z : ℝ) := 1 / speed θ ρ z ^ 3
def lag (θ : Voltage) (ρ z : ℝ) := 1 / (speed θ ρ z * (1 + speed θ ρ z))

def arc (θ : Voltage) := lens (osc θ)
def sensitivity (θ : Voltage) := lens (stretch θ)
def retard (θ : Voltage) (a y r : ℝ) := y * lens (lag θ) a y r

def Regular (f : ℝ → ℝ → ℝ) (ρ : ℝ) :=
  ∀ z ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f.uncurry (ρ,z)

variable {f : ℝ → ℝ → ℝ} (h : Sub θ a y)

include h

lemma compact (hr : a ≤ r) : a/r ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg h.ha.le (h.ha.trans_le hr).le,div_le_one_of_le₀ hr (h.ha.trans_le hr).le⟩

lemma regular_osc : Regular (osc θ) (y/a^2) :=
  fun _ hz => contDiffAt_const.div (smooth_speed h.ratio_lt hz)
    (speed_pos h.ratio_lt hz).ne'

lemma regular_stretch : Regular (stretch θ) (y/a^2) :=
  fun _ hz => contDiffAt_const.div ((smooth_speed h.ratio_lt hz).pow 3)
    (pow_ne_zero _ (speed_pos h.ratio_lt hz).ne')

lemma regular_lag : Regular (lag θ) (y/a^2) := by
  intro z hz
  have hp := speed_pos h.ratio_lt hz
  have hs := smooth_speed h.ratio_lt hz
  exact contDiffAt_const.div (hs.mul (contDiffAt_const.add hs))
    (mul_ne_zero hp.ne' (add_pos one_pos hp).ne')

lemma lens_smooth (hf : Regular f (y/a^2)) (hr : a ≤ r) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => lens f a p.1 p.2) (y,r) := by
  apply ContDiffAt.div _ contDiffAt_const h.ha.ne'
  refine smooth_primitive (f := fun p : ℝ × ℝ => f (p.1/a^2)) contDiffAt_const
    (contDiffAt_const.div contDiffAt_snd (h.ha.trans_le hr).ne') ?_
  have hm := compact h hr
  rw [uIcc_of_le hm.1]
  intro z hz
  exact (hf z ⟨hz.1,hz.2.trans hm.2⟩).comp ((y,r),z)
    ((contDiffAt_fst.fst.div_const _).prodMk contDiffAt_snd)

omit h in
lemma at_upper (hf : Regular f (y/a^2)) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun v => ∫ t in (0:ℝ)..v, f (y/a^2) t) (f (y/a^2) u) u := by
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 2 (f (y/a^2)) t :=
    (hf t ht).comp t (contDiffAt_const.prodMk contDiffAt_id)
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hc u hu).continuousAt
  · exact (show ContinuousOn (f (y/a^2)) (Icc 0 u) from fun _ ht =>
      (hc _ ⟨ht.1,ht.2.trans hu.2⟩).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hu.1
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp ((hc u hu).eventually (by norm_num))
  exact ContinuousAt.stronglyMeasurableAtFilter ho (fun t ht =>
    (show ContDiffAt ℝ 2 (f (y/a^2)) t from hV ht).continuousAt) u hv

lemma lens_diff (hf : Regular f (y/a^2)) (hr : a ≤ r) :
    HasDerivAt (lens f a y) (- f (y/a^2) (a/r) / r^2) r := by
  have hr' := h.ha.trans_le hr
  refine (((at_upper hf (compact h hr)).comp r
    ((hasDerivAt_const r a).div (hasDerivAt_id' r) hr'.ne')).div_const a).congr_deriv ?_
  field_simp [h.ha.ne']
  ring

lemma lens_limit (hf : Regular f (y/a^2)) :
    Tendsto (fun t : ℝ => t * lens f a y t) atTop (𝓝 (f (y/a^2) 0)) := by
  have h₀ := hasDerivAt_iff_tendsto_slope_zero.mp (at_upper hf
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩))
  have ha : Tendsto (fun t : ℝ => a/t) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (div_pos h.ha ht).ne'
  refine (h₀.comp ha).congr' (Eventually.of_forall fun t => ?_)
  simp [lens,div_eq_mul_inv,mul_assoc,mul_comm]

lemma arc_smooth (hr : a ≤ r) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => arc θ a p.1 p.2) (y,r) :=
  lens_smooth h (regular_osc h) hr

lemma sensitivity_smooth (hr : a ≤ r) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => sensitivity θ a p.1 p.2) (y,r) :=
  lens_smooth h (regular_stretch h) hr

lemma retard_smooth (hr : a ≤ r) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => retard θ a p.1 p.2) (y,r) :=
  contDiffAt_fst.mul (lens_smooth h (regular_lag h) hr)

lemma arc_limit : Tendsto (fun t : ℝ => t * arc θ a y t) atTop (𝓝 1) := by
  simpa [osc,speed,barrier] using! lens_limit h (regular_osc h)

lemma sensitivity_limit :
    Tendsto (fun t : ℝ => t * sensitivity θ a y t) atTop (𝓝 1) := by
  simpa [stretch,speed,barrier] using! lens_limit h (regular_stretch h)

lemma arc_zero : Tendsto (arc θ a y) atTop (𝓝 0) := by
  refine ((arc_limit h).div_atTop tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [ht.ne']

lemma retard_zero : Tendsto (retard θ a y) atTop (𝓝 0) := by
  have hh := (((lens_limit h (regular_lag h)).div_atTop tendsto_id).const_mul y)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [ht.ne',retard]

lemma arc_r (hr : a ≤ r) :
    HasDerivAt (arc θ a y) (-1 / (r^2 * D θ a y r)) r := by
  refine (lens_diff h (regular_osc h) hr).congr_deriv ?_
  rw [osc,← D_eq h.range]
  ring

lemma arc_ray (hs : 0 ≤ s) :
    HasDerivAt (fun t => arc θ a y (R θ a y t)) (-1 / R θ a y s^2) s := by
  refine ((arc_r h (h.ge hs)).comp s (h.diff_R hs)).congr_deriv ?_
  field_simp [(h.D_pos hs).ne']

lemma sensitivity_ray (hs : 0 ≤ s) :
    HasDerivAt (fun t => sensitivity θ a y (R θ a y t))
      (-1 / gY θ a y s^2) s := by
  refine ((lens_diff h (regular_stretch h) (h.ge hs)).comp s (h.diff_R hs)).congr_deriv ?_
  rw [stretch,← D_eq h.range,gY,g]
  field_simp [(h.D_pos hs).ne']

lemma retard_ray (hs : 0 ≤ s) :
    let r := R θ a y s
    HasDerivAt (fun t => retard θ a y (R θ a y t))
      (-y / (r^2 * (1 + D θ a y r))) s := by
  refine (((lens_diff h (regular_lag h) (h.ge hs)).comp s
    (h.diff_R hs)).const_mul y).congr_deriv ?_
  rw [lag,← D_eq h.range]
  field_simp [(h.D_pos hs).ne']

end Exterior

end NullPenrose.ShearedFit.RN
