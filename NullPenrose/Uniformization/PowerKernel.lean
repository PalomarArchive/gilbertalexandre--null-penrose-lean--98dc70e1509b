module

public import NullPenrose.Uniformization.HolderExponent
public import NullPenrose.Uniformization.SchauderHalf

/-!
# The first derivative of the spherical Green operator for Hölder data

The estimate is uniform on compact subsets away from the origin. The
centered kernel and the mean term are treated separately, so the only
integral singularity left has order `a-2` on a two-dimensional sphere.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Power

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereGreenOperator NullPenrose.Potential.Schauder

variable {a : Exponent} {f : SF} {H : ℝ}

/-- A scalar constant controlling all the regularized and unregularized
kernel derivatives on the sphere. -/
def size := 10 + 4 * cutM

lemma size_pos : 0 < size := by unfold size; linarith [cutM_pos]

lemma center_estimate (hf : HolderPower a f H) (hH : 0 ≤ H)
    {x y : Sph} {D : Fit.E3 →L[ℝ] Fit.E3}
    (hD : 0 < ‖(x:Fit.E3) - y‖ → ‖D‖ ≤ size / ‖(x:Fit.E3) - y‖ ^ 2) :
    ‖(f y - f x) • D‖ ≤ size * H * (‖(y:Fit.E3) - x‖ ^ a.val / ‖(y:Fit.E3) - x‖ ^ 2) := by
  have hs := size_pos
  rcases (norm_nonneg ((y:Fit.E3) - x)).eq_or_lt with h | h
  · have hy := sph_eq_of_norm_sub h.symm
    rw [norm_smul, hy]
    simp
  rw [norm_sub_rev (x:Fit.E3) y] at hD
  rw [norm_smul]
  exact (mul_le_mul (hf y x) (hD h) (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma dk_bound {x y : Sph} (h : 0 < ‖(x:Fit.E3) - y‖) :
    ‖DK x y‖ ≤ size / ‖(x:Fit.E3) - y‖ ^ 2 := by
  refine (norm_DK_le h).trans ?_
  unfold size
  field_simp
  nlinarith [cutM_pos, norm_sub_le_two x y]

lemma dkc_bound {d : ℝ} (hd : 0 < d) {x y : Sph} (h : 0 < ‖(x:Fit.E3) - y‖) :
    ‖DKc d x y‖ ≤ size / ‖(x:Fit.E3) - y‖ ^ 2 := by
  refine (norm_DKc_le_inv hd h).trans ?_
  unfold size
  field_simp
  nlinarith [norm_sub_le_two x y]

variable (hf : HolderPower a f H) (hH : 0 ≤ H)
include hf hH

lemma int_center (x : Sph) : Integrable (fun y : Sph => (f y - f x) • DK x y) skyMeasure := by
  obtain ⟨hi, _⟩ := cap a x (R := 2) (by norm_num)
  refine (hi.const_mul (size * H)).mono'
    ((f.continuous.sub continuous_const).aestronglyMeasurable.smul (aestronglyMeasurable_DK x))
    (Eventually.of_forall fun y => ?_)
  rw [indicator_of_mem (show ‖(y:Fit.E3) - x‖ ∈ Iic 2 from norm_sub_le_two y x)]
  exact center_estimate hf hH dk_bound

lemma centered {d : ℝ} (hd : 0 < d) (x : Sph) :
    ‖∫ y, (f y - f x) • DKc d x y ∂skyMeasure‖ ≤
      size * H * ((2 : ℝ) ^ a.val / (2 * a.val)) := by
  obtain ⟨hi, hb⟩ := cap a x (R := 2) (by norm_num)
  refine (norm_integral_le_of_norm_le (hi.const_mul (size * H))
    (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [indicator_of_mem (show ‖(y:Fit.E3) - x‖ ∈ Iic 2 from norm_sub_le_two y x)]
    exact center_estimate hf hH (dkc_bound hd)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (mul_nonneg size_pos.le hH)

lemma error {d : ℝ} (hd : 0 < d) (x : Sph) :
    ‖(∫ y, (f y - f x) • DKc d x y ∂skyMeasure) - Lg f x‖ ≤
      2 * size * H * (d ^ a.val / (2 * a.val)) := by
  have hi : Integrable (fun y : Sph => (f y - f x) • DKc d x y) skyMeasure :=
    integrable_of_cont ((f.continuous.sub continuous_const).smul (continuous_DKc_right hd x))
  rw [Lg, ← integral_sub hi (int_center hf hH x)]
  obtain ⟨hint, hbound⟩ := cap a x hd.le
  refine (norm_integral_le_of_norm_le (hint.const_mul (2 * size * H))
    (Eventually.of_forall fun y => ?_)).trans ?_
  · rcases le_or_gt ‖(y:Fit.E3) - x‖ d with h | h
    · rw [indicator_of_mem (show ‖(y:Fit.E3) - x‖ ∈ Iic d from h)]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (center_estimate hf hH (dkc_bound hd))
        (center_estimate hf hH dk_bound)).trans_eq ?_
      ring
    · rw [indicator_of_notMem (show ‖(y:Fit.E3) - x‖ ∉ Iic d from h.not_ge),
        DKc_eq_DK hd (by rwa [norm_sub_rev]), sub_self, norm_zero, mul_zero]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hbound (by have := size_pos; positivity)

/-- Derivative estimate with explicit exponent dependence. -/
theorem derivative_error {d : ℝ} (hd : 0 < d) {x : Fit.E3} (hx : x ≠ 0) :
    ‖DphiC d f x - greenE' f x‖ ≤
      (2 * size * H * (d ^ a.val / (2 * a.val)) + ‖f‖ * (d ^ 2 / 4)) * ‖fderiv ℝ nrmE x‖ := by
  let z := radE x
  have hz : nrmE x = (z : Fit.E3) := (radE_coe hx).symm
  have hon := integral_DKc_one_comp hd hx
  rw [hz] at hon
  have h₁ : Integrable (fun y : Sph => (f y - f z) • DKc d z y) skyMeasure :=
    integrable_of_cont ((f.continuous.sub continuous_const).smul (continuous_DKc_right hd z))
  have h₂ : Integrable (fun y : Sph => (1:SF) y • DKc d z y) skyMeasure :=
    integrable_of_cont ((1 : SF).continuous.smul (continuous_DKc_right hd z))
  have he : (∫ y, f y • DKc d z y ∂skyMeasure) =
      (∫ y, (f y - f z) • DKc d z y ∂skyMeasure) +
        f z • ∫ y, (1:SF) y • DKc d z y ∂skyMeasure := by
    have h₂' : Integrable (fun y => f z • ((1:SF) y • DKc d z y)) skyMeasure := h₂.smul (f z)
    rw [← integral_smul, ← integral_add h₁ h₂']
    apply integral_congr_ae
    filter_upwards with y
    simp
    module
  rw [DphiC, hz, he, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, hon,
    greenE', add_sub_right_comm, ← ContinuousLinearMap.sub_comp, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (error hf hH hd z) (norm_nonneg _))
  · rw [norm_smul, norm_smul, mul_assoc ‖f‖, Real.norm_eq_abs (aC d)]
    exact mul_le_mul (f.norm_coe_le_norm _) (mul_le_mul_of_nonneg_right
      (abs_aC_le hd) (norm_nonneg _)) (by positivity) (norm_nonneg _)

/-- The regularized derivatives converge locally uniformly on punctured space. -/
lemma derivative_local {ι : Type*} {l : Filter ι} {d : ι → ℝ}
    (hp : ∀ i, 0 < d i) (ht : Tendsto d l (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun i => DphiC (d i) f) (greenE' f) l {x | x ≠ 0} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ne_zero]
  intro K hK hc
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuousOn (continuousOn_fderiv_nrmE.mono hK)
  have ha := exponent_pos a
  have hs := size_pos
  have hlim : Tendsto (fun i => (2 * size * H * (d i ^ a.val / (2 * a.val)) +
      ‖f‖ * (d i ^ 2 / 4)) * B) l (𝓝 0) := by
    have h := (Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp ht
    have he := ((((h.div_const (2 * a.val)).const_mul (2 * size * H)).add
      (((ht.pow 2).div_const 4).const_mul ‖f‖)).mul_const B)
    simpa [Function.comp_def, Real.zero_rpow ha.ne'] using he
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with i hi x hx
  rw [dist_comm, dist_eq_norm]
  have hi' := derivative_error hf hH (hp i) (hK hx)
  exact hi'.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb x hx)
    (by have := hp i; positivity)) hi)

theorem derivative :
    (∀ x : Fit.E3, x ≠ 0 → HasFDerivAt (greenE f) (greenE' f x) x) ∧
      ContinuousOn (greenE' f) {x : Fit.E3 | x ≠ 0} := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hp : ∀ n, 0 < d n := fun n => by unfold d; positivity
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := derivative_local hf hH hp ht
  refine ⟨fun x hx => hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_ne_zero h
    (fun n y hy => (hasFDerivAt_greenC (hp n) f (nrmE y)).comp y
      (hasFDerivAt_nrmE hy)) ?_ hx, ?_⟩
  · intro y hy
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_phiC_sub_le (hp n) f hy) ?_
    simpa using (((ht.const_mul 2).add ((ht.pow 2).div_const 4)).const_mul ‖f‖)
  · exact h.continuousOn (Frequently.of_forall fun n =>
      ((continuous_integral_DKc (hp n) f).comp_continuousOn
        contDiffOn_nrmE.continuousOn).clm_comp continuousOn_fderiv_nrmE)

theorem smooth : ContDiffOn ℝ 1 (greenE f) {x | x ≠ 0} := by
  obtain ⟨hd, hc⟩ := derivative hf hH
  rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ne_zero]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
    fun h0 => absurd h0 (by simp), ?_⟩
  rw [contDiffOn_zero]
  exact hc.congr fun x hx => (hd x hx).fderiv

end

end NullPenrose.Uniformization.Power
