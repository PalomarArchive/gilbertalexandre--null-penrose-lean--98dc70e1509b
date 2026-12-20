module

public import NullPenrose.Uniformization.CZEnergy
public import NullPenrose.Uniformization.PowerKernel

/-!
# Singular kernel of the rotational commutator

When the input vanishes at a sky point, no subtraction remains in
the derivative formula. Its kernel has oscillation bounded by chord
displacement times the inverse cube of the distance. We also record
the change in the pole of the undifferentiated field, used for the
Sobolev embedding.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Calderon

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder

variable {x z y : Sph}

lemma separated (h : 2 * dist x z < dist y x) :
    0 < ‖(y:Fit.E3) - x‖ ∧ ‖(y:Fit.E3) - x‖ / 2 < ‖(y:Fit.E3) - z‖ := by
  rw [← chord, ← chord]
  constructor
  · linarith [dist_nonneg (x := x) (y := z)]
  · linarith [dist_triangle y z x, dist_comm z x]

/-- Changing the observation point. -/
lemma green_change (h : 2 * dist x z < dist y x) :
    ‖gK x y - gK z y‖ ≤ 8 * dist x z / dist y x ^ 2 := by
  obtain ⟨hr, hr'⟩ := separated h
  have hx : (x:Fit.E3) ≠ y := (sub_ne_zero.mp (norm_pos_iff.mp hr)).symm
  have hz : (z:Fit.E3) ≠ y :=
    (sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hr).trans hr'))).symm
  refine (norm_gK_sub_le x z y hx hz).trans ?_
  rw [chord, chord, norm_sub_rev (x:Fit.E3) y, norm_sub_rev (z:Fit.E3) y]
  have h₂ := norm_sub_le_two y x
  calc
    _ ≤ 2 * ‖(x:Fit.E3) - z‖ / (‖(y:Fit.E3) - x‖ * (‖(y:Fit.E3) - x‖ / 2)) +
        ‖(x:Fit.E3) - z‖ := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h₂ 2)
        (norm_nonneg ((x:Fit.E3) - z))]

/-- Changing the pole. -/
lemma green_pole (h : 2 * dist x z < dist y x) :
    ‖gK y x - gK y z‖ ≤ 4 * dist x z / dist y x ^ 2 := by
  obtain ⟨hr, hr'⟩ := separated h
  have hx := norm_pos_iff.mp hr
  have hz := norm_pos_iff.mp ((half_pos hr).trans hr')
  rw [gK_eq y x (sub_ne_zero.mp hx), gK_eq y z (sub_ne_zero.mp hz),
    sub_sub_sub_cancel_right, div_eq_mul_inv, div_eq_mul_inv (2:ℝ), mul_smul, mul_smul,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    norm_inv_sub_inv hx hz, sub_sub_sub_cancel_left, norm_sub_rev (z:Fit.E3) x, chord, chord]
  calc
    _ ≤ 2 * (‖(x:Fit.E3) - z‖ / (‖(y:Fit.E3) - x‖ * (‖(y:Fit.E3) - x‖ / 2))) := by gcongr
    _ = _ := by field_simp; ring

def kernel (i : Fin 3) (x y : Sph) : Fit.E3 :=
  DK x y (Om i x) - Om i (gK x y)

def kernelCost : ℝ := 2 * Power.size + 52

lemma kernelCost_pos : 0 < kernelCost := by unfold kernelCost; linarith [Power.size_pos]

theorem kernel_far (i : Fin 3) (h : 2 * dist x z < dist y x) :
    ‖kernel i x y - kernel i z y‖ * dist y x ^ 3 ≤ kernelCost * dist x z := by
  have he : kernel i x y - kernel i z y =
      DK x y (Om i ((x:Fit.E3) - z)) + (DK x y - DK z y) (Om i z) -
      Om i (gK x y - gK z y) := by
    simp only [kernel, map_sub, sub_apply]
    abel
  have hd : 0 < dist y x := lt_of_le_of_lt (by positivity) h
  have hD : ‖DK x y‖ ≤ Power.size / dist y x ^ 2 := by
    rw [chord, norm_sub_rev]
    exact Power.dk_bound (by rw [norm_sub_rev, ← chord]; exact hd)
  have ha : ‖DK x y - DK z y‖ ≤ 36 * dist x z / dist y x ^ 3 := by
    simp only [chord] at h ⊢
    exact DK_diff_far h
  rw [he]
  refine (mul_le_mul_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (((DK x y).le_opNorm _).trans
        (mul_le_mul hD ((om_norm _ _).trans_eq (chord x z).symm) (norm_nonneg _)
          ((norm_nonneg _).trans hD)))
        (((DK x y - DK z y).le_opNorm _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (om_unit_le i z)).trans ha))))
      ((om_norm i _).trans (green_change h)))) (by positivity)).trans ?_
  unfold kernelCost
  have hs := Power.size_pos
  have h₂ := diameter y x
  have h₃ := dist_nonneg (x := x) (y := z)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hs.le h₃)]

lemma om_radial (i : Fin 3) (x : Sph) :
    fderiv ℝ nrmE (x:Fit.E3) (Om i x) = Om i x := by
  have h : inner ℝ (x:Fit.E3) (Om i x) = 0 := by
    rw [real_inner_comm, ← dotE_eq_inner]
    exact axis_perp i (pt x)
  rw [fderiv_nrmE_sph, sub_apply, ContinuousLinearMap.id_apply, rk1_apply, h,
    zero_smul, sub_zero]

lemma trace_holder {F : V3 → ℝ} (hF : ContDiff ℝ 1 F) :
    ∃ H, 0 ≤ H ∧ HolderHalf (trace F hF.continuous) H :=
  exists_holderHalf_traceE (hF.comp ofLpL.contDiff)

/-- Kernel formula off the support, with absolute integrability. -/
theorem rise_integral (i : Fin 3) {F : V3 → ℝ} (hF : ContDiff ℝ 1 F) (hx : F (pt x) = 0) :
    Integrable (fun y => F (pt y) • kernel i x y) skyMeasure ∧
      ∫ y, F (pt y) • kernel i x y ∂skyMeasure = rise i hF x := by
  let f := trace F hF.continuous
  have hz : f x = 0 := hx
  obtain ⟨H, hH, hf⟩ := trace_holder hF
  have hd : Integrable (fun y => f y • DK x y) skyMeasure := by
    simpa only [hz, sub_zero] using integrable_Lg (f := f) hf hH x
  have hg : Integrable (fun y => f y • gK x y) skyMeasure :=
    (integrable_gK x).bdd_smul ‖f‖ f.continuous.aestronglyMeasurable
      (.of_forall f.norm_coe_le_norm)
  have h₁ : Integrable (fun y => (f y • DK x y : Fit.E3 →L[ℝ] Fit.E3) (Om i x)) skyMeasure :=
    (ContinuousLinearMap.apply ℝ Fit.E3 (Om i x)).integrable_comp hd
  have h₂ := (Om i).integrable_comp hg
  have he (y : Sph) : F (pt y) • kernel i x y =
      (f y • DK x y : Fit.E3 →L[ℝ] Fit.E3) (Om i x) - Om i (f y • gK x y) := by
    rw [kernel, smul_sub, smul_apply, map_smul]
    rfl
  simp only [he]
  refine ⟨h₁.sub h₂, ?_⟩
  rw [integral_sub h₁ h₂, ← ContinuousLinearMap.integral_apply hd, (Om i).integral_comp_comm hg]
  have h := rise_eq i hF x
  rw [(hasFDerivAt_greenE (f := f) hf hH (sph_ne_zero x)).1.fderiv, greenE',
    ContinuousLinearMap.comp_apply, om_radial, radE_sph, Lg, greenOp_apply] at h
  simp only [hz, sub_zero] at h
  exact sub_eq_of_eq_add' h

variable {f : Sph → ℝ} {b r : ℝ} {F : V3 → ℝ}

theorem rise_far (i : Fin 3) (hF : ContDiff ℝ 1 F) (hf : Continuous f) (hf₀ : ∀ y, 0 ≤ f y)
    (hgood : Good x f b) (hb : 0 < b) (hF₀ : ∀ y, dist y x < r → F (pt y) = 0)
    (hFb : ∀ y, |F (pt y)| ≤ f y) (hz : 2 * dist x z < r) :
    ‖rise i hF x - rise i hF z‖ ≤ 2 * (kernelCost * dist x z) * b / r := by
  have hr : 0 < r := lt_of_le_of_lt (by positivity) hz
  obtain ⟨hi, hx⟩ := rise_integral i hF (hF₀ x (by simpa))
  obtain ⟨hj, hz'⟩ := rise_integral i hF (hF₀ z (by
    rw [dist_comm]
    linarith [dist_nonneg (x := x) (y := z)]))
  rw [← hx, ← hz', ← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans
    (hgood.off_cap hf hf₀ hb hr (mul_nonneg kernelCost_pos.le dist_nonneg)
      (hi.sub hj).norm (fun y => norm_nonneg _) ?_ ?_)
  · intro y hy
    simp only [hF₀ y hy, zero_smul, sub_zero, norm_zero]
  · intro y hy
    simp only [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    rw [← mul_assoc kernelCost, mul_comm (kernelCost * _)]
    exact mul_le_mul (hFb y) (kernel_far i (hz.trans_le hy)) (by positivity) (hf₀ y)

/-- The far contribution oscillates by a controlled multiple of the
centered input mean on the fourfold cap. -/
theorem rise_oscillation (i : Fin 3) (hF : ContDiff ℝ 1 F) (hf : Continuous f) (hf₀ : ∀ y, 0 ≤ f y)
    (hgood : Good x f b) (hb : 0 < b) (hr : 0 < r)
    (hF₀ : ∀ y, dist y x < 16*r → F (pt y) = 0) (hFb : ∀ y, |F (pt y)| ≤ f y)
    (hy : y ∈ Metric.ball x (4*r)) (hz : z ∈ Metric.ball x r) :
    ‖rise i hF y - rise i hF z‖ ≤ kernelCost * b := by
  have hnear (w : Sph) (hw : w ∈ Metric.ball x (4*r)) :
      ‖rise i hF x - rise i hF w‖ ≤ kernelCost * b / 2 := by
    rw [Metric.mem_ball, dist_comm] at hw
    refine (rise_far i hF hf hf₀ hgood hb hF₀ hFb (by linarith : 2 * dist x w < 16*r)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hw.le
      (mul_nonneg kernelCost_pos.le hb.le)
    linarith only [hm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (rise i hF x) _).trans ?_
  rw [norm_sub_rev (rise i hF y)]
  exact (add_le_add (hnear y hy) (hnear z (Metric.ball_subset_ball (by linarith) hz))).trans_eq
    (by ring)

end

end NullPenrose.Uniformization.Calderon
