module

public import NullPenrose.ShearedComplete.D3HomotopyBounds

/-!
# Uniform scale, shift, and strict subcriticality along the homotopy

The inverse-length lower bound uses an affine minorant in the delay.
It is independent of both the solution and the homotopy.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set
open scoped ContDiff


open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open NullPenrose.SphereGreenOperator NullPenrose.Matrix2x2
open Function

noncomputable section

set_option maxHeartbeats 600000


variable {S : SkyInput} {t : ℝ} {z : State} {m : ℝ}

private theorem large_intercept (θ : Voltage) (l D : ℝ) :
    ∀ᶠ a : ℝ in atTop, ∀ y, Sub θ a y → Real.sqrt y ≤ D → l + 1 ≤ c θ a y := by
  have ht : Tendsto (fun a : ℝ => D^2/a^2) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := D^2)).div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hd : Tendsto (fun a : ℝ => RN.delay θ (D^2/a^2)) atTop (𝓝 0) := by
    have h := (smooth_delay (θ := θ) (one_div_pos.mpr (peak_pos θ))).continuousAt.tendsto.comp ht
    rwa [delay_zero] at h
  filter_upwards [eventually_gt_atTop (2 * (l+1)),
    ht.eventually (gt_mem_nhds (one_div_pos.mpr (peak_pos θ))),
    hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with a ha hs he y hy hD
  have hq : y ≤ D^2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD 2
    rwa [Real.sq_sqrt hy.hy] at hh
  have hz := div_le_div_of_nonneg_right hq (sq_nonneg a)
  have hm := delay_mono hy.ratio_nonneg hz hs
  change RN.delay θ (D^2/a^2) < 1/2 at he
  rw [c]
  nlinarith [hy.ha]

private theorem small_intercept (θ : Voltage) {l D : ℝ} (hl : 0 < l) (hD : 0 ≤ D) :
    ∃ r, 0 < r ∧ r < 1 / peak θ ∧ ∀ a y, l ≤ a → Sub θ a y → -D ≤ c θ a y →
      y / a^2 < r := by
  obtain ⟨r,hr,hs,he⟩ := delay_unbounded θ (1 + D/l)
  refine ⟨r,hr,hs,fun a y ha hy hd => ?_⟩
  by_contra! hh
  have h := he.trans_le (delay_mono hr.le hh hy.ratio_lt)
  have hq := div_nonneg hD hl.le
  have ht : D/l < RN.delay θ (y/a^2) - 1 := by linarith
  rw [div_lt_iff₀ hl] at ht
  rw [c] at hd
  nlinarith

private theorem inverse_affine (θ : Voltage) :
    ∃ R, 0 < R ∧ ∀ a y, Sub θ a y → a + c θ a y ≤ R * (1 / Lker θ a y) := by
  obtain ⟨r,hr,hs,he⟩ := delay_unbounded θ 2
  have hp := length_pos hs
  refine ⟨2 * RN.length θ r,by positivity,fun a y h => ?_⟩
  rcases le_total (y/a^2) r with hh | hh
  · have hq := length_mono hh hs
    have hp' := length_pos h.ratio_lt
    rw [Lker,one_div,inv_div]
    calc
      _ ≤ 2 * a := by linarith [h.c_le]
      _ = 2 * RN.length θ (y/a^2) * (a / RN.length θ (y/a^2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq two_pos.le) (div_nonneg h.ha.le hp'.le)
  have hq := he.trans_le (delay_mono hr.le hh h.ratio_lt)
  refine le_trans ?_ (mul_nonneg (mul_nonneg two_pos.le hp.le) (one_div_pos.mpr h.L_pos).le)
  rw [c]
  nlinarith [h.ha]

theorem uniform_inverse :
    ∃ R : ℝ, 0 < R ∧ ∀ (S : SkyInput) (t : ℝ) (z : State),
      z ∈ admissible uncharged → hom S t z = z →
        z.1 + mean S.u ≤ R * avg (invLength z) := by
  obtain ⟨R,hR,hr⟩ := inverse_affine uncharged
  refine ⟨R,hR,fun S t z hz hf => ?_⟩
  have hh : avg (ContinuousMap.const Sph z.1 + intercept z) ≤
      avg (R • invLength z) := by
    apply avg_mono
    intro x
    rw [ContinuousMap.add_apply,ContinuousMap.const_apply,ContinuousMap.smul_apply,
      smul_eq_mul,intercept,invLength,(delay uncharged).field.eq _ hz,
      (inverse uncharged).field.eq _ hz]
    exact hr _ _ (hz x)
  rwa [avg_add,avg_const,scale_of_fixed S t hf,avg_smul] at hh

namespace Centered

variable (K : Centered S)

theorem shift_norm (ht : 0 ≤ t) (hz : z ∈ admissible uncharged) (hf : hom S t z = z) :
    ‖shift S t z‖ * avg (invLength z) ≤ 2 * (t*K.M) := by
  obtain ⟨W,h⟩ := exists_above hz hf
  have hv (F : Kernel uncharged (mean S.u) K.M) :
      |W.shift (scaleKernel S F ht) z| * avg (invLength z) ≤ t*K.M := by
    rw [← h.inv hz,← abs_of_pos (W.avg_inv_pos z),← abs_mul,W.shift_avg]
    exact (abs_avg_le _).trans (W.values_bound _ (mul_nonneg ht K.pos) z)
  refine le_trans (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _)
    (avg_pos hz).le) ?_
  rw [add_mul,← h.shift_re K ht hz hf,← h.shift_im K ht hz,two_mul]
  exact add_le_add (hv K.F) (hv K.G)

include K in
/-- A common scale and dimensionless impact range for every fixed
field along the homotopy. -/
theorem uniform_range :
    ∃ A r : ℝ, mean S.u < A ∧ 0 < r ∧ r < 1 / peak uncharged ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ admissible uncharged, hom S t z = z →
        z.1 ∈ Ico (mean S.u) A ∧ ‖z.2‖^2 ≤ r*z.1^2 := by
  obtain ⟨A,he⟩ := eventually_atTop.1
    ((eventually_gt_atTop (mean S.u)).and (large_intercept uncharged (mean S.u) (24 * K.M)))
  have ha := (he _ le_rfl).1
  have hA (a : ℝ) (ha : A ≤ a) := (he a ha).2
  obtain ⟨r,hr,hs,hR⟩ := small_intercept uncharged (mean_positive S)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 26) K.pos)
  refine ⟨A,r,ha,hr,hs,fun t ht z hz hf => ?_⟩
  obtain ⟨x,hx,hd,_,hc⟩ := K.maximum ht.1 hz hf
  have hk := mul_le_of_le_one_left K.pos ht.2
  have ha' := lower_scale hz hf
  have hm (y : Sph) : Real.sqrt (impact (Window.arg z y)) ≤ 24 * K.M :=
    (Real.sqrt_le_sqrt (hx y)).trans (hd.trans (mul_le_mul_of_nonneg_left hk (by norm_num)))
  refine ⟨⟨ha',?_⟩,?_⟩
  · by_contra! hh
    have hi : mean S.u + 1 ≤ avg (intercept z) := by
      apply le_avg_of_le
      intro y
      rw [intercept,(delay uncharged).field.eq _ hz]
      exact hA _ hh _ (hz y) (hm y)
    rw [scale_of_fixed S t hf] at hi
    linarith
  rw [intercept,(delay uncharged).field.eq _ hz] at hc
  have hh := hR z.1 (impact (Window.arg z x)) ha' (hz x) (by linarith)
  have hy : impact (Window.arg z x) < r*z.1^2 :=
    (div_lt_iff₀ (sq_pos_of_pos (hz x).ha)).mp hh
  have hp := pow_le_pow_left₀ (norm_nonneg _) ((ContinuousMap.norm_le z.2
    (Real.sqrt_nonneg (r*z.1^2))).mpr (fun y => Real.le_sqrt_of_sq_le (by
      have h := (hx y).trans hy.le
      change WithLp.ofLp (z.2 y) ⬝ᵥ WithLp.ofLp (z.2 y) ≤ _ at h
      rwa [NullPenrose.Theorem12Fit.dot_ofLp] at h))) 2
  rwa [Real.sq_sqrt (by positivity)] at hp

end Centered

/-- The shift bound holds with an absolute multiplicative constant.
The estimate vanishes with the homotopy parameter. -/
theorem uniform_shift :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : SkyInput) (K : Centered S) (t : ℝ), 0 ≤ t →
      ∀ z ∈ admissible uncharged, hom S t z = z →
        ‖shift S t z‖ ≤ C * (t*K.M) / mean S.u := by
  obtain ⟨C,hC,h⟩ := uniform_inverse
  refine ⟨C,hC,fun S K t ht z hz hf => (le_div_iff₀ (mean_positive S)).mpr ?_⟩
  have hm := K.shift_norm ht hz hf
  have hi := h S t z hz hf
  have ha := lower_scale hz hf
  nlinarith [mul_le_mul_of_nonneg_left
    (show 2 * mean S.u ≤ C * avg (invLength z) by linarith) (norm_nonneg (shift S t z)),
    mul_le_mul_of_nonneg_left hm hC.le]

end

end NullPenrose.ShearedFit.RN.BanachFit
