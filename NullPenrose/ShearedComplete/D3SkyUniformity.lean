module

public import NullPenrose.ShearedComplete.D3SkyWeights

/-!
# Uniformity of the a priori window over all sky data

The scale upper bound grows at most linearly in the coframe amplitude
and the mean delay. The dimensionless subcritical gap is uniform once a
bound on their ratio is fixed. The complex shift vanishes to first order
in the continuation parameter.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set Matrix
open NullPenrose.Potential NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

noncomputable section

set_option maxHeartbeats 500000

namespace SkyInput

variable {S : SkyInput} {t B : ℝ} {z : State}

theorem small_ratio : ∃ e : ℝ, 0 < e ∧ e^2 < 1 / peak uncharged ∧
    RN.delay uncharged (e^2) < 1/2 := by
  have ht : Tendsto (fun e : ℝ => e^2) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa only [Pi.pow_apply,id_eq,zero_pow (by decide : (2:ℕ) ≠ 0)] using!
      (continuousAt_id (x := (0:ℝ))).pow 2 |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  have h := one_div_pos.mpr (peak_pos uncharged)
  have hu := (smooth_delay h).continuousAt.tendsto.comp ht
  rw [delay_zero] at hu
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact (hp.and ((ht.eventually (gt_mem_nhds h)).and
    (hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))))).exists

theorem norm_of_max {x : Sph}
    (hx : ∀ y, impact (Window.arg z y) ≤ impact (Window.arg z x)) :
    ‖z.2‖ = Real.sqrt (impact (Window.arg z x)) := by
  have h (y : Sph) : impact (Window.arg z y) = ‖z.2 y‖^2 := Theorem12Fit.dot_ofLp _
  refine le_antisymm ((ContinuousMap.norm_le z.2 (Real.sqrt_nonneg _)).mpr ?_) ?_
  · exact fun y => Real.le_sqrt_of_sq_le ((h y).symm.trans_le (hx y))
  rw [h x,Real.sqrt_sq (norm_nonneg _)]
  exact z.2.norm_coe_le_norm x

lemma mean_scale {e : ℝ} (h : e^2 < 1 / peak uncharged)
    (hd : RN.delay uncharged (e^2) < 1/2) (hz : z ∈ admissible uncharged)
    (hf : hom S t z = z) (hb : ‖z.2‖ ≤ e * z.1) :
    z.1 ≤ 2 * mean S.u := by
  have hh : z.1 / 2 ≤ avg (intercept z) := by
    apply le_avg_of_le
    intro x
    have hs : Sub uncharged z.1 (impact (Window.arg z x)) := hz x
    have hx := pow_le_pow_left₀ (norm_nonneg _) ((z.2.norm_coe_le_norm x).trans hb) 2
    have hq : impact (Window.arg z x) / z.1^2 ≤ e^2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hs.ha),← mul_pow]
      exact (Theorem12Fit.dot_ofLp _).trans_le hx
    have hv := (delay_mono hs.ratio_nonneg hq h).trans_lt hd
    rw [intercept,(BanachFit.delay uncharged).field.eq _ hz,c]
    nlinarith [hs.ha]
  rw [scale_of_fixed S t hf] at hh
  linarith

lemma gap_of_delay (K : Centered S) {R r : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hR : K.M ≤ R * mean S.u) (hr : 0 < r)
    (hd : 1 + 26 * R < RN.delay uncharged r)
    (hz : z ∈ admissible uncharged) (hf : hom S t z = z) :
    ‖z.2‖^2 < r * z.1^2 := by
  obtain ⟨x,hx,_,_,hc⟩ := K.maximum ht.1 hz hf
  have hs : Sub uncharged z.1 (impact (Window.arg z x)) := hz x
  have hq : 0 ≤ R := nonneg_of_mul_nonneg_left (K.pos.trans hR) (mean_positive S)
  have hm := mul_le_of_le_one_left K.pos ht.2
  have hK := (hm.trans hR).trans (mul_le_mul_of_nonneg_left (lower_scale hz hf) hq)
  rw [norm_of_max hx,Real.sq_sqrt hs.hy]
  rw [intercept,(BanachFit.delay uncharged).field.eq _ hz,c] at hc
  by_contra! hh
  have h := hd.trans_le (delay_mono hr.le
    ((le_div_iff₀ (sq_pos_of_pos hs.ha)).mpr hh) hs.ratio_lt)
  nlinarith [mul_lt_mul_of_pos_left h hs.ha]

lemma linear_scale {e : ℝ} (he : 0 < e) (h : e^2 < 1 / peak uncharged)
    (hd : RN.delay uncharged (e^2) < 1/2) (hz : z ∈ admissible uncharged)
    (hf : hom S t z = z) :
    z.1 ≤ 2 * mean S.u + ‖z.2‖ / e := by
  rcases le_total ‖z.2‖ (e * z.1) with hb|hb
  · exact (mean_scale h hd hz hf hb).trans (le_add_of_nonneg_right (by positivity))
  exact ((le_div_iff₀ he).mpr (by rwa [mul_comm])).trans
    (le_add_of_nonneg_left (mul_nonneg two_pos.le (mean_positive S).le))

theorem uniform_constants :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, ∃ r, 0 < r ∧ r < 27/4 ∧
      ∀ (S : SkyInput) (B : ℝ), Amplitude S B → B ≤ R * mean S.u →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ admissible uncharged, hom S t z = z →
        mean S.u ≤ z.1 ∧ z.1 ≤ 2 * mean S.u + C * (t * B) ∧
        ‖z.2‖ ≤ C * (t * B) ∧ ‖z.2‖^2 < r * z.1^2 ∧
        ‖shift S t z‖ ≤ C * (t * B) / mean S.u := by
  obtain ⟨M,hM,hk⟩ := intrinsic_control
  obtain ⟨V,_,hv⟩ := uniform_shift
  obtain ⟨e,he,he',hd⟩ := small_ratio
  let C := max (max (24 * M) (24 * M / e)) (V * M)
  have h₁ : 24 * M ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₂ : 24 * M / e ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have h₃ : V * M ≤ C := le_max_right _ _
  refine ⟨C,(by positivity : 0 < 24 * M).trans_le h₁,?_⟩
  intro R
  obtain ⟨r,hr,hr',hh⟩ := delay_unbounded uncharged (1 + 26 * (M * R))
  rw [peak_uncharged] at hr'
  refine ⟨r,hr,by linarith,?_⟩
  intro S B H hB t ht z hz hf
  obtain ⟨K,hK⟩ := hk S B H
  obtain ⟨_,hx,hb,_⟩ := K.maximum ht.1 hz hf
  have htB := mul_nonneg ht.1 H.pos.le
  have hb' : ‖z.2‖ ≤ 24 * M * (t * B) := by
    rw [norm_of_max hx]
    exact hb.trans_eq (by rw [hK]; ring)
  refine ⟨lower_scale hz hf,?_,hb'.trans (mul_le_mul_of_nonneg_right h₁ htB),?_,?_⟩
  · apply (linear_scale he he' hd hz hf).trans
    exact add_le_add_right (le_trans (div_le_div_of_nonneg_right hb' he.le)
      (by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h₂ htB)) _
  · exact gap_of_delay K ht (by rw [hK,mul_assoc]; exact mul_le_mul_of_nonneg_left hB hM.le)
      hr hh hz hf
  apply (hv S K t ht.1 z hz hf).trans
  apply div_le_div_of_nonneg_right _ (mean_positive S).le
  rw [hK]
  exact le_trans (le_of_eq (by ring : V * (t * (M * B)) = V * M * (t * B)))
    (mul_le_mul_of_nonneg_right h₃ htB)

end SkyInput

end

end NullPenrose.ShearedFit.RN.BanachFit
