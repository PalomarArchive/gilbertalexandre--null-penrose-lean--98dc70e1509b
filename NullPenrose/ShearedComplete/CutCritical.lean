module

public import NullPenrose.ShearedComplete.D3Split
public import NullPenrose.ShearedComplete.CutCoercion

/-!
# # Detecting the critical orbit at finite affine times

Reaching radius 8a has already paid all but a uniformly bounded part
of the delay. Approaching the critical impact therefore keeps every
fixed affine sample below 8a, forcing a positive lower bound on the
comparison current if the charge is nonzero.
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


namespace Sub

variable {θ : Voltage} {a y s : ℝ} (h : Sub θ a y)

include h

lemma outer_drag {z : ℝ} (hz : z ∈ Icc (0:ℝ) (1/8)) :
    drag θ (y/a^2) z ≤ 32 := by
  have hm : z ∈ Icc (0:ℝ) 1 := ⟨hz.1,by linarith [hz.2]⟩
  have hu : y/a^2 ≤ 16 := (div_le_iff₀ (pow_pos h.ha _)).mpr h.coarse
  have hb : barrier θ z ≤ 1/64 := by
    exact (mul_le_of_le_one_right (sq_nonneg _) (factor_bounds θ hm).2).trans
      (by nlinarith [hz.1,hz.2])
  have hc : y/a^2 * barrier θ z ≤ 16*(1/64) :=
    mul_le_mul hu hb (barrier_nonneg θ hm) (by norm_num)
  have hd : 1/2 ≤ speed θ (y/a^2) z := by
    rw [speed,Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hh := speed_pos h.ratio_lt hm
  rw [drag,div_le_iff₀ (by positivity)]
  have hu' := (mul_le_of_le_one_right h.ratio_nonneg (factor_bounds θ hm).2).trans hu
  nlinarith [sq_nonneg (speed θ (y/a^2) z)]


lemma late_delay (hs : 0 ≤ s) (ht : 8*a ≤ R θ a y s) :
    a * delay θ (y/a^2) ≤ s := by
  have ha := h.ha
  have hi : a ≤ 8*a := by linarith
  have hh := h.range.mono.monotoneOn (h.range.left.le.trans hi : 20*a/21 ≤ 8*a)
    (h.above hs).le ht
  rw [(h.spec hs).2,h.compact_travel hi,
    show a/(8*a) = 1/8 by field_simp] at hh
  let g := drag θ (y/a^2)
  have h₁ : IntervalIntegrable g MeasureTheory.volume 0 (1/8) :=
    ((drag_cont h.ratio_lt).mono (Icc_subset_Icc le_rfl
      (by norm_num : (1/8:ℝ) ≤ 1))).intervalIntegrable_of_Icc (by norm_num)
  have h₂ : IntervalIntegrable g MeasureTheory.volume (1/8) 1 :=
    ((drag_cont h.ratio_lt).mono (Icc_subset_Icc
      (by norm_num : (0:ℝ) ≤ 1/8) le_rfl)).intervalIntegrable_of_Icc (by norm_num)
  have h₃ : (∫ z in (0:ℝ)..1/8, drag θ (y/a^2) z) ≤ 4 := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1/8) h₁
      (intervalIntegrable_const (c := (32:ℝ))) (fun _ hz => h.outer_drag hz)
    norm_num [g] at h
    exact h
  change a * (∫ z in (0:ℝ)..1, drag θ (y/a^2) z) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  unfold g
  nlinarith

end Sub


namespace Radiation.Cut

lemma trapped {a d s : ℝ} {θ : Voltage} {u v : ℕ → ℝ}
    (hs : 0 ≤ s) (ha : 0 < a) (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 d))
    (h : ∀ n, Sub θ (u n) (v n ^ 2)) (hc : limit2 θ a ≤ d^2) :
    ∀ᶠ n in atTop, R θ (u n) (v n ^ 2) s ≤ 8 * u n := by
  have ht := (hv.pow 2).div (hu.pow 2) (pow_ne_zero _ ha.ne')
  have hl : 1/peak θ ≤ d^2/a^2 := by
    rw [le_div_iff₀ (pow_pos ha _)]
    simpa [limit2,div_eq_mul_inv,mul_comm] using hc
  obtain ⟨ρ,hρ,hp,hd⟩ := delay_unbounded θ (2*s/a)
  filter_upwards [ht.eventually (Ioi_mem_nhds (hp.trans_le hl)),
    hu.eventually (Ioi_mem_nhds (half_lt_self ha))] with n hn hn'
  by_contra! hr
  have hm := delay_mono hρ.le (le_of_lt hn) (h n).ratio_lt
  have hx := (h n).late_delay hs hr.le
  have h₀ : 0 ≤ delay θ (v n^2 / u n^2) := delay_nonneg (h n).ratio_lt (h n).ratio_nonneg
  have hi := mul_le_mul_of_nonneg_right (le_of_lt hn') h₀
  rw [div_lt_iff₀ ha] at hd
  simp only [Pi.div_apply] at hm
  linarith [mul_le_mul_of_nonneg_left hm ha.le]


lemma slope_loss (X : D3Ray) {c : ℝ} (hc : 0 < c)
    (h : ∀ s ≥ 1, s ∉ X.cuts → c ≤ X.j s) : False := by
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℝ, 1 ≤ b ∧ X.slope 1 + c < b*c := by
    obtain ⟨b,hb⟩ := exists_gt (max 1 ((X.slope 1+c)/c))
    exact ⟨b,((le_max_left _ _).trans hb.le),
      (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hb)⟩
  have hd : ∀ s ∈ Ioo 1 b, s ∉ X.cuts → -X.bend s + c ≤ 0 := by
    intro s hs hn
    have ht := one_pos.trans hs.1
    have hr := X.r_pos ht.le
    have hg := growth X ht.le
    rw [← X.r_sq ht.le] at hg
    have hx : 1 ≤ X.r s := by nlinarith [hs.1]
    have hy : c ≤ X.bend s := by
      rw [D3Ray.bend,← X.r_sq ht.le,le_div_iff₀ (pow_pos hr 3)]
      apply le_add_of_nonneg_of_le (Complex.normSq_nonneg _)
      have he := le_mul_of_one_le_right hc.le hx
      nlinarith [mul_le_mul_of_nonneg_right (h s hs.1.le hn) (pow_pos hr 4).le,
        mul_le_mul_of_nonneg_right he (pow_pos hr 3).le]
    exact by linarith

  have hm := finite_nonincreasing X.finite hb (g := fun s => X.slope s + s*c)
    ((X.slope_cont.mono (Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr zero_le_one))).add (continuous_id.mul continuous_const).continuousOn)
    (fun s hs hn => (X.slope_diff (one_pos.trans hs.1) hn).add
      ((hasDerivAt_id' s).mul_const c) |>.congr_deriv (by ring)) hd
  linarith [X.slope_ge (zero_le_one.trans hb)]


lemma field_continuous {A : Radiation} (h : ContDiff ℝ 2 A.star)
    (S : D3Smooth) (ω : Angle) :
    ContinuousOn (field A S ω) (Ici 0) := by
  have hv : ContinuousOn (fun s => project (axes ω) (A.star (s,sky ω))) (Ici 0) :=
    Complete.project_cont ω (F := A.star)
      (h.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hp := continuousOn_pi.mp (P_cont (M := (S.X ω).M)
    (NonzeroImpactRay.continuousOn_ofPM (S.X ω).continuousOn_α (S.X ω).continuousOn_β) hv)
  have hd (i) := (hp i).div (S.X ω).continuousOn_ρ (fun s hs => ((S.X ω).ρ_pos hs).ne')
  have hr : ContinuousOn (fun s => (field A S ω s).re) (Ici 0) := by
    simp only [field,epsilon,D3Ray.M_det]
    exact hd 1
  have hi : ContinuousOn (fun s => (field A S ω s).im) (Ici 0) := by
    simp only [field,epsilon,D3Ray.M_det]
    exact (hd 0).neg
  exact ((Complex.continuous_ofReal.comp_continuousOn hr).add
    ((Complex.continuous_ofReal.comp_continuousOn hi).mul continuousOn_const)).congr
      (fun _ _ => (Complex.re_add_im _).symm)

lemma no_floor {A : Radiation} {S : D3Smooth} (h : A.FluxData S) (ω : Angle)
    {c : ℝ} (hc : 0 < c)
    (hf : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0), c ≤ ‖field A S ω s‖) : False := by
  have he : EqOn (fun s => max c ‖field A S ω s‖) (fun s => ‖field A S ω s‖) (Ici 0) :=
    everywhere (continuousOn_const.sup (field_continuous h.smooth S ω).norm)
      (field_continuous h.smooth S ω).norm (hf.mono fun _ h => max_eq_right h)
  apply slope_loss (S.X ω) (sq_pos_of_pos hc)
  intro s hs hn
  have hh : c ≤ ‖field A S ω s‖ :=
    (le_max_left _ _).trans_eq (he (zero_le_one.trans hs))
  have hε : Complex.normSq (field A S ω s) ≤ (S.X ω).j s :=
    sub_nonneg.mp (h.cone ω s (one_pos.trans_le hs) hn).null
  rw [Complex.normSq_eq_norm_sq] at hε
  exact (pow_le_pow_left₀ hc.le hh 2).trans hε

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
