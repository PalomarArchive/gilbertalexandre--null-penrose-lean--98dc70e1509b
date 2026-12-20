module

public import NullPenrose.ShearedComplete.CutSlots

/-!
# # Uniform local coercivity of the comparison fields

The subcritical margin can depend on the truncation. Near the horizon
the full critical range nevertheless has D ≥ 1/2. Consequently the
optical and Maxwell losses remain coercive at any fixed positive time
whenever the horizon radii stay in a compact positive interval.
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

variable {θ : Voltage} {a y r s : ℝ} (h : Sub θ a y)

include h

lemma radius_le (hs : 0 ≤ s) : R θ a y s ≤ a+s := by
  have h₁ := h.ge hs
  have he : (∫ _t in a..R θ a y s, (1:ℝ)) ≤ travel θ a y (R θ a y s) := by
    refine intervalIntegral.integral_mono_on h₁ intervalIntegrable_const ?_ ?_
    · refine (h.range.continuous_inv.mono fun t ht => ?_).intervalIntegrable
      rw [uIcc_of_le h₁] at ht
      exact h.range.left.le.trans ht.1
    exact fun t ht => (one_le_div (RN.D_pos h.range (h.range.left.le.trans ht.1))).mpr (h.D_le ht.1)
  rw [(h.spec hs).2,intervalIntegral.integral_const,smul_eq_mul] at he
  linarith

lemma near_horizon (hr : a ≤ r) (ht : r ≤ a+a/32) : 1/2 ≤ D θ a y r := by
  have ha := h.ha
  have hp := ha.trans_le hr
  have hu : 0 ≤ 1-a/r := sub_nonneg.mpr ((div_le_one hp).mpr hr)
  have hf : f θ a r ≤ 1/32 := by
    apply (mul_le_of_le_one_right hu
      (sub_le_self 1 (show 0 ≤ θ.val^2*(a/r) by positivity))).trans
    rw [sub_le_comm,le_div_iff₀ hp]
    linarith
  have hq : y * f θ a r / r^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < r^2)]
    nlinarith [mul_le_mul_of_nonneg_left hf h.hy,h.coarse]
  rw [D,Q,Real.le_sqrt (by norm_num) (by linarith)]
  linarith


lemma radius_gap (hs : 0 ≤ s) : min (s/2) (a/32) ≤ R θ a y s - a := by
  have h₁ := h.ge hs
  rcases le_total (R θ a y s) (a+a/32) with ht|ht
  · have he : travel θ a y (R θ a y s) ≤ ∫ _t in a..R θ a y s, (2:ℝ) := by
      refine intervalIntegral.integral_mono_on h₁ ?_ intervalIntegrable_const ?_
      · refine (h.range.continuous_inv.mono fun t hh => ?_).intervalIntegrable
        rw [uIcc_of_le h₁] at hh
        exact h.range.left.le.trans hh.1
      intro t hh
      rw [div_le_iff₀ (RN.D_pos h.range (h.range.left.le.trans hh.1))]
      linarith [h.near_horizon hh.1 (hh.2.trans ht)]
    rw [(h.spec hs).2,intervalIntegral.integral_const,smul_eq_mul] at he
    exact (min_le_left _ _).trans (by linarith)
  exact (min_le_right _ _).trans (by linarith)


lemma lapse_bound {l u : ℝ} (hl : 0 < l) (ha : l ≤ a) (hu : a ≤ u) (hs : 0 ≤ s) :
    (min (s/2) (l/32)/(u+s))^2 ≤ fY θ a y s ∧ fY θ a y s ≤ 1 := by
  have hr := h.pos hs
  have hb := factor_bounds θ (show a / R θ a y s ∈ Icc 0 1 from
    ⟨div_nonneg h.ha.le hr.le,(div_le_one hr).mpr (h.ge hs)⟩)
  refine ⟨le_trans ?_ hb.1,hb.2⟩
  have hh := hl.trans_le (ha.trans hu)
  apply pow_le_pow_left₀ (by positivity)
  rw [show 1-a/R θ a y s = (R θ a y s-a)/R θ a y s by rw [sub_div,div_self hr.ne']]
  refine div_le_div₀ (sub_nonneg.mpr (h.ge hs)) ?_ hr ?_
  · exact (min_le_min le_rfl (by gcongr)).trans (h.radius_gap hs)
  exact (h.radius_le hs).trans (by gcongr)

end Sub


namespace Beam

lemma potential_bound (N : Beam) {l u s : ℝ} (hl : 0 < l) (ha : l ≤ N.a)
    (hu : N.a ≤ u) (hs : 0 < s) :
    3*l^2/(4*(u+s)^4) ≤ N.Θ s := by
  have hr : 0 < N.r s := N.h.pos hs.le
  have hx : N.r s ≤ u+s := (N.h.radius_le hs.le).trans (by gcongr)
  have hf := N.F_pos hs
  have hc : N.F s ≤ 1 := (N.h.lapse_bound hl ha hu hs.le).2
  let θ := N.θ.val
  calc
    _ ≤ 3*N.a^2/(4*N.r s^4) := by gcongr
    _ ≤ 3*((1-θ^2)*N.a)^2/(4*N.r s^4) + 2*N.q s^2 := by
      change _ ≤ _ + 2*(θ*N.a/(N.r s)^2)^2
      field_simp
      nlinarith [sq_nonneg (N.a*θ),sq_nonneg (N.a*θ^2)]
    _ ≤ N.Θ s := by
      unfold Θ
      have h₁ : N.F s ^ 3 ≤ 1 := pow_le_one₀ hf.le hc
      have h₂ : N.F s ^ 2 ≤ 1 := pow_le_one₀ hf.le hc
      exact add_le_add
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_of_le_one_right (by positivity) h₁))
        (le_div_iff₀ (by positivity : 0 < N.F s^2) |>.mpr
          (mul_le_of_le_one_right (by positivity) h₂))


lemma square_difference (N : Beam) (s : ℝ) :
    N.F s^2 * Complex.normSq (N.ε s - (N.C s : ℂ)) ≤
    2 * (Complex.normSq (N.mismatch s) + Complex.normSq (N.π₀ s) * Complex.normSq (N.ε s)) := by
  have he (z w : ℂ) : Complex.normSq (z-w) ≤
      2 * (Complex.normSq z + Complex.normSq w) := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    nlinarith [sq_nonneg (z.re+w.re),sq_nonneg (z.im+w.im)]
  have h := he (N.mismatch s) (N.π₀ s * N.ε s)
  rw [mismatch,add_sub_cancel_left,map_mul,Complex.normSq_ofReal,map_mul] at h
  simpa only [pow_two,mismatch] using h

lemma radiation_control (N : Beam) {s g δ κ : ℝ} (hs : 0 < s)
    (hd : 0 < δ) (hk : 0 < κ)
    (hl : δ ≤ N.F s) (hu : N.F s ≤ 1) (hp : κ ≤ N.Θ s)
    (hε : Complex.normSq (N.ε s) ≤ N.j s)
    (h₁ : N.ρ s * (Complex.normSq (N.mismatch s) / N.F s) ≤ g)
    (h₂ : N.Θ s * N.ρ s * Complex.normSq (N.π₀ s) ≤ g) :
    κ * N.ρ s * δ^2 * Complex.normSq (N.ε s - (N.C s : ℂ)) ≤ 2*(κ+N.j s)*g := by
  have hr := N.ρ_pos hs.le
  have h₃ : N.ρ s * Complex.normSq (N.mismatch s) ≤ g := by
    apply le_trans _ h₁
    exact mul_le_mul_of_nonneg_left (le_div_iff₀ (N.F_pos hs) |>.mpr
      (mul_le_of_le_one_right (Complex.normSq_nonneg _) hu)) hr.le

  have h₄ : κ * N.ρ s * Complex.normSq (N.π₀ s) ≤ g :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hr.le)
      (Complex.normSq_nonneg _)).trans h₂
  have h₅ : κ * N.ρ s * Complex.normSq (N.π₀ s) * Complex.normSq (N.ε s) ≤ g * N.j s :=
    mul_le_mul h₄ hε (Complex.normSq_nonneg _)
      ((mul_nonneg (mul_pos hk hr).le (Complex.normSq_nonneg _)).trans h₄)
  rw [mul_assoc (κ * N.ρ s) (δ^2)]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hl 2)
      (Complex.normSq_nonneg _)).trans (N.square_difference s)) (mul_pos hk hr).le) ?_
  linarith [mul_le_mul_of_nonneg_left h₃ hk.le]

end Beam

end RN


end

end NullPenrose.ShearedFit
