module

public import NullPenrose.Restart.FitBochner

/-!
# Removing the cutoff in the charged fit

The scalar component fixes the mean intercept. Its upper cutoff cannot
bind by the Bochner estimate and small-impact continuity of the delay.
At the point of largest impact the inverse length is smallest. There
neither mean correction exceeds the original kernel bound. Divergence
control and the critical delay then exclude every impact cutoff.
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


open NullPenrose.Theorem12Fit (dot_ofLp)
open NullPenrose.Fit.FitData NullPenrose.SphereGreenOperator

namespace RN

variable {θ : Voltage} {u : V3 → ℝ} {M : ℝ}

theorem large_scale (K : Cap θ) (D l : ℝ) :
    ∃ A : ℝ, l < A ∧ ∀ p, Real.sqrt (impact p) ≤ D → l + 1 ≤ K.intercept A p := by
  have ht : Tendsto (fun a : ℝ => D^2/a^2) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := D^2)).div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hd : Tendsto (fun a : ℝ => delay θ (D^2/a^2)) atTop (𝓝 0) := by
    have h := (smooth_delay (θ := θ) (one_div_pos.mpr (peak_pos θ))).continuousAt.tendsto.comp ht
    rwa [delay_zero] at h
  obtain ⟨A,h₁,h₂,h₃,h₄,h₅⟩ := ((eventually_gt_atTop l).and
    ((eventually_gt_atTop (2 * (l+1))).and ((eventually_gt_atTop (0:ℝ)).and
    ((ht.eventually (gt_mem_nhds K.pos)).and
    (hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))))))).exists
  refine ⟨A,h₁,fun p hp => ?_⟩
  have ha : 0 ≤ impact p := dot_self_nonneg' _
  have hq : impact p ≤ D^2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2
    rwa [Real.sq_sqrt ha] at hh
  have hz := div_le_div_of_nonneg_right hq (sq_nonneg A)
  have hm := delay_mono (θ := θ) (div_nonneg ha (sq_nonneg A)) hz
    (h₄.trans (K.gap.trans K.sub))
  rw [K.intercept_eq,K.low (hz.trans h₄.le)]
  nlinarith

theorem large_delay (θ : Voltage) {l : ℝ} (hl : 0 < l) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K : Cap θ, ∀ a, l ≤ a → ∀ p : Arg,
      K.m ≤ impact p / a^2 → K.intercept a p < -D := by
  obtain ⟨m,hm,hu,hd⟩ := delay_unbounded θ (1 + D/l)
  obtain ⟨Y,hY,hsub⟩ := exists_between hu
  let K : Cap θ := ⟨m,Y,hm,hY,hsub⟩
  refine ⟨K,fun a ha p hp => ?_⟩
  have h₀ : 0 ≤ impact p / a^2 := div_nonneg (dot_self_nonneg' _) (sq_nonneg _)
  have hk : K.m ≤ K.cut (impact p / a^2) := (K.low le_rfl).ge.trans (K.mono hp)
  have ht : 1 + D/l < delay θ (K.cut (impact p / a^2)) :=
    hd.trans_le (delay_mono hm.le hk ((K.le_top h₀).trans_lt K.sub))
  have hq := div_nonneg hD hl.le
  have hs : D/l < delay θ (K.cut (impact p / a^2)) - 1 := by linarith
  rw [div_lt_iff₀ hl] at hs
  rw [K.intercept_eq]
  nlinarith

namespace Window

variable (W : Window θ u) (F G : Kernel θ (mean u) M) (z : State)

theorem scale_eq (hz : W.update F G z = z) : W.a z = z.1 := by
  have h : W.clamp (W.a z - avg (W.time z) + mean u) = z.1 := congrArg Prod.fst hz
  exact W.valid (h ▸ W.range _)

theorem mean_eq {D : ℝ} (hz : W.update F G z = z)
    (hD : ∀ y, Real.sqrt (impact (arg z y)) ≤ D)
    (hA : ∀ p, Real.sqrt (impact p) ≤ D → mean u + 1 ≤ W.cap.intercept W.A p) :
    avg (W.time z) = mean u := by
  have hc : avg (W.time z) ≤ W.a z :=
    avg_le_of_le fun y => W.cap.intercept_le (W.pos z) (arg z y)
  have h : W.clamp (W.a z - avg (W.time z) + mean u) = z.1 := congrArg Prod.fst hz
  rw [← W.scale_eq F G z hz,clamp,max_eq_right (by linarith)] at h
  rcases le_total (W.a z - avg (W.time z) + mean u) W.A with ht | ht
  · rw [min_eq_left ht] at h
    linarith
  · rw [min_eq_right ht] at h
    have hh : mean u + 1 ≤ avg (W.time z) := by
      refine le_avg_of_le fun y => ?_
      rw [time_apply,← h]
      exact hA _ (hD y)
    linarith

theorem correction_max (hM : 0 ≤ M) {x : Sph}
    (hm : ∀ y, impact (arg z y) ≤ impact (arg z x)) :
    |W.correction F z (arg z x)| ≤ 2*M := by
  have hm' : W.inv z x ≤ avg (W.inv z) :=
    le_avg_of_le fun y => W.cap.inverse_anti (W.pos z) (hm y)
  have hb : |W.balance F z x| ≤ |W.shift F z * W.inv z x| + |W.values F z x| :=
    abs_sub _ _
  have hs : |W.shift F z * W.inv z x| ≤ M := by
    rw [abs_mul,abs_of_pos (W.inv_pos z x)]
    calc
      _ ≤ |W.shift F z| * avg (W.inv z) := mul_le_mul_of_nonneg_left hm' (abs_nonneg _)
      _ = |avg (W.values F z)| := by
        rw [← W.shift_avg F z,abs_mul,abs_of_pos (W.avg_inv_pos z)]
      _ ≤ M := (abs_avg_le _).trans (W.values_bound F hM z)
  have hf : |W.values F z x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact ((W.values F z).norm_coe_le_norm x).trans (W.values_bound F hM z)
  rw [correction_eq]
  linarith

theorem confined {N : ℝ} (hM : 0 ≤ M) (hdu : ∀ x ∈ S2, ‖fderiv ℝ u x‖ ≤ N)
    (hA : ∀ p, Real.sqrt (impact p) ≤ 3*(4*N+8*M) →
      mean u + 1 ≤ W.cap.intercept W.A p)
    (hK : ∀ a, mean u ≤ a → ∀ p : Arg, W.cap.m ≤ impact p / a^2 →
      W.cap.intercept a p < -(3*(4*N+8*M)+2*M))
    (hz : W.update F G z = z) :
    avg (W.time z) = mean u ∧ ∀ y, W.cap.damp (W.a z) (arg z y) = arg z y := by
  obtain ⟨x,hm,hD,hf⟩ := W.maximum F G z hdu hz
  have hc := W.mean_eq F G z hz
    (fun y => (Real.sqrt_le_sqrt (hm y)).trans hD) hA
  refine ⟨hc,?_⟩
  have ht : impact (arg z x) / (W.a z)^2 < W.cap.m := by
    by_contra! hh
    have hq := hK _ (W.lower z) (arg z x) hh
    have hb := W.correction_max F z hM hm
    rw [← W.div_eq F G z,divSource,hc,sub_self,sub_zero] at hf
    have hp : 0 < u (arg z x).1 := W.positive _ (ofLp_dot_self x)
    linarith [(abs_le.mp hf).1,(abs_le.mp hb).2,(Real.sqrt_nonneg _).trans hD]
  intro y
  exact W.cap.damp_low ((div_le_div_of_nonneg_right (hm y) (sq_nonneg _)).trans ht.le)

/-- A fixed point on which both cutoffs have become inactive solves the
unmodified fit with constant complex shift. -/
theorem solution (hz : W.update F G z = z) (hc : avg (W.time z) = mean u)
    (hd : ∀ y, W.cap.damp (W.a z) (arg z y) = arg z y) :
    Nonempty (Solution θ u F.Q G.Q) := by
  obtain ⟨B,hB,ht,hb,hD,hC⟩ := W.field F G z hz
  have harg (ω : Angle) : arg z (skyPt ω) = (sky ω, B (sky ω)) := by
    change (pt (skyPt ω),WithLp.ofLp (z.2 (skyPt ω))) = (pt (skyPt ω),B (pt (skyPt ω)))
    rw [hb]
  have hs (ω : Angle) : Sub θ (W.a z) (sqS B ω.1 ω.2) := by
    have h := W.cap.subcritical (W.pos z) (arg z (skyPt ω))
    rw [hd,harg] at h
    exact h
  let Z : Test θ := ⟨W.a z,B,W.pos z,hB,ht,fun ω => (hs ω).lt⟩
  have hu (ω : Angle) : W.time z (skyPt ω) = c θ (W.a z) (Z.y (sky ω)) := by
    rw [time_apply, Cap.intercept,hd,harg]
    rfl
  have hr (Q : Kernel θ (mean u) M) (ω : Angle) :
      W.correction Q z (sky ω,B (sky ω)) =
        W.shift Q z * (1 / Lker θ (W.a z) (Z.y (sky ω))) - Q.Q (W.a z) (sky ω,B (sky ω)) := by
    have hd' : W.cap.damp (W.a z) (sky ω, B (sky ω)) = (sky ω, B (sky ω)) := by
      rw [← harg,hd]
    rw [correction,Cap.inverse, Kernel.capped,hd']
    rfl
  refine ⟨⟨Z,⟨W.shift F z,W.shift G z⟩,?_,?_,?_⟩⟩
  · change (∫ ω, c θ (W.a z) (Z.y (sky ω)) ∂skyProb) = _
    simp_rw [← hu]
    exact hc
  · intro ω
    have hh := hD (sky ω) (nVec_dot_self _ _)
    rw [divSource,hc,sub_self,sub_zero,hr,← harg,← time_apply,hu,harg] at hh
    change Lker θ (W.a z) (Z.y (sky ω)) *
      (divS B ω.1 ω.2 / 2 + u (sky ω) - c θ (W.a z) (Z.y (sky ω)) +
        F.Q (W.a z) (sky ω,B (sky ω))) = W.shift F z
    rw [divS_eq_divA,show nVec ω.1 ω.2 = sky ω from rfl,hh]
    have hp : Lker θ (W.a z) (Z.y (sky ω)) ≠ 0 := (Z.domain ω).L_pos.ne'
    field_simp
    ring
  · intro ω
    have hh := hC (sky ω) (nVec_dot_self _ _)
    rw [curlSource,hr] at hh
    change Lker θ (W.a z) (Z.y (sky ω)) *
      (curlS B ω.1 ω.2 / 2 + G.Q (W.a z) (sky ω,B (sky ω))) = W.shift G z
    rw [curlS_eq_curlA,show nVec ω.1 ω.2 = sky ω from rfl,hh]
    have hp : Lker θ (W.a z) (Z.y (sky ω)) ≠ 0 := (Z.domain ω).L_pos.ne'
    field_simp
    ring

end Window

/-- The coupled charged fitting equations admit a subcritical solution
for every voltage, including the extremal endpoint. -/
theorem exists_solution {θ : Voltage} {u : V3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : ∀ x ∈ S2, 0 < u x) {M : ℝ} (hM : 0 ≤ M)
    (F G : Kernel θ (mean u) M) : Nonempty (Solution θ u F.Q G.Q) := by
  obtain ⟨_,N,_,hN⟩ := exists_C2_bounds hu
  have hn : 0 ≤ N := (norm_nonneg _).trans (hN _ north_mem_S2)
  obtain ⟨K,hK⟩ := large_delay θ (mean_pos hu.continuous hp)
    (by positivity : 0 ≤ 3*(4*N+8*M)+2*M)
  obtain ⟨A,ha,hA⟩ := large_scale K (3*(4*N+8*M)) (mean u)
  let W : Window θ u := ⟨K,A,ha,hu,hp⟩
  obtain ⟨z,hz⟩ := W.fixed F G hM
  obtain ⟨hc,hd⟩ := W.confined F G z hM hN hA hK hz
  exact W.solution F G z hz hc hd

end RN


end

end NullPenrose.ShearedFit
