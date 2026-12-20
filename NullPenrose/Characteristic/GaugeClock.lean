module

public import NullPenrose.Characteristic.GaugeChange

/-!
# Affine normalization of a nonaffine generator

For ∇ₜ∂ₜ = κ ∂ₜ, the positive lapse ds/dt solves λ′ = κλ with a specified
terminal value. A smooth cutoff away from the entire physical tube gives
a globally invertible clock without changing any physical germ.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

lemma fid_lower (t : ℝ) : 1/4 ≤ Fid t := by
  rcases le_or_gt t (1/4) with ht | ht
  · rw [Fid, smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · unfold Fid
    linarith only [mul_nonneg (sub_nonneg.mpr ht.le) (smoothTransition.nonneg (4*t-1))]

structure Clock where
  T : V3 → ℝ
  slope : V3 → ℝ
  κ : Base → ℝ
  cut : ContDiff ℝ 5 T
  endRate : ContDiff ℝ 5 slope
  inaffinity : ContDiff ℝ 5 κ
  hT : ∀ x ∈ S2, 0 < T x
  pos : ∀ x ∈ S2, 0 < slope x

namespace Clock

variable (G : Clock)

def primitive (z : Base) := ∫ t in G.T z.2..z.1, G.κ (t,z.2)
def rate (z : Base) := G.slope z.2 * Real.exp (G.primitive z)

lemma rate_pos {z : Base} (hz : z ∈ tube G.T) : 0 < G.rate z :=
  mul_pos (G.pos _ hz.1) (Real.exp_pos _)

lemma rate_C5 : ContDiff ℝ 5 G.rate :=
  (G.endRate.comp contDiff_snd).mul ((smooth_radial_integral (k := 5) G.cut G.inaffinity).exp)

lemma terminal (x : V3) : G.rate (G.T x,x) = G.slope x := by simp [rate,primitive]

lemma rate_eq (z : Base) : radial G.rate z = G.rate z * G.κ z := by
  rcases z with ⟨t,x⟩
  have h := radial_integral_deriv (T := G.T) G.inaffinity.continuous x t
  apply (radial_deriv (G.rate_C5.differentiable (by norm_num) (t,x))).unique
  exact (h.exp.const_mul (G.slope x)).congr_deriv (by simp [rate,primitive,mul_assoc])

theorem exists_lapse : ∃ L : Lapse, ∀ z ∈ tube G.T, L.speed =ᶠ[𝓝 z] G.rate := by
  have hn : (tube G.T).Nonempty := ⟨(0,nVec 0 0), nVec_dot_self 0 0, le_rfl,
    (G.hT _ (nVec_dot_self 0 0)).le⟩
  obtain ⟨p,hp,hm⟩ := (compact_tube G.cut.continuous).exists_isMinOn hn
    G.rate_C5.continuous.continuousOn
  have hd := G.rate_pos hp
  refine ⟨⟨fun z => G.rate p * Fid (G.rate z / G.rate p), G.rate p * (1/4),
    contDiff_const.mul ((smooth_Fid (k := 5)).comp (G.rate_C5.div_const _)),
    mul_pos hd (by norm_num),fun _ => mul_le_mul_of_nonneg_left (fid_lower _) hd.le⟩, ?_⟩
  intro z hz
  have he : 1/2 < G.rate z / G.rate p := (by norm_num : (1:ℝ)/2 < 1).trans_le
    ((one_le_div hd).mpr (hm hz))
  filter_upwards [(G.rate_C5.continuous.div_const (G.rate p)).continuousAt.eventually
    (eventually_gt_nhds he)] with y hy
  rw [Fid_eq hy.le,mul_div_cancel₀ _ hd.ne']

def lapse := G.exists_lapse.choose
def finish (x : V3) := G.lapse.time (G.T x,x)

lemma finish_C5 : ContDiff ℝ 5 G.finish := G.lapse.time_C5.comp (G.cut.prodMk contDiff_id)

lemma finish_pos {x : V3} (hx : x ∈ S2) : 0 < G.finish x := by
  have hh := G.lapse.time_strict x (G.hT x hx)
  change G.lapse.time (0,x) < G.finish x at hh
  rw [G.lapse.time_zero] at hh
  exact hh

lemma speed {z : Base} (hz : z ∈ tube G.T) : G.lapse.speed z = G.rate z :=
  (G.exists_lapse.choose_spec z hz).self_of_nhds

lemma speed_rate {z : Base} (hz : z ∈ tube G.T) :
    radial G.lapse.speed z = G.lapse.speed z * G.κ z := by
  rw [G.speed hz, ← G.rate_eq]
  exact congrArg (fun g : Base →L[ℝ] ℝ => g (1,0)) (G.exists_lapse.choose_spec z hz).fderiv_eq

lemma speed_final {x : V3} (hx : x ∈ S2) :
    G.lapse.speed (G.T x,x) = G.slope x :=
  (G.speed (z := (G.T x,x)) ⟨hx,(G.hT x hx).le,le_rfl⟩).trans (G.terminal x)

lemma initial (x : V3) : G.lapse.backward (0,x) = (0,x) := by
  rw [G.lapse.old_eq, G.lapse.old_zero]

lemma final (x : V3) : G.lapse.backward (G.finish x,x) = (G.T x,x) :=
  G.lapse.back_fwd _

lemma final_scale {x : V3} (hx : x ∈ S2) :
    G.lapse.scale (G.finish x,x) = (G.slope x)⁻¹ := by
  rw [Lapse.scale,G.final,G.speed_final hx]

lemma physical {z : Base} (hz : z ∈ tube G.finish) : G.lapse.backward z ∈ tube G.T := by
  rw [G.lapse.old_eq]
  exact ⟨hz.1,G.lapse.old_mem.mpr hz.2⟩

/-- The inverse parameter satisfies the affine geodesic equation. -/
theorem affine {z : Base} (hz : z ∈ tube G.finish) :
    radial G.lapse.scale z + G.κ (G.lapse.backward z) * G.lapse.scale z ^ 2 = 0 := by
  rw [G.lapse.scale_rate,G.speed_rate (G.physical hz),Lapse.scale]
  have hp := G.lapse.positive (G.lapse.backward z)
  field_simp
  ring

lemma second {z : Base} (hz : z ∈ tube G.finish) :
    radial (radial G.lapse.old) z =
      -G.κ (G.lapse.backward z) * radial G.lapse.old z ^ 2 := by
  rw [show radial G.lapse.old = G.lapse.scale from funext G.lapse.old_rate, neg_mul]
  exact eq_neg_of_add_eq_zero_left (G.affine hz)

theorem unique_rate {x : V3} (hx : x ∈ S2) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 (G.T x))) (ht : f (G.T x) = G.slope x)
    (hd : ∀ t ∈ Ioo 0 (G.T x), HasDerivAt f (f t * G.κ (t,x)) t)
    {s : ℝ} (hs : s ∈ Icc 0 (G.T x)) : f s = G.lapse.speed (s,x) := by
  let F (t : ℝ) := f t / G.rate (t,x)
  have hp (t : ℝ) (h : t ∈ Icc 0 (G.T x)) :=
    G.rate_pos (z := (t,x)) ⟨hx,h⟩
  have hF : ContinuousOn F (Icc 0 (G.T x)) :=
    hc.div (G.rate_C5.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t h => (hp t h).ne')
  have hD (t : ℝ) (h : t ∈ Ioo s (G.T x)) : HasDerivAt F 0 t := by
    have hi : t ∈ Ioo 0 (G.T x) := ⟨hs.1.trans_lt h.1,h.2⟩
    have hr := radial_deriv (G.rate_C5.differentiable (by norm_num) (t,x))
    rw [G.rate_eq] at hr
    exact ((hd t hi).div hr (hp _ (Ioo_subset_Icc_self hi)).ne').congr_deriv (by ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
    (hF.mono (Icc_subset_Icc_left hs.1)) hD (intervalIntegrable_const)
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at he
  unfold F at he
  rw [ht, G.terminal, div_self (G.pos x hx).ne'] at he
  rw [G.speed (z := (s,x)) ⟨hx,hs⟩]
  exact (div_eq_one_iff_eq (hp s hs).ne').mp he.symm

theorem unique_time {x : V3} (hx : x ∈ S2) {f g : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 (G.T x))) (ht : f (G.T x) = G.slope x)
    (hd : ∀ t ∈ Ioo 0 (G.T x), HasDerivAt f (f t * G.κ (t,x)) t)
    (hg : ContinuousOn g (Icc 0 (G.T x))) (h₀ : g 0 = 0)
    (hdg : ∀ t ∈ Ioo 0 (G.T x), HasDerivAt g (f t) t)
    {s : ℝ} (hs : s ∈ Icc 0 (G.T x)) : g s = G.lapse.time (s,x) := by
  have hD (t : ℝ) (h : t ∈ Ioo 0 s) : HasDerivAt g (G.lapse.speed (t,x)) t := by
    have hi : t ∈ Ioo 0 (G.T x) := ⟨h.1,h.2.trans_le hs.2⟩
    exact (hdg t hi).congr_deriv (G.unique_rate hx hc ht hd (Ioo_subset_Icc_self hi))
  have hi : Continuous (fun t => G.lapse.speed (t,x)) :=
    G.lapse.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hg.mono (Icc_subset_Icc_right hs.2)) hD (hi.intervalIntegrable _ _)
  rw [h₀,sub_zero] at he
  exact he.symm

end Clock

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
