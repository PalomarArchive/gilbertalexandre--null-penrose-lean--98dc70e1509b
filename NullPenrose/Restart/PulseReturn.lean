module

public import NullPenrose.Restart.PulseRadius

/-!
# Zero integrated tangential field fixes a smooth mixing parameter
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

/-- Integration with the parameters free. -/
lemma twice_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℝ} (hf : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0:ℝ)..2, f x t) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_two]
  exact contDiffOn_univ.mp (ContDiffOn.parametric_integral (n := ⊤)
    (μ := MeasureTheory.volume) (f := f) isOpen_univ isCompact_Icc Ioc_subset_Icc_self
      hf.contDiffOn measure_Ioc_lt_top.ne)

namespace Amplitude

variable (C : Amplitude)

def integrand (B : Lobe) (p : Params) (w y : ℝ) :=
  Real.sqrt (C.extended p w y) * B.f y

def integral (B : Lobe) (p : Params) (w : ℝ) :=
  ∫ y in (0:ℝ)..2, C.integrand B p w y

def mismatch (p : Params) (w : ℝ) :=
  Real.sqrt w * C.integral early p w - Real.sqrt (1-w) * C.integral late p w

theorem integrand_smooth (B : Lobe) :
    ContDiff ℝ ∞ (fun z : (Params × ℝ) × ℝ => C.integrand B z.1.1 z.1.2 z.2) :=
  (C.extended_smooth.sqrt (fun _ => (C.extended_pos _ _ _).ne')).mul
    (B.smooth.comp contDiff_snd)

theorem integrand_cont (B : Lobe) (p : Params) (w : ℝ) :
    Continuous (C.integrand B p w) := by
  have h := (C.integrand_smooth B).continuous.comp (show Continuous (fun y : ℝ => ((p,w),y)) from continuous_const.prodMk continuous_id)
  simpa only [Function.comp_def] using h

theorem integral_smooth (B : Lobe) :
    ContDiff ℝ ∞ (fun z : Params × ℝ => C.integral B z.1 z.2) :=
  twice_smooth (E := Params × ℝ) (f := fun z y => C.integrand B z.1 z.2 y) (C.integrand_smooth B)

theorem integral_pos (B : Lobe) (p : Params) (w : ℝ) :
    0 < C.integral B p w := by
  apply intervalIntegral.integral_pos zero_lt_two (C.integrand_cont B p w).continuousOn
  · exact fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (B.nonneg _)
  obtain ⟨t,ht,h⟩ := B.active
  exact ⟨t,Ioo_subset_Icc_self ht,mul_pos (Real.sqrt_pos.mpr (C.extended_pos _ _ _)) h⟩


def response (p : Params) := C.rate p *
  ((∫ y in (0:ℝ)..2, early.f y) + ∫ y in (0:ℝ)..2, late.f y)

theorem response_pos (p : Params) : 0 < C.response p := by
  have hi (B : Lobe) : 0 < ∫ y in (0:ℝ)..2, B.f y := by
    obtain ⟨y,hy,h⟩ := B.active
    exact intervalIntegral.integral_pos zero_lt_two B.smooth.continuous.continuousOn
      (fun t _ => B.nonneg t) ⟨y,Ioo_subset_Icc_self hy,h⟩
  exact mul_pos (C.rate_pos p) (add_pos (hi _) (hi _))

lemma comparison (p : Params) (B : Lobe) (a b t w v : ℝ)
    (h : ∀ y ∈ Ioo (4/3:ℝ) (5/3),
      t ≤ a * Real.sqrt (C.extended p v y) - b * Real.sqrt (C.extended p w y)) :
    t * (∫ y in (0:ℝ)..2, B.f y) ≤ a * C.integral B p v - b * C.integral B p w := by
  have hc (r s : ℝ) : Continuous (fun y => r * C.integrand B p s y) :=
    continuous_const.mul (C.integrand_cont B p s)
  rw [integral,integral,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hc a v).intervalIntegrable _ _)
      ((hc b w).intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on zero_le_two
    ((continuous_const.mul B.smooth.continuous).intervalIntegrable _ _)
    (((hc a v).sub (hc b w)).intervalIntegrable _ _) ?_
  intro y _
  by_cases hy : y ∈ Ioo (4/3:ℝ) (5/3)
  · have hh := mul_le_mul_of_nonneg_right (h y hy) (B.nonneg y)
    simp only [integrand]
    linarith only [hh]
  · simp [integrand,B.window y hy]

theorem mismatch_growth (p : Params) {w v : ℝ}
    (hw : w ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (hwv : w ≤ v) :
    (v-w)*C.response p ≤ C.mismatch p v - C.mismatch p w := by
  have he := C.comparison p early (Real.sqrt v) (Real.sqrt w) ((v-w)*C.rate p) w v
    (fun _ hy => (C.root_growth p hw hv hwv hy).1)
  have hl := C.comparison p late (Real.sqrt (1-w)) (Real.sqrt (1-v)) ((v-w)*C.rate p) v w
    (fun _ hy => (C.root_growth p hw hv hwv hy).2)
  unfold response mismatch
  linarith only [he,hl]


theorem mismatch_strict (p : Params) : StrictMonoOn (C.mismatch p) (Icc 0 1) := by
  intro w hw v hv hwv
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hwv) (C.response_pos p)).trans_le
    (C.mismatch_growth p hw hv hwv.le))

theorem mismatch_cont (p : Params) : Continuous (C.mismatch p) := by
  have hi (B : Lobe) : Continuous (C.integral B p) := by
    have h := (C.integral_smooth B).continuous.comp
      (show Continuous (fun w : ℝ => (p,w)) from continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def] using h
  exact (Real.continuous_sqrt.mul (hi _)).sub
    ((continuous_const.sub continuous_id).sqrt.mul (hi _))

theorem exists_root (p : Params) :
    ∃ w ∈ Ioo (0:ℝ) 1, C.mismatch p w = 0 := by
  have h0 : C.mismatch p 0 < 0 := by
    simpa [mismatch] using C.integral_pos late p 0
  have h1 : 0 < C.mismatch p 1 := by
    simpa [mismatch] using C.integral_pos early p 1
  obtain ⟨w,hw,h⟩ := intermediate_value_Icc zero_le_one (C.mismatch_cont p).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨h0.le,h1.le⟩)
  exact ⟨w,⟨hw.1.lt_of_ne (by rintro rfl; linarith),
    hw.2.lt_of_ne (by rintro rfl; linarith)⟩,h⟩

def choice (p : Params) : ℝ := (C.exists_root p).choose

theorem choice_mem (p : Params) : C.choice p ∈ Ioo (0:ℝ) 1 := (C.exists_root p).choose_spec.1

theorem choice_root (p : Params) : C.mismatch p (C.choice p) = 0 := (C.exists_root p).choose_spec.2

theorem mismatch_smooth (p : Params) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (fun z : Params × ℝ => C.mismatch z.1 z.2) (p,w) := by
  have hr : ContDiffAt ℝ ∞ (fun z : Params × ℝ => Real.sqrt z.2) (p,w) :=
    contDiffAt_snd.sqrt hw.1.ne'
  have hl : ContDiffAt ℝ ∞ (fun z : Params × ℝ => Real.sqrt (1-z.2)) (p,w) :=
    (contDiffAt_const.sub contDiffAt_snd).sqrt (sub_pos.mpr hw.2).ne'
  exact (hr.mul (C.integral_smooth early).contDiffAt).sub
    (hl.mul (C.integral_smooth late).contDiffAt)


lemma mismatch_partial (p : Params) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    ∃ c : ℝ, HasDerivAt (C.mismatch p) c w ∧ c ≠ 0 := by
  have h : ContDiffAt ℝ ∞ (C.mismatch p) w := by
    have hd := (C.mismatch_smooth p hw).comp w (show ContDiffAt ℝ ∞
      (fun t : ℝ => (p,t)) w from contDiffAt_const.prodMk contDiffAt_id)
    simpa only [Function.comp_def] using hd
  have hd := (h.differentiableAt (by norm_num)).hasDerivAt
  refine ⟨_,hd, (lt_of_lt_of_le (C.response_pos p)
    (ge_of_tendsto hd.tendsto_slope_zero_right ?_)).ne'⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr hw.2))] with t ht ht'
  change 0 < t at ht
  change t < 1-w at ht'
  have hg := C.mismatch_growth p (Ioo_subset_Icc_self hw)
    (v := w+t) ⟨(add_pos hw.1 ht).le,by linarith⟩ (by linarith)
  rw [smul_eq_mul,le_inv_mul_iff₀ ht]
  simpa only [add_sub_cancel_left] using hg

theorem choice_smooth : ContDiff ℝ ∞ C.choice := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let w := C.choice p
  have hw := C.choice_mem p
  have hF := C.mismatch_smooth p hw
  obtain ⟨c,hd,hc⟩ := C.mismatch_partial p hw
  have hi := partial_invertible (hF.of_le (by norm_num)) hd hc
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let G := hF.implicitFunction hn hi
  have hG : ContDiffAt ℝ ∞ G p := hF.contDiffAt_implicitFunction hn hi
  have hp : G p = w := hF.implicitFunction_apply_self hn hi
  have hR : ∀ᶠ q in 𝓝 p, G q ∈ Ioo (0:ℝ) 1 :=
    hG.continuousAt.eventually (isOpen_Ioo.mem_nhds (hp.symm ▸ hw))
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [hR,hF.eventually_apply_implicitFunction hn hi] with q hq he
  change C.mismatch q (G q) = C.mismatch p (C.choice p) at he
  exact (C.mismatch_strict q).injOn (Ioo_subset_Icc_self (C.choice_mem q))
    (Ioo_subset_Icc_self hq) ((C.choice_root q).trans
      ((C.choice_root p).symm.trans he.symm))

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
