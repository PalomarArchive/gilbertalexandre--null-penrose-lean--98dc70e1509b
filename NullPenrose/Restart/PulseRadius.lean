module

public import NullPenrose.Restart.PulseAmplitude
public import NullPenrose.Restart.PulseBump

/-!
# A smooth two-lobe family of optical radii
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

abbrev Params := ℝ × ℝ

namespace Amplitude

variable (C : Amplitude)

/-- Smooth extension of a nonnegative thickness. -/
def delay (δ : ℝ) := (C.b / 32) * (Fid (1 + δ / (C.b / 32)) - 1)

theorem b_pos : 0 < C.b := C.ha.trans C.hab

theorem delay_smooth : ContDiff ℝ ∞ C.delay :=
  contDiff_const.mul ((smooth_Fid.comp (contDiff_const.add
    (contDiff_id.div_const _))).sub contDiff_const)

theorem delay_lower (δ : ℝ) : -C.b/32 < C.delay δ := by
  have hp := C.b_pos
  unfold delay
  linarith only [mul_pos hp (Fid_pos (1 + δ / (C.b / 32)))]

theorem delay_eq {δ : ℝ} (hδ : 0 ≤ δ) : C.delay δ = δ := by
  have hp := C.b_pos
  have hc : 1/2 ≤ 1 + δ / (C.b / 32) :=
    (by norm_num : (1:ℝ)/2 ≤ 1).trans (le_add_of_nonneg_right (by positivity))
  rw [delay,Fid_eq hc]
  field_simp
  ring

def mixture (w y : ℝ) := w * early.profile y + (1-w) * late.profile y

def radius (p : Params) (w y : ℝ) :=
  C.b + C.delay p.1 * y - C.weight p.2 * mixture w y

def slope (p : Params) (y : ℝ) :=
  C.weight p.2 * (late.profile y - early.profile y)

def extended (p : Params) (w y : ℝ) :=
  ((C.b-C.d)/2) * Fid (C.radius p w y / ((C.b-C.d)/2))

theorem radius_smooth :
    ContDiff ℝ ∞ (fun z : (Params × ℝ) × ℝ => C.radius z.1.1 z.1.2 z.2) := by
  exact (contDiff_const.add
    ((C.delay_smooth.comp contDiff_fst.fst.fst).mul contDiff_snd)).sub
    ((C.weight_smooth.comp contDiff_fst.fst.snd).mul
      ((contDiff_fst.snd.mul (early.smooth_profile.comp contDiff_snd)).add
        ((contDiff_const.sub contDiff_fst.snd).mul (late.smooth_profile.comp contDiff_snd))))

theorem extended_smooth :
    ContDiff ℝ ∞ (fun z : (Params × ℝ) × ℝ => C.extended z.1.1 z.1.2 z.2) :=
  contDiff_const.mul (smooth_Fid.comp (C.radius_smooth.div_const _))

theorem extended_pos (p : Params) (w y : ℝ) : 0 < C.extended p w y :=
  mul_pos (half_pos (sub_pos.mpr C.hdb)) (Fid_pos _)

theorem extended_eq {p : Params} {w y : ℝ}
    (h : (C.b-C.d)/2 ≤ C.radius p w y) : C.extended p w y = C.radius p w y := by
  have hp := half_pos (sub_pos.mpr C.hdb)
  rw [extended,Fid_eq ((by norm_num : (1:ℝ)/2 ≤ 1).trans ((one_le_div hp).mpr h)),
    mul_div_cancel₀ _ hp.ne']

theorem affine_radius (p : Params) (w v y : ℝ) :
    C.radius p v y = C.radius p w y + (v-w)*C.slope p y := by
  unfold radius slope mixture
  ring


variable {w v y : ℝ} {p : Params}

theorem mixture_nonneg (hw : w ∈ Icc (0:ℝ) 1) (y : ℝ) : 0 ≤ mixture w y :=
  add_nonneg (mul_nonneg hw.1 (early.nonneg_profile _))
    (mul_nonneg (sub_nonneg.mpr hw.2) (late.nonneg_profile _))

theorem mixture_bound (hw : w ∈ Icc (0:ℝ) 1) {c : ℝ}
    (he : early.profile y ≤ c) (hl : late.profile y ≤ c) : mixture w y ≤ c := by
  unfold mixture
  linarith only [mul_le_mul_of_nonneg_left he hw.1,
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hw.2)]

theorem lower (hp : 0 ≤ p.1) (hw : w ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) :
    C.b-C.d ≤ C.radius p w y := by
  have hu := mixture_bound hw (early.profile_le hy) (late.profile_le hy)
  rw [radius,C.delay_eq hp]
  have hm := (mul_le_mul_of_nonneg_right (C.weight_bounds p.2).2 (mixture_nonneg hw y)).trans
    (mul_le_of_le_one_right C.hd.le hu)
  linarith only [hm,mul_nonneg hp hy]

theorem active_lower (p : Params) (hw : w ∈ Icc (0:ℝ) 1) (hy : y ∈ Ioo (4/3:ℝ) (5/3)) :
    C.b/2 ≤ C.radius p w y := by
  have hu := mixture_bound hw (early.small_profile hy.1.le) (late.small_profile hy.1.le)
  have hm := (mul_le_mul_of_nonneg_right (C.weight_bounds p.2).2 (mixture_nonneg hw y)).trans
    (mul_le_mul_of_nonneg_left hu C.hd.le)
  have hd := mul_lt_mul_of_pos_right (C.delay_lower p.1) (show 0 < y by linarith [hy.1])
  rw [radius]
  linarith only [hm,hd,C.hdb,C.hd,mul_lt_mul_of_pos_left hy.2 C.b_pos]

theorem active_extension (p : Params) (hw : w ∈ Icc (0:ℝ) 1) (hy : y ∈ Ioo (4/3:ℝ) (5/3)) :
    C.extended p w y = C.radius p w y :=
  C.extended_eq ((by linarith [C.hd] : (C.b-C.d)/2 ≤ C.b/2).trans (C.active_lower p hw hy))

theorem active_slope (p : Params) (hy : y ∈ Ioo (4/3:ℝ) (5/3)) :
    |C.slope p y| ≤ C.b/4 := by
  have he := early.small_profile hy.1.le
  have hl := late.small_profile hy.1.le
  rw [slope,abs_mul]
  have ht : |late.profile y - early.profile y| ≤ 1/4 := abs_le.mpr
    ⟨by linarith [late.nonneg_profile y],by linarith [early.nonneg_profile y]⟩
  exact (mul_le_mul (abs_le.mpr (C.weight_bounds p.2)) ht (abs_nonneg _) C.hd.le).trans
    (by linarith [C.hdb])


def ceiling (p : Params) := C.b + 2 * |C.delay p.1| + C.d

theorem ceiling_pos (p : Params) : 0 < C.ceiling p :=
  add_pos (add_pos_of_pos_of_nonneg C.b_pos (by positivity)) C.hd

theorem active_upper (p : Params) (hw : w ∈ Icc (0:ℝ) 1) (hy : y ∈ Ioo (4/3:ℝ) (5/3)) :
    C.radius p w y ≤ C.ceiling p := by
  have hu := mixture_bound hw (early.small_profile hy.1.le) (late.small_profile hy.1.le)
  have hf := (mul_le_mul_of_nonneg_right (neg_le_neg (C.weight_bounds p.2).1)
    (mixture_nonneg hw y))
  rw [neg_neg] at hf
  have he := mul_le_mul (le_abs_self (C.delay p.1)) (show y ≤ 2 by linarith [hy.2])
    (show 0 ≤ y by linarith [hy.1]) (abs_nonneg _)
  unfold radius ceiling
  linarith only [he,hf,mul_le_mul_of_nonneg_left hu C.hd.le,C.hd]

theorem active_growth (p : Params) (hw : w ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hwv : w ≤ v) (hy : y ∈ Ioo (4/3:ℝ) (5/3)) :
    (v-w) * (C.b/4) ≤ v * C.radius p v y - w * C.radius p w y ∧
    (v-w) * (C.b/4) ≤ (1-w)*C.radius p w y - (1-v)*C.radius p v y := by
  have he := C.active_lower p hw hy
  have hs := abs_le.mp (C.active_slope p hy)
  have h₁ : C.b/4 ≤ C.radius p w y + v*C.slope p y := by
    nlinarith only [mul_le_mul_of_nonneg_left hs.1 hv.1,
      mul_le_mul_of_nonneg_left hv.2 C.b_pos.le,he]
  have h₂ : C.b/4 ≤ C.radius p w y - (1-v)*C.slope p y := by
    nlinarith only [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hv.2),
      mul_nonneg hv.1 C.b_pos.le,he]
  rw [C.affine_radius p w v y]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hwv)]
  · linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hwv)]


def rate (p : Params) := (C.b/4) / (2 * Real.sqrt (C.ceiling p))

theorem rate_pos (p : Params) : 0 < C.rate p :=
  div_pos (by linarith [C.b_pos]) (mul_pos two_pos (Real.sqrt_pos.mpr (C.ceiling_pos _)))

lemma sqrt_change (p : Params) {l r : ℝ} (hwv : w ≤ v)
    (hl : 0 ≤ l) (hu : r ≤ C.ceiling p) (hg : (v-w)*(C.b/4) ≤ r-l) :
    (v-w)*C.rate p ≤ Real.sqrt r - Real.sqrt l := by
  have he := mul_nonneg (sub_nonneg.mpr hwv) (show 0 ≤ C.b/4 by linarith [C.b_pos])
  have ht : l ≤ r := by linarith only [hg,he]
  have hr := hl.trans ht
  have hh : Real.sqrt l + Real.sqrt r ≤ 2 * Real.sqrt (C.ceiling p) := by
    linarith only [Real.sqrt_le_sqrt (ht.trans hu),Real.sqrt_le_sqrt hu]
  rw [rate,← mul_div_assoc,div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr (C.ceiling_pos p)))]
  exact hg.trans (by
    have ha := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (Real.sqrt_le_sqrt ht))
    linarith only [ha,Real.sq_sqrt hl,Real.sq_sqrt hr])

theorem root_growth (p : Params) (hw : w ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hwv : w ≤ v) (hy : y ∈ Ioo (4/3:ℝ) (5/3)) :
    (v-w)*C.rate p ≤
      Real.sqrt v * Real.sqrt (C.extended p v y) - Real.sqrt w * Real.sqrt (C.extended p w y) ∧
    (v-w)*C.rate p ≤
      Real.sqrt (1-w)*Real.sqrt (C.extended p w y) -
        Real.sqrt (1-v)*Real.sqrt (C.extended p v y) := by
  have hp := C.b_pos
  have hw₀ : 0 ≤ C.radius p w y := (half_pos hp).le.trans (C.active_lower p hw hy)
  have hv₀ : 0 ≤ C.radius p v y := (half_pos hp).le.trans (C.active_lower p hv hy)
  rw [C.active_extension p hw hy,C.active_extension p hv hy,
    ← Real.sqrt_mul hv.1,← Real.sqrt_mul hw.1,← Real.sqrt_mul (sub_nonneg.mpr hw.2),
    ← Real.sqrt_mul (sub_nonneg.mpr hv.2)]
  obtain ⟨h₁,h₂⟩ := C.active_growth p hw hv hwv hy
  exact ⟨C.sqrt_change p hwv (mul_nonneg hw.1 hw₀)
      ((mul_le_of_le_one_left hv₀ hv.2).trans (C.active_upper p hv hy)) h₁,
    C.sqrt_change p hwv (mul_nonneg (sub_nonneg.mpr hv.2) hv₀)
      ((mul_le_of_le_one_left hw₀ (sub_le_self _ hw.1)).trans (C.active_upper p hw hy)) h₂⟩

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
