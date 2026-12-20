module

public import NullPenrose.Uniformization.BondiRNMetric
public import NullPenrose.Characteristic.CoordinateCovariance

/-!
# The Reissner–Nordström metric in a sphere-valued chart

A global smooth extension of the metric allows the Gaussian coordinate
jet calculus on the full exterior, including the horizon. The modification
of the radial potential stays strictly inside the outer horizon.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

open Horizon Horizon.Gaussian NullPenrose.Characteristic
open Collar (ell other horizontal Tan)
open Horizon.Gaussian.Normal (N)
open scoped ContDiff

namespace Ambient

variable {a : ℝ} {y : Event} {T : Tetrad}

def lapse (θ : Voltage) (a r : ℝ) := f θ a (a * Fid (r / a))

lemma lapse_eq (θ : Voltage) (ha : 0 < a) (hr : a / 2 ≤ r) : lapse θ a r = f θ a r := by
  rw [lapse,Fid_eq ((le_div_iff₀ ha).mpr (by linarith))]
  field_simp

lemma lapse_smooth (θ : Voltage) (ha : 0 < a) : ContDiff ℝ ∞ (lapse θ a) := by
  have hh : ContDiff ℝ ∞ (fun r : ℝ => a * Fid (r / a)) :=
    contDiff_const.mul (smooth_Fid.comp (contDiff_id.div_const a))
  have hq : ContDiff ℝ ∞ (fun r : ℝ => a / (a * Fid (r / a))) :=
    contDiff_const.div hh (fun _ => (mul_pos ha (Fid_pos _)).ne')
  exact (contDiff_const.sub hq).mul (contDiff_const.sub (contDiff_const.mul hq))

def ang (x : V3) (b c : Event) :=
  inner b c - (x ⬝ᵥ b.2.2) * (x ⬝ᵥ c.2.2)

def coef (θ : Voltage) (a : ℝ) (y b c : Event) :=
  -lapse θ a y.2.1 * b.1 * c.1 - b.1 * c.2.1 - b.2.1 * c.1 +
    y.2.1^2 * ang y.2.2 b c

lemma coef_symm (θ : Voltage) (a : ℝ) (y b c : Event) :
    coef θ a y b c = coef θ a y c b := by
  rw [coef,coef,ang,ang,inner_symm]
  ring

def atPoint (θ : Voltage) (a : ℝ) (y : Event) : Form :=
  form (coef θ a y) (coef_symm θ a y)
    (by intros; simp only [coef,ang,Gaussian.inner,Prod.fst_add,Prod.snd_add,add_dotProduct,dotProduct_add];ring)
    (by intros; simp only [coef,ang,Gaussian.inner,Prod.smul_fst,Prod.smul_snd,
      smul_dotProduct,dotProduct_smul,smul_eq_mul];ring)

lemma atPoint_smooth (θ : Voltage) (ha : 0 < a) :
    ContDiff ℝ ∞ (atPoint θ a) := by
  apply contDiff_clm_apply_iff.mpr
  intro b
  apply contDiff_clm_apply_iff.mpr
  intro c
  change ContDiff ℝ ∞ (fun y => coef θ a y b c)
  have hg (d : Event) : ContDiff ℝ ∞ (fun y : Event => y.2.2 ⬝ᵥ d.2.2) :=
    contDiff_dot (contDiff_snd.comp contDiff_snd) contDiff_const
  have hl := lapse_smooth θ ha
  unfold coef ang
  fun_prop

def raw (θ : Voltage) (ha : 0 < a) : Raw where
  g := atPoint θ a
  smooth := (atPoint_smooth θ ha).of_le (by simp)
  symm _ _ _ := coef_symm ..
  normal y hx c := by
    change coef _ _ _ _ _ = _
    simp [coef,ang,Gaussian.inner,horizontal,show y.2.2 ⬝ᵥ y.2.2 = 1 from hx]

lemma metric_eq (θ : Voltage) (ha : 0 < a) (hr : a / 2 ≤ y.2.1) {b c : Event}
    (hb : Tan y.2.2 b) : (raw θ ha).g y b c = metric θ a y.2.1 b c := by
  change coef _ _ _ _ _ = _
  simp [coef,lapse_eq θ ha hr,metric,ang,Gaussian.inner,dotProduct_comm y.2.2 b.2.2,
    show b.2.2 ⬝ᵥ y.2.2 = 0 from hb]

def speed (θ : Voltage) (a r : ℝ) := k θ a r * r

def acceleration (θ : Voltage) (a r : ℝ) :=
  -2 * mass2 θ a / r^3 + 6 * charge θ a ^ 2 / r^4

lemma speed_deriv (θ : Voltage) (a : ℝ) (hr : 0 < r) :
    HasDerivAt (speed θ a) (acceleration θ a r) r := by
  have h := hasDerivAt_id' r
  have hl := (hasDerivAt_const r (mass2 θ a)).div (h.pow 3) (pow_ne_zero _ hr.ne')
  have hm := (hasDerivAt_const r (2 * charge θ a ^ 2)).div (h.pow 4) (pow_ne_zero _ hr.ne')
  refine ((hl.sub hm).mul h).congr_deriv ?_
  unfold acceleration
  simp only [Pi.pow_apply,Pi.div_apply,Pi.sub_apply]
  field_simp
  ring

lemma radius_line (y A : Event) :
    HasDerivAt (fun t => (affineLine y A t).2.1) A.2.1 0 := by
  simpa [affineLine] using (((hasDerivAt_id' (0:ℝ)).mul_const A.2.1).const_add y.2.1)

lemma angular_line (y A B : Event) :
    HasDerivAt (fun t => (affineLine y A t).2.2 ⬝ᵥ B.2.2) (Gaussian.inner A B) 0 := by
  simpa [affineLine,add_dotProduct,smul_dotProduct,Gaussian.inner] using
    (((hasDerivAt_id' (0:ℝ)).mul_const (A.2.2 ⬝ᵥ B.2.2)).const_add (y.2.2 ⬝ᵥ B.2.2))

lemma lapse_deriv (θ : Voltage) (ha : 0 < a) (hr : a / 2 < y.2.1) (A : Event) :
    HasDerivAt (fun t => lapse θ a (affineLine y A t).2.1)
      (speed θ a y.2.1 * A.2.1) 0 := by
  have hf : HasDerivAt (lapse θ a) (speed θ a y.2.1) (affineLine y A 0).2.1 := by
    rw [affine_zero]
    apply (f_diff_R θ a ((half_pos ha).trans hr)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hr] with r h
    exact lapse_eq θ ha h.le
  exact HasDerivAt.comp (h := fun t => (affineLine y A t).2.1) 0 hf (radius_line y A)

def angD (x : V3) (A B C : Event) :=
  -(Gaussian.inner A B * (x ⬝ᵥ C.2.2) + (x ⬝ᵥ B.2.2) * Gaussian.inner A C)

lemma ang_deriv (y A B C : Event) :
    HasDerivAt (fun t => ang (affineLine y A t).2.2 B C) (angD y.2.2 A B C) 0 := by
  simpa only [affine_zero,angD] using!
    (((angular_line y A B).mul (angular_line y A C)).const_sub (Gaussian.inner B C))

lemma first (θ : Voltage) (ha : 0 < a) (hr : a / 2 < y.2.1) (A B C : Event) :
    (raw θ ha).d y A B C =
      -(speed θ a y.2.1 * A.2.1) * B.1 * C.1 +
      (2*y.2.1 * A.2.1 * ang y.2.2 B C + y.2.1 ^ 2 * angD y.2.2 A B C) := by
  have hf := ((((lapse_deriv θ ha hr A).neg.mul_const B.1).mul_const C.1).sub_const
    (B.1 * C.2.1)).sub_const (B.2.1 * C.1)
  have hg := ((radius_line y A).pow 2).mul (ang_deriv y A B C)
  refine ((raw θ ha).first y A B C).unique ((hf.add hg).congr_deriv ?_)
  simp [affine_zero]

lemma ang_of_tan (x : V3) {A : Event} (hA : Tan x A) (B : Event) :
    ang x A B = Gaussian.inner A B := by
  simp [ang,dotProduct_comm x A.2.2,show A.2.2 ⬝ᵥ x = 0 from hA]

lemma angD_of_tan (x : V3) (A : Event) {B C : Event} (hB : Tan x B) (hC : Tan x C) :
    angD x A B C = 0 := by
  simp [angD,dotProduct_comm x B.2.2,dotProduct_comm x C.2.2,
    show B.2.2 ⬝ᵥ x = 0 from hB,show C.2.2 ⬝ᵥ x = 0 from hC]

lemma first_tan (θ : Voltage) (ha : 0 < a) (hr : a / 2 < y.2.1)
    (A : Event) {B C : Event} (hB : Tan y.2.2 B) (hC : Tan y.2.2 C) :
    (raw θ ha).d y A B C = -(speed θ a y.2.1 * A.2.1) * B.1 * C.1 +
      2*y.2.1 * A.2.1 * Gaussian.inner B C := by
  simp only [first θ ha hr,ang_of_tan _ hB,angD_of_tan _ _ hB hC,mul_zero,add_zero]

lemma second_tan (θ : Voltage) (ha : 0 < a) (hr : a / 2 < y.2.1)
    (A B : Event) {C D : Event} (hC : Tan y.2.2 C) (hD : Tan y.2.2 D) :
    (raw θ ha).dd y A B C D =
      -(acceleration θ a y.2.1 * A.2.1 * B.2.1) * C.1 * D.1 +
      (2*A.2.1 * B.2.1 * Gaussian.inner C D + y.2.1^2 *
        -(Gaussian.inner B C * Gaussian.inner A D + Gaussian.inner A C * Gaussian.inner B D)) := by
  have hl := radius_line y A
  have he : ∀ᶠ t in 𝓝 (0:ℝ), a/2 < (affineLine y A t).2.1 :=
    hl.continuousAt.eventually (lt_mem_nhds (by simpa only [affine_zero] using hr))
  have hf := HasDerivAt.comp (h := fun t => (affineLine y A t).2.1) 0
    (speed_deriv θ a ((half_pos ha).trans (he.self_of_nhds))) hl
  have hg := ((((hf.mul_const B.2.1).neg).mul_const C.1).mul_const D.1)
  have hh := ((hl.const_mul 2).mul_const B.2.1).mul (ang_deriv y A C D)
  have hi := (((angular_line y A D).const_mul (Gaussian.inner B C)).add
    ((angular_line y A C).mul_const (Gaussian.inner B D))).neg
  have hj := (hl.pow 2).mul hi
  refine ((raw θ ha).second y A B C D).unique
    (((hg.add (hh.add hj)).congr_of_eventuallyEq ?_).congr_deriv ?_)
  · filter_upwards [he] with t ht
    exact first θ ha ht B C D
  simp [affine_zero,ang_of_tan _ hC,angD_of_tan _ _ hC hD,dotProduct_comm y.2.2 C.2.2,
    dotProduct_comm y.2.2 D.2.2,show C.2.2 ⬝ᵥ y.2.2 = 0 from hC,
    show D.2.2 ⬝ᵥ y.2.2 = 0 from hD]
end Ambient

end Exterior

end NullPenrose.ShearedFit.RN
