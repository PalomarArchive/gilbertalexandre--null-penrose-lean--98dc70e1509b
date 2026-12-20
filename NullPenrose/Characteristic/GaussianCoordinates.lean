module

public import NullPenrose.Characteristic.GaussianPenrose

/-!
# Hemisphere coordinates for product normal derivatives

A displacement in the tangent plane is sent to the hemisphere by
orthogonal projection in reverse. The local inverse, the Jacobian and
its derivative at the origin are calculated explicitly. Only the
extension outside the coordinate disk uses a smooth cutoff.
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

namespace Normal

def root (p : Event) := Real.sqrt (Fid (1 - inner p p))
def N (y : Event) := horizontal y.2.2
def point (y p : Event) := y + p + (root p - 1) • N y
def coordinate (y z : Event) := proj y.2.2 (z-y)
def J (y p a : Event) := a + fderiv ℝ root p a • N y
def second (p a b : Event) := fderiv ℝ (fderiv ℝ root) p a b

lemma root_C3 : ContDiff ℝ 3 root :=
  ((smooth_Fid (k := 3)).comp (contDiff_const.sub
    (contDiff_dot contDiff_id.snd.snd contDiff_id.snd.snd))).sqrt (fun _ => (Fid_pos _).ne')

lemma smooth_d : ContDiff ℝ 2 (fderiv ℝ root) := root_C3.fderiv_right (by norm_num)
lemma smooth_dd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ root)) := smooth_d.fderiv_right (by norm_num)

lemma point_C3 (y : Event) : ContDiff ℝ 3 (point y) :=
  (contDiff_const.add contDiff_id).add ((root_C3.sub contDiff_const).smul contDiff_const)

lemma J_C2 (y a : Event) : ContDiff ℝ 2 (fun p => J y p a) :=
  contDiff_const.add ((smooth_d.clm_apply contDiff_const).smul contDiff_const)

lemma second_C1 (a b : Event) : ContDiff ℝ 1 (fun p => second p a b) :=
  (smooth_dd.clm_apply contDiff_const).clm_apply contDiff_const

lemma root_pos (p : Event) : 0 < root p := Real.sqrt_pos.mpr (Fid_pos _)
lemma root_zero : root 0 = 1 := by
  simp [root,inner,Fid_eq (show (1:ℝ)/2 ≤ 1 by norm_num)]

lemma point_zero (y : Event) : point y 0 = y := by simp [point,root_zero]

lemma point_angular (y p : Event) : (point y p).2.2 = p.2.2 + root p • y.2.2 := by
  simp only [point, Prod.snd_add, Prod.smul_snd, N, horizontal]
  rw [sub_smul, one_smul]
  abel

lemma disk {p : Event} (hp : inner p p ≤ 1 / 2) : root p ^ 2 = 1 - inner p p := by
  rw [root, Real.sq_sqrt (Fid_pos _).le, Fid_eq (by linarith)]

lemma point_mem {y p : Event} (hy : y.2.2 ∈ S2) (ht : Tan y.2.2 p)
    (hp : inner p p ≤ 1 / 2) : (point y p).2.2 ∈ S2 := by
  change _ ⬝ᵥ _ = 1
  change p.2.2 ⬝ᵥ y.2.2 = 0 at ht
  rw [point_angular]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    ht, dotProduct_comm y.2.2 p.2.2, show y.2.2 ⬝ᵥ y.2.2 = 1 from hy]
  have he := disk hp
  unfold inner at he
  nlinarith only [he]

lemma point_dot {y p : Event} (hy : y.2.2 ∈ S2) (ht : Tan y.2.2 p) :
    (point y p).2.2 ⬝ᵥ y.2.2 = root p := by
  change p.2.2 ⬝ᵥ y.2.2 = 0 at ht
  rw [point_angular,add_dotProduct,smul_dotProduct,ht,show y.2.2 ⬝ᵥ y.2.2 = 1 from hy]
  simp

lemma left {y p : Event} (hy : y.2.2 ∈ S2) (ht : Tan y.2.2 p) :
    coordinate y (point y p) = p := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [coordinate,proj,point,N,horizontal]
  · simp [coordinate,proj,point,N,horizontal]
  · simp only [coordinate, proj, Prod.snd_sub, tproj, sub_dotProduct, point_dot hy ht,
      show y.2.2 ⬝ᵥ y.2.2 = 1 from hy, sub_smul, one_smul]
    rw [point_angular]
    abel

lemma right {y z : Event} (hy : y.2.2 ∈ S2) (hz : z.2.2 ∈ S2)
    (hp : inner (coordinate y z) (coordinate y z) ≤ 1 / 2) (h : 0 < z.2.2 ⬝ᵥ y.2.2) :
    point y (coordinate y z) = z := by
  have hc : (coordinate y z).2.2 = z.2.2 - (z.2.2 ⬝ᵥ y.2.2) • y.2.2 := by
    simp only [coordinate, proj, Prod.snd_sub, tproj, sub_dotProduct,
      show y.2.2 ⬝ᵥ y.2.2 = 1 from hy, sub_smul, one_smul]
    abel
  have hr : root (coordinate y z) = z.2.2 ⬝ᵥ y.2.2 := by
    have hd := disk hp
    simp only [inner,hc,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      dotProduct_comm y.2.2 z.2.2, show y.2.2 ⬝ᵥ y.2.2 = 1 from hy,
      show z.2.2 ⬝ᵥ z.2.2 = 1 from hz] at hd
    nlinarith only [hd,h,root_pos (coordinate y z)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [point,coordinate,proj,N,horizontal]
  · simp [point,coordinate,proj,N,horizontal]
  · rw [point_angular,hc,hr,sub_add_cancel]

lemma near_disk {p : Event} (hp : inner p p < 1 / 2) :
    ∀ᶠ w in 𝓝 p, inner w w < 1 / 2 :=
  ((continuous_id.snd.snd.dotProduct continuous_id.snd.snd).continuousAt
    (x := p)).eventually (eventually_lt_nhds hp)

lemma root_diff {p : Event} (hp : inner p p < 1 / 2) (a : Event) :
    root p * fderiv ℝ root p a = -inner p a := by
  have h := derivative (root_C3.of_le (by norm_num)) p a
  have hd := hasDerivAt_dot (affine_deriv p a).snd.snd (affine_deriv p a).snd.snd
  have he : (fun t => root (affineLine p a t) * root (affineLine p a t)) =ᶠ[𝓝 0]
      (fun t => 1 - inner (affineLine p a t) (affineLine p a t)) := by
    filter_upwards [(affine_deriv p a).continuousAt.eventually (near_disk
      (show inner (affineLine p a 0) (affineLine p a 0) < 1/2 by rw [affine_zero]; exact hp))] with t ht
    exact (pow_two _).symm.trans (disk ht.le)
  have hh := (h.mul h).unique ((hd.const_sub 1).congr_of_eventuallyEq he)
  rw [affine_zero, dotProduct_comm a.2.2] at hh
  unfold inner
  linarith only [hh]

lemma zero_disk : inner 0 0 < 1 / 2 := by norm_num [inner]

lemma derivative_zero (a : Event) : fderiv ℝ root 0 a = 0 := by
  simpa [inner,root_zero] using root_diff zero_disk a

lemma second_zero (a b : Event) : second 0 a b = -inner a b := by
  have h := derivative (root_C3.of_le (by norm_num)) 0 a
  have hd := (derivative (smooth_d.of_le (by norm_num)) 0 a).clm_apply
    (hasDerivAt_const (0:ℝ) b)
  have hh := (hasDerivAt_dot (affine_deriv 0 a).snd.snd (hasDerivAt_const (0:ℝ) b.2.2)).neg
  have he : (fun t => root (affineLine 0 a t) * fderiv ℝ root (affineLine 0 a t) b) =ᶠ[𝓝 0]
      (fun t => -inner (affineLine 0 a t) b) := by
    filter_upwards [(affine_deriv 0 a).continuousAt.eventually (near_disk
      (show inner (affineLine 0 a 0) (affineLine 0 a 0) < 1/2 by
        rw [affine_zero]; exact zero_disk))] with t ht
    exact root_diff ht b
  have hk := (h.mul hd).unique (hh.congr_of_eventuallyEq he)
  simpa [affine_zero, derivative_zero, root_zero, second, inner] using hk

lemma J_zero (y a : Event) : J y 0 a = a := by simp [J,derivative_zero]

lemma point_deriv (y p a : Event) :
    HasDerivAt (fun t => point y (affineLine p a t)) (J y p a) 0 := by
  have hd := derivative (root_C3.of_le (by norm_num)) p a
  exact ((affine_deriv p a).const_add y).add ((hd.sub_const 1).smul_const (N y))

lemma J_eq (y p a : Event) : fderiv ℝ (point y) p a = J y p a :=
  (derivative ((point_C3 y).of_le (by norm_num)) p a).unique (point_deriv y p a)

lemma J_deriv (y p a b : Event) :
    HasDerivAt (fun t => J y (affineLine p a t) b) (second p a b • N y) 0 := by
  have hd := (derivative (smooth_d.of_le (by norm_num)) p a).clm_apply
    (hasDerivAt_const (0:ℝ) b)
  exact ((hd.smul_const (N y)).const_add b).congr_deriv (by simp [second])

end Normal

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
