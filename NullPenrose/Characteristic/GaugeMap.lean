module

public import NullPenrose.Characteristic.GaugeShift

/-!
# A spacetime map realizing the normalized horizon

A quadratic transverse jet suffices for the coordinate conditions.
The angular chart returns this prescribed jet to the sphere and
gives an actual smooth map in a neighborhood of the entire horizon.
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

namespace Input

variable (I : Input)

open Gaussian.Normal

def step (z : Base) (u : ℝ) : Event := u • I.n z + (u ^ 2 / 2) • I.acceleration z
def velocity (z : Base) (u : ℝ) : Event := I.n z + u • I.acceleration z

lemma step_C4 : ContDiff ℝ 4 (fun y : Event => I.step (foot y) y.2.1) := by
  have hf : ContDiff ℝ 4 foot := contDiff_fst.prodMk contDiff_snd.snd
  exact (contDiff_snd.fst.smul (I.n_C4.comp hf)).add
    (((contDiff_snd.fst.pow 2).div_const _).smul (I.acceleration_C4.comp hf))

lemma step_zero (z : Base) : I.step z 0 = 0 := by simp [step]
lemma velocity_zero (z : Base) : I.velocity z 0 = I.n z := by simp [velocity]

lemma step_tan {z : Base} (hx : z.2 ∈ S2) (u : ℝ) : Tan (I.φ z.2) (I.step z u) := by
  unfold Tan
  simp only [step,Prod.snd_add,Prod.smul_snd,add_dotProduct,smul_dotProduct,
    show (I.n z).2.2 ⬝ᵥ I.φ z.2 = 0 from n_tan hx,
    show (I.acceleration z).2.2 ⬝ᵥ I.φ z.2 = 0 from acceleration_tan hx,smul_zero,add_zero]

lemma step_deriv (z : Base) (u : ℝ) : HasDerivAt (I.step z) (I.velocity z u) u := by
  have h := hasDerivAt_id' u
  exact ((h.smul_const (I.n z)).add (((h.pow 2).div_const 2).smul_const
    (I.acceleration z))).congr_deriv (by norm_num [velocity])

lemma velocity_deriv (z : Base) (u : ℝ) :
    HasDerivAt (I.velocity z) (I.acceleration z) u :=
  (((hasDerivAt_id' u).smul_const (I.acceleration z)).const_add (I.n z)).congr_deriv
    (one_smul ℝ _)

def map : Change where
  f y := point (I.center (foot y)) (I.step (foot y) y.2.1)
  smooth := by
    have hf : ContDiff ℝ 4 foot := contDiff_fst.prodMk contDiff_snd.snd
    have hc := (I.center_C5.of_le (by norm_num)).comp hf
    have hn : ContDiff ℝ 4 (fun y => N (I.center (foot y))) :=
      contDiff_const.prodMk (contDiff_const.prodMk hc.snd.snd)
    have hr : ContDiff ℝ 4 root :=
      ((smooth_Fid (k := 4)).comp (contDiff_const.sub
        (contDiff_dot contDiff_id.snd.snd contDiff_id.snd.snd))).sqrt (fun _ => (Fid_pos _).ne')
    exact (hc.add I.step_C4).add (((hr.comp I.step_C4).sub contDiff_const).smul hn)

lemma map_center (z : Base) : I.map.f (atH z) = I.center z := by
  change point (I.center z) (I.step z 0) = _
  rw [I.step_zero,point_zero]

lemma map_at {z : Base} (hx : z.2 ∈ S2) : I.map.At (atH z) := by
  refine ⟨hx,?_⟩
  have ht : Tendsto (fun y : Event => I.step (foot y) y.2.1) (𝓝 (atH z)) (𝓝 0) := by
    have he := I.step_C4.continuous.continuousAt (x := atH z)
    change Tendsto _ _ (𝓝 (I.step z 0)) at he
    rwa [I.step_zero] at he
  filter_upwards [ht.eventually (near_disk zero_disk)] with p hp h
  exact point_mem (y := I.center (foot p)) (I.sky h) (I.step_tan (z := foot p) h _) hp.le

lemma map_vertical (z : Base) (u : ℝ) :
    I.map.f (affineLine (atH z) other u) = point (I.center z) (I.step z u) := by
  change point (I.center (foot _)) (I.step (foot _) _) = _
  simp [affineLine,atH,foot,other]

lemma map_axis (z : Base) (a : Event) (u : ℝ) :
    I.map.f (affineLine (atH z) (atH (foot a)) u) = I.center (axis z (foot a) u) := by
  rw [show affineLine (atH z) (atH (foot a)) u = atH (axis z (foot a) u) by
    simp [affineLine,axis,atH],I.map_center]

lemma push_other (z : Base) (u : ℝ) :
    I.map.D (affineLine (atH z) other u) other = J (I.center z) (I.step z u) (I.velocity z u) := by
  have hl : HasDerivAt (affineLine (atH z) other) other u :=
    (((hasDerivAt_id' u).smul_const other).const_add (atH z)).congr_deriv (one_smul ℝ _)
  have hd := (I.map.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt u hl
  have hp := ((point_C3 (I.center z)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt u
    (I.step_deriv z u)
  rw [J_eq] at hp
  exact hd.unique (hp.congr_of_eventuallyEq (Eventually.of_forall fun t => I.map_vertical z t))

lemma derivative_other (z : Base) : I.map.D (atH z) other = I.n z := by
  have h := I.push_other z 0
  rwa [affine_zero,I.step_zero,I.velocity_zero,J_zero] at h

lemma derivative_axis (z : Base) (a : Event) : I.map.D (atH z) (atH (foot a)) = I.E z a := by
  have hp := (I.label.differentiable (by norm_num) z.2).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (axis_deriv z (foot a)).snd (by rw [axis_zero])
  have ht := along (I.τ_C5.of_le (by norm_num)) z (foot a)
  exact (I.map.line _ _).unique
    ((ht.prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk hp)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => I.map_axis z a t))

lemma derivative_eq (z : Base) (a : Event) : I.map.D (atH z) a = I.L z a := by
  have he : a = atH (foot a) + a.2.1 • other := by simp [atH,foot,other]
  conv_lhs => rw [he]
  rw [map_add,map_smul,I.derivative_axis,I.derivative_other]
  rfl

lemma second_other (z : Base) : I.map.H (atH z) other other =
    I.acceleration z - inner (I.n z) (I.n z) • N (I.center z) := by
  have hr := (smooth_d.differentiable (by norm_num) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (I.step_deriv z 0) (I.step_zero z).symm
  have hv := I.velocity_deriv z 0
  have hd := hv.add ((hr.clm_apply hv).smul_const (N (I.center z)))
  have he := I.map.line_derivative (atH z) other other
  refine he.unique ((hd.congr_of_eventuallyEq (Eventually.of_forall fun t => I.push_other z t)).congr_deriv ?_)
  simp only [Function.comp_apply, I.step_zero, I.velocity_zero,derivative_zero,
    show fderiv ℝ (fderiv ℝ root) 0 (I.n z) (I.n z) = -inner (I.n z) (I.n z)
      from second_zero _ _,add_zero,neg_smul,sub_eq_add_neg]

lemma second_ell (z : Base) : I.map.H (atH z) ell ell = radial I.α z • ell := by
  have hd := (along (I.α_C5.of_le (by norm_num)) z (1,0)).smul_const ell
  apply (I.map.line_derivative (atH z) ell ell).unique
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [show affineLine (atH z) ell t = atH (axis z (1,0) t) by
    simp [affineLine,axis,atH,ell],I.derivative_eq,I.L_ell]

end Input

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
