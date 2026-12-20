module

public import NullPenrose.Uniformization.SachsGraphCommute

/-!
# The affine lapse and angular height

The tilted radius has affine derivative equal to the reciprocal
scale. Differentiating the angular gradient produces the logarithmic
speed gradient multiplied by the speed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.ShearedFit.Horizon.Gaussian
open Luminosity Ambient NullPenrose.Potential.Schauder

namespace SachsGraph

open Transport.Mixed (speed)
open Sobolev.ContinuousGradient

def β (D : Gauge) (O : Observer) (s : ℝ) := tgrad (fun y => Real.log (speed O D s y))

def Z (X : Fields) (D : Gauge) (O : Observer) (s : ℝ) (y : V3) :=
  inv X (D.tilted O s y) y (β D O s y)

variable {D : Gauge} {O : Observer} {s : ℝ} {x : Sph}

lemma slope (D : Gauge) (O : Observer) (hs : 0 ≤ s) (x : Sph) :
    logSlope O D.R s (pt x) =
      (D.tilted O s (pt x))⁻¹ • tgrad (D.tilted O s) (pt x) := by
  have hd := (D.tilted_smooth O hs).differentiable (by norm_num) (pt x)
  have hp := (D.tilted_positive O hs (pt x)).ne'
  have hr := (D.radius_smooth hs).differentiable (by norm_num) (pt x)
  have he : logSlope O D.R s (pt x) =
      tgrad (fun y => Real.log (D.tilted O s y)) (pt x) :=
    logSlope_eq O hr (D.radius_positive hs _) (pt_dot_self x)
  rw [he]
  ext i
  rw [← coordinate_dot (tgrad _ (pt x)) i,← tangent_pair,(hd.hasFDerivAt.log hp).fderiv,
    smul_apply,tangent_pair,coordinate_dot]
  rfl

lemma beta_smooth (D : Gauge) (O : Observer) (hs : 0 ≤ s) : ContDiff ℝ 1 (β D O s) := by
  refine contDiff_tgrad ?_
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  have hd := (D.scale_section O hs y).slice hs
  exact (hd.inv (D.scale_pos O s y).ne').log (inv_ne_zero (D.scale_pos O s y).ne')

lemma Z_smooth (X : Fields) (D : Gauge) (O : Observer) (hs : 0 ≤ s) :
    ContDiff ℝ 1 (Z X D O s) :=
  (pull_smooth (F := inv X) (inv_smooth X) ((D.tilted_smooth O hs).of_le
    (by norm_num))).clm_apply (beta_smooth D O hs)

lemma beta_tan (D : Gauge) (O : Observer) (s : ℝ) (x : Sph) :
    β D O s (pt x) ⬝ᵥ pt x = 0 :=
  tgrad_tan _ _ (pt_dot_self x)

lemma beta_pair (D : Gauge) (O : Observer) (hs : 0 ≤ s) {u : V3} (hu : u ⬝ᵥ pt x = 0) :
    β D O s (pt x) ⬝ᵥ u =
      -(O.b (pt x) ⬝ᵥ u) - fderiv ℝ (D.logLapse s) (pt x) u := by
  rw [β,← tangent_at _ hu]
  exact Transport.Mixed.gradient_drift O D hs hu

lemma speed_gradient (D : Gauge) (O : Observer) (hs : 0 ≤ s) (y u : V3) :
    fderiv ℝ (speed O D s) y (project y u) = speed O D s y * (β D O s y ⬝ᵥ u) := by
  rw [Transport.Mixed.log_derivative (Transport.Mixed.speed_diff O D hs y)
    (inv_ne_zero (D.scale_pos O s y).ne'),tangent_pair]
  rfl

lemma height_deriv (D : Gauge) (O : Observer) (hs : 0 < s) (y : V3) :
    HasDerivAt (fun t => tgrad (D.tilted O t) y) (speed O D s y • β D O s y) s := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have he (t : ℝ) : tgrad (D.tilted O t) y i =
      fderiv ℝ (D.tilted O t) y (project y (basis i)) := by
    rw [tangent_pair,coordinate_dot]
  have hd : HasDerivAt (fun t => fderiv ℝ (D.tilted O t) y (project y (basis i)))
      (fderiv ℝ (speed O D s) y (project y (basis i))) s :=
    D.tilted_gradient_deriv O hs _ _
  rw [speed_gradient D O hs.le,coordinate_dot] at hd
  simp only [he]
  exact hd

variable {X : Fields} {p : Ex} {a : ℝ} (Y : Smooth.Orders X) (h : X.Kinematics p a)

include Y h

lemma metric_ext {r : ℝ} (hr : a < r) {u v : V3}
    (hu : u ⬝ᵥ pt x = 0) (hv : v ⬝ᵥ pt x = 0)
    (he : metric X r (pt x) u = metric X r (pt x) v) : u = v := by
  obtain ⟨m,n,F⟩ := exists_dyad Y h hr x
  conv_lhs => rw [F.expand hu]
  conv_rhs => rw [F.expand hv]
  rw [F.symmetric m u,F.symmetric n u,F.symmetric m v,F.symmetric n v,he]

variable (hd : SkyFamily.Covers D O a) (hs : 0 ≤ s)

include hd hs

lemma Z_tan (x : Sph) : Z X D O s (pt x) ⬝ᵥ pt x = 0 :=
  (h.geometry Y x (hd.above hs x)).dual_tangent (beta_tan D O s x)

lemma Z_lower (x : Sph) :
    metric X (D.tilted O s (pt x)) (pt x) (Z X D O s (pt x)) = β D O s (pt x) :=
  (h.geometry Y x (hd.above hs x)).inverse (beta_tan D O s x)

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
