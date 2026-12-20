module

public import NullPenrose.Uniformization.SachsCylinderConnection

/-!
# Connection, outgoing shape and incoming form on the measured screen
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Foliation

open Jet
open Sachs.Metric (Dir Label)

variable {D : Cylinder} {a r : ℝ} {X : Fields} {L : D.Foliation a}

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma speed_rate (x : Sph) (i : Idx) :
    d (dir (some i)) (L.frame .out) (r,pt x) =
      fderiv ℝ (L.speed r) (pt x) (project (pt x) (basis i)) • ell := by
  have hs := ((L.lapse r hr).differentiable one_ne_zero (pt x)).hasFDerivAt.smul_const ell
  rw [Jet.trace i r x ((H.joint.frame_one .out).differentiable one_ne_zero _),
    funext (H.joint.out hr),AngularFrame.D_trace i x hs.differentiableAt,hs.fderiv]
  rfl

lemma lower_connection (x : Sph) (i : Idx) :
    L.lowerFrame (some i) .out .inward (r,pt x) = -(X.w i).atPoint r x := by
  have he := H.connection r hr x (basis i)
  rw [Sobolev.ContinuousGradient.coordinate_dot] at he
  rw [lowerFrame,symbol,Jet.form,Jet.lower,H.speed_rate hr,H.joint.out hr,
    show d (dir (some i)) L.chart = L.frame (.axis i) from rfl,H.joint.axis hr,he,
    torsion,neg_neg]
  rfl

lemma lower_incoming (x : Sph) (i j : Idx) :
    L.lowerFrame (some i) (.axis j) .inward (r,pt x) = -L.incomingForm r x i j := by
  rw [incomingForm,H.swap_in hr,neg_neg]

lemma angular_rate (x : Sph) (i j : Idx) :
    d (dir none) (L.gram (.axis i) (.axis j)) (r,pt x) =
      2 * r * (X.g i j).atPoint r x + r ^ 2 * (X.g.dot i j).atPoint r x := by
  have hf := (H.joint.gram_cont (.axis i) (.axis j)).differentiable one_ne_zero (r,pt x)
  apply (Jet.radial r (pt x) hf).unique
  have hd : HasDerivAt (fun t : ℝ => t^2) (2*r) r := by simpa using (hasDerivAt_pow 2 r)
  exact (hd.mul ((X.g i j).point_deriv r x)).congr_of_eventuallyEq
    ((lt_mem_nhds hr).mono fun t ht => H.angular ht x i j)

lemma lower_outgoing (x : Sph) (i j : Idx) :
    L.lowerFrame (some i) .out (.axis j) (r,pt x) = (product X).outgoing r x i j := by
  have he := H.angular_rate hr x i j
  rw [H.gram_rate,H.torsion_radial,H.torsion_radial,H.outgoing_symm hr x j i] at he
  rw [Sachs.Metric.outgoing,product_slice]
  linarith only [he]

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
