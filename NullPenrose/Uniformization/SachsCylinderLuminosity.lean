module

public import NullPenrose.Uniformization.SachsCylinderEinstein

/-!
# The luminosity constraint in scalar form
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

lemma raised_connection (x : Sph) (i : Idx) :
    W X r x i = Ambient.up (X.g.atRadius r) (X.w.atRadius r) i (pt x) / r ^ 2 :=
  (product X).liftForm_eq _ _ (X.w.atRadius r) i (H.w_normal hr x)

lemma connection_sq (x : Sph) : squareW X r x = X.square X.w r x / r ^ 2 := by
  simp only [squareW,H.raised_connection hr,Fields.square,mul_div_assoc,Finset.sum_div]

lemma D_raised (x : Sph) (i l : Idx) :
    AngularFrame.D i (fun y => W X r y l) x =
      Sobolev.tangentD i (Ambient.up (X.g.atRadius r) (X.w.atRadius r) l) (pt x) / r ^ 2 := by
  let s := Sobolev.scale Sachs.exponent
  let u := Ambient.up (X.g.atRadius r) (X.w.atRadius r) l
  have hw : TangentForm (X.w.atRadius r) := ⟨X.w.regular r,H.w_normal hr⟩
  have hc : ContDiff ℝ 1 u := up_cont (X.g.sky_extends Sachs.exponent r) hw l
  have he : (fun y => W X r y l) = fun y => (fun z => u z / r ^ 2) (pt y) :=
    funext fun y => H.raised_connection hr y l
  rw [he,AngularFrame.D_trace i x ((hc.div_const _).differentiable one_ne_zero _)]
  simp only [div_eq_mul_inv,Sobolev.tangentD]
  rw [fderiv_mul_const (hc.differentiable one_ne_zero _)]
  simp [u,mul_comm]

lemma divergence (x : Sph) : divW X r x = X.div r x / r ^ 2 := by
  have he (i l : Idx) : nablaW X r x i l =
      derivativeUp (X.g.atRadius r) (X.w.atRadius r) i l x / r ^ 2 := by
    rw [nablaW,H.D_raised hr]
    simp only [H.raised_connection hr,Sachs.Metric.Γ,derivativeUp,product_slice,
      mul_div_assoc,add_div,Finset.sum_div]
  simp only [divW,he,Fields.div,Ambient.divergence,Finset.sum_div]

theorem luminosity_equation (x : Sph) :
    X.z.dot.atPoint r x + X.kappa r (pt x) * X.z.atPoint r x =
      1 - X.curvature r x + X.div r x + X.square X.w r x + r * X.kappa r (pt x) +
        r ^ 2 * X.e.atPoint r x := by
  have he : X.z.atPoint r x = r ^ 2 * X.pressure.atPoint r x + r := rfl
  rw [Sachs.Metric.Restriction.z_dot,he,(H.readings hr x).2.1,H.einstein_LN hr,
    H.divergence hr,H.connection_sq hr,H.kappa hr,Fields.curvature,product_slice]
  have hp := H.radius hr
  field_simp
  ring

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
