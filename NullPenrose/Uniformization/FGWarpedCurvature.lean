module

public import NullPenrose.Uniformization.FGWarpedConnection


/-!
# Angular and mixed Riemann components on an affine spherical sheet

These are direct contractions of the metric derivatives in the Gaussian
curvature definition. No field equations are imposed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd.Warped


open Collar (tan_ell tan_other)

namespace Block
variable (P : Block) {z : Base} {u v x w : V3}

lemma curvature_angular (hu : Tan z.2 (horizontal u)) (hv : Tan z.2 (horizontal v)) :
    P.raw.R (atH z) (horizontal u) (horizontal v)
      (horizontal u) (horizontal v) (horizontal v) (horizontal u) =
      (P.Q (z.1,0) + d P.Q ell (z.1,0)*d P.Q other (z.1,0)/2) *
        ((u ⬝ᵥ u)*(v ⬝ᵥ v) - (u ⬝ᵥ v)^2) := by
  rw [Raw.R_formula]
  simp only [Raw.contraction,P.G_angular,P.angular,P.K_angular,
    hu,hv,tan_ell,tan_other,d_horizontal]
  simp only [ddh,Gaussian.inner,horizontal,dotProduct_comm v u]
  ring

lemma curvature_ll (hu : Tan z.2 (horizontal u)) (hv : Tan z.2 (horizontal v))
    (hx : Tan z.2 (horizontal x)) :
    P.raw.R (atH z) (horizontal u) (horizontal v)
      ell (horizontal x) ell (horizontal x) =
      dd P.Q ell ell (z.1,0) * (x ⬝ᵥ x) / 2 -
      d P.Q ell (z.1,0)^2 * ((x ⬝ᵥ u)^2 + (x ⬝ᵥ v)^2) / 4 := by
  rw [Raw.R_formula]
  simp only [Raw.contraction,P.G_angular,P.G_angular',P.G_axis,P.angular,
    P.K_ll,P.K_angular_ell,P.K_ell_angular,hu,hv,hx,tan_ell,tan_other]
  simp [ddh,Gaussian.inner,horizontal,ell,other]
  ring

lemma curvature_ln (hu : Tan z.2 (horizontal u)) (hv : Tan z.2 (horizontal v))
    (hx : Tan z.2 (horizontal x)) :
    P.raw.R (atH z) (horizontal u) (horizontal v)
      ell (horizontal x) other (horizontal x) =
      dd P.Q ell other (z.1,0) * (x ⬝ᵥ x) / 2 -
      d P.Q ell (z.1,0)*d P.Q other (z.1,0) * ((x ⬝ᵥ u)^2 + (x ⬝ᵥ v)^2) / 4 := by
  rw [Raw.R_formula]
  simp only [Raw.contraction,P.G_angular,P.G_angular',P.G_axis,P.angular,
    P.K_ln,P.K_angular_other,P.K_ell_angular,hu,hv,hx,tan_ell,tan_other]
  simp [ddh,Gaussian.inner,horizontal,ell,other]
  ring

lemma curvature_mixed (hu : Tan z.2 (horizontal u)) (hv : Tan z.2 (horizontal v))
    (hx : Tan z.2 (horizontal x)) (hw : Tan z.2 (horizontal w)) :
    P.raw.R (atH z) (horizontal u) (horizontal v)
      (horizontal x) ell (horizontal w) (horizontal x) = 0 := by
  rw [Raw.R_formula]
  simp only [Raw.contraction,P.G_angular,P.G_angular',P.angular,P.K_angular,
    P.K_ell_angular,hu,hv,hx,hw,tan_ell,tan_other,d_horizontal]
  simp [ddh,Gaussian.inner,horizontal,ell,other]

lemma curvature_null (hu : Tan z.2 (horizontal u)) (hv : Tan z.2 (horizontal v))
    (hw : Tan z.2 (horizontal w)) :
    P.raw.R (atH z) (horizontal u) (horizontal v) ell (horizontal w) ell other = 0 := by
  rw [Raw.R_formula]
  simp only [Raw.contraction,P.G_angular,P.G_axis,P.angular,P.K_ll,P.K_ln,
    hu,hv,hw,tan_ell,tan_other]
  simp [ddh,Gaussian.inner,horizontal,ell,other]

end Block
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
