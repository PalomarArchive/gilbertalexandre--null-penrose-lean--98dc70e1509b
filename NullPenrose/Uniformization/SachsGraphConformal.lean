module

public import NullPenrose.Uniformization.SachsGraphGradient

/-!
# Gauss curvature of a conformally scaled screen

For a normalized metric the tangential determinant is constant.
The trace-free first variation then converts the curvature change
under a variable scale to the divergence of the logarithmic gradient.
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

open NullPenrose.ShearedFit.Horizon

theorem Raised.scaled_gauss {x : Sph} {f : V3 → ℝ} {q : V3 → End3} {Y : V3 → V3} {u v : V3}
    (H : Raised q f Y) (F : Dyad x (q (pt x)) u v) (hp : 0 < f (pt x))
    (ht : ∀ b, dQ q b v v (pt x) = -dQ q b u u (pt x)) :
    f (pt x)^2 * Surface.gauss (scaled f q) (pt x) ((f (pt x))⁻¹ • u) ((f (pt x))⁻¹ • v) =
      curvature q (pt x) u v - Rest.divergence (fun y => (f y)⁻¹ • Y y) (pt x) := by
  rw [(scaled_angular H.smooth H.metric).rescaled hp F rfl,
    div_divide (H.smooth.differentiable (by norm_num) _) hp.ne'
      (H.diff.differentiable one_ne_zero _) (H.tangent x),H.divergence F,H.norm F]
  simp only [curvature,principal,pairTerm,lowerTerm,scaled_ddQ H.smooth H.metric F.hu F.hv F.hu,
    scaled_ddQ H.smooth H.metric F.hv F.hu F.hv,scaled_ddQ H.smooth H.metric F.hu F.hv F.hv,
    scaled_ddQ H.smooth H.metric F.hv F.hu F.hu,scaled_koszul H.smooth H.metric,
    F.huu,F.hvv,F.huv,F.hvu]
  simp only [koszul,H.metric.D_symm x u v u,H.metric.D_symm x v v u,ht]
  field_simp
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
