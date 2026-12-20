module

public import NullPenrose.Uniformization.SachsGraphPrincipal

/-!
# Gauss curvature on an arbitrary tilted cut

The correction to the luminosity-sphere curvature is a sum of two
divergence contributions from the shear and a conformal Laplacian.
The frame in the formula is orthonormal for the physical screen.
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

variable {X : Fields} {p : Ex} {a : ℝ} {x : Sph} {u v : V3} {f : V3 → ℝ}
    (Y : Smooth.Orders X) (h : X.Kinematics p a)

include Y h

theorem pull_curvature (hf : ContDiff ℝ 2 f) (hr : ∀ z : Sph, a < f (pt z))
    (F : Dyad x (metric X (f (pt x)) (pt x)) u v) :
    curvature (pull (metric X) f) (pt x) u v =
      X.curvature (f (pt x)) x + Rest.divergence (flow X f) (pt x) +
      (fun j => X.divShear (f (pt x)) j (pt x)) ⬝ᵥ grad X f (pt x) := by
  rw [angular_curvature Y h (hr x) F,curvature,curvature,
    pull_pairTerm Y h hf hr F,pull_principal Y h hf hr F]
  ring

theorem cut_gauss (hf : ContDiff ℝ 2 f) (hr : ∀ z : Sph, a < f (pt z))
    (hp : 0 < f (pt x)) :
    ∃ u v, Surface.Pair (scaled f (pull (metric X) f)) (pt x) u v ∧
      f (pt x)^2 * Surface.gauss (scaled f (pull (metric X) f)) (pt x) u v =
      X.curvature (f (pt x)) x + Rest.divergence (flow X f) (pt x) +
      (fun j => X.divShear (f (pt x)) j (pt x)) ⬝ᵥ grad X f (pt x) -
      Rest.divergence (fun y => (f y)⁻¹ • grad X f y) (pt x) := by
  obtain ⟨u,v,F⟩ := exists_dyad Y h (hr x) x
  refine ⟨_,_,F.as_pair hp rfl,?_⟩
  rw [(raised Y h hf hr).scaled_gauss F hp (pull_trace Y h hf hr F),
    pull_curvature Y h hf hr F]

theorem screen_gauss {D : Gauge} {O : Observer} {s : ℝ} (hd : SkyFamily.Covers D O a)
    (hs : 0 ≤ s) (x : Sph) :
    ∃ u v, Surface.Pair (D.screen O (Y.expansion h.solves) s) (pt x) u v ∧
      D.tilted O s (pt x)^2 * Surface.gauss (D.screen O (Y.expansion h.solves) s) (pt x) u v =
      X.curvature (D.tilted O s (pt x)) x + Rest.divergence (flow X (D.tilted O s)) (pt x) +
      (fun j => X.divShear (D.tilted O s (pt x)) j (pt x)) ⬝ᵥ grad X (D.tilted O s) (pt x) -
      Rest.divergence (fun y => (D.tilted O s y)⁻¹ • grad X (D.tilted O s) y) (pt x) :=
  cut_gauss Y h (D.tilted_smooth O hs) (hd.above hs) (D.tilted_positive O hs _)

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
