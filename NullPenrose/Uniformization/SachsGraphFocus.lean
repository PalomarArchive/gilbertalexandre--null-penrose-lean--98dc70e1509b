module

public import NullPenrose.Uniformization.SachsGraphCharge

/-!
# Cross-focusing on the affine graph

The graph Gauss equation, the variation of the pressure density
and the transformed normal connection combine pointwise. The radial
connection constraint cancels the remaining shear-divergence term.
This proves the affine cross-focusing equation on each interior leaf.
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

variable {X : Fields} {p : Ex} {a s : ℝ} {D : Gauge} {O : Observer}
    (Y : Smooth.Orders X) (h : X.Kinematics p a)
    (hd : SkyFamily.Covers D O a)

include h in
lemma connection_dot {r : ℝ} (hr : a < r) (x : Sph) (heq : Equations X r x) (V : V3) :
    wDot X r (pt x) ⬝ᵥ V =
      -((fun j => X.divShear r j (pt x)) ⬝ᵥ V) +
      tgrad (X.kappa r) (pt x) ⬝ᵥ V + current X r (pt x) ⬝ᵥ V -
      (2 / r) * (w X r (pt x) ⬝ᵥ V) := by
  have he := congrArg (fun z : V3 => z ⬝ᵥ V) (connection_eq h hr x heq)
  simp only [add_dotProduct,neg_dotProduct,smul_dotProduct,smul_eq_mul] at he
  exact eq_sub_of_add_eq he

include hd

theorem focusing_identity (hs : 0 ≤ s) (x : Sph) (heq : Equations X (D.tilted O s (pt x)) x)
    {u v : V3}
    (hg : D.tilted O s (pt x)^2 * Surface.gauss (D.screen O (Y.expansion h.solves) s) (pt x) u v =
      X.curvature (D.tilted O s (pt x)) x + Rest.divergence (flow X (D.tilted O s)) (pt x) +
      (fun j => X.divShear (D.tilted O s (pt x)) j (pt x)) ⬝ᵥ grad X (D.tilted O s) (pt x) -
      Rest.divergence (fun y => (D.tilted O s y)⁻¹ • grad X (D.tilted O s) y) (pt x)) :
    X.kappa (D.tilted O s (pt x)) (pt x) * rawPressure X (D.tilted O s) (pt x) +
        rawRate X D O s x =
      -(D.tilted O s (pt x) ^ 2) * Surface.gauss (D.screen O (Y.expansion h.solves) s) (pt x) u v +
        Rest.divergence (D.vector O (Y.expansion h.solves) s) (pt x) +
        D.cost O (Y.expansion h.solves) (Radiation.fromFields X) s x := by
  rw [neg_mul,hg,vector_div Y h hd hs x,cost_eq Y h hd hs x]
  simp only [rawPressure,rawRate,changeGrad,drift,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    connection_dot h (hd.above hs x) x heq,div_eq_mul_inv,← inv_pow]
  ring

theorem focus (hc : ContDiff ℝ 4 D.chart) (hcal : D.Calibrated O (Y.expansion h.solves))
    (heq : ∀ s, 0 < s → ∀ x : Sph, Equations X (D.tilted O s (pt x)) x) :
    D.Focus O (Y.expansion h.solves) (Radiation.fromFields X) := by
  intro s hs x
  obtain ⟨u,v,F,hg⟩ := screen_gauss Y h hd hs.le x
  exact ⟨u,v,F,(density_deriv Y h hd hc hcal hs x (heq s hs x)).congr_deriv
    (focusing_identity Y h hd hs.le x (heq s hs x) hg)⟩

end SachsGraph

namespace SkyFamily

theorem local_cross_above {X : Luminosity.Fields} {p : Ex} {a : ℝ}
    (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.SolvesAbove p C a)
    (d : Differentiated X) : LocalCross C O Y h.solves d := by
  let D := affine C O Y h.solves d
  have hd : Covers D O a := C.covers O d.toOrders.kappa h.below
  apply SachsGraph.focus Y h.toKinematics hd
    (C.chart O (S := Y.expansion h.solves) d.toOrders.kappa)
    (C.calibrated O (S := Y.expansion h.solves) d.toOrders.kappa)
  intro s hs x
  have hr := h.tilted O Y d hs.le x
  exact ⟨h.connection _ x hr,h.luminosity _ x hr⟩

theorem local_cross {X : Luminosity.Fields} {p : Ex} {a : ℝ}
    (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a)
    (d : Differentiated X) (ha : ∀ x : Sph, a < C.radius (pt x)) :
    LocalCross C O Y h d :=
  local_cross_above C O Y (h.above ha) d

end SkyFamily

end NullPenrose.Uniformization.Bondi.Rest.Affine
