module

public import NullPenrose.Uniformization.SachsGraphVectorDiv

/-!
# The affine source term

The square of a trace-free self-adjoint operator on the screen is
scalar. Its contribution to the connection norm combines with the
outgoing matter term to give the non-affinity divided by radius.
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

lemma norm_sum (g : End3) (W V H Z : V3) (d : ℝ)
    (hs : ∀ u v, g u ⬝ᵥ v = g v ⬝ᵥ u) :
    g (W + d • V - H + Z) ⬝ᵥ (W + d • V - H + Z) =
      g W ⬝ᵥ W + d^2 * (g V ⬝ᵥ V) + g H ⬝ᵥ H + g Z ⬝ᵥ Z +
      2 * d * (g W ⬝ᵥ V) - 2 * (g W ⬝ᵥ H) + 2 * (g W ⬝ᵥ Z) -
      2 * d * (g V ⬝ᵥ H) + d * (g V ⬝ᵥ Z + g Z ⬝ᵥ V) - 2 * (g Z ⬝ᵥ H) := by
  simp only [map_add,map_sub,map_smul,add_dotProduct,sub_dotProduct,smul_dotProduct,
    dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,hs V W,hs H W,hs Z W,
    hs H V,hs H Z]
  ring

variable {X : Fields} {p : Ex} {a s : ℝ} {D : Gauge} {O : Observer}
    (Y : Smooth.Orders X) (h : X.Kinematics p a)
    (hd : SkyFamily.Covers D O a) (hs : 0 ≤ s)

include hs

lemma incoming_eq (D : Gauge) (O : Observer) (x : Sph) :
    D.tilted O s (pt x)^2 * D.incoming O (Y.expansion h.solves) (Radiation.fromFields X) s (pt x) =
      let f := D.tilted O s
      let y := pt x
      let r := f y
      let V := grad X f y
      r^2 * X.e.atPoint r x + current X r y ⬝ᵥ V + X.j.atPoint r x * (tgrad f y ⬝ᵥ V) := by
  have hp := D.tilted_positive O hs (pt x)
  rw [Gauge.incoming]
  dsimp only [Matter.incoming,Matter.charge]
  rw [slope D O hs,map_smul,smul_dotProduct,dotProduct_smul,smul_dotProduct]
  let f := D.tilted O s
  let y := pt x
  let r := f y
  let V := grad X f y
  change r^2 * (X.e.atPoint r x + (r⁻¹ * (V ⬝ᵥ current X r y)) / r +
    X.j.atPoint r x * (r⁻¹ * (r⁻¹ * (V ⬝ᵥ tgrad f y)))) = _
  rw [dotProduct_comm V (current X r y),dotProduct_comm V (tgrad f y)]
  dsimp only [V,r,y,f]
  field_simp

include Y h hd

lemma flow_norm (x : Sph) :
    let f := D.tilted O s
    let y := pt x
    let r := f y
    metric X r y (flow X f y) ⬝ᵥ flow X f y =
      (X.kappa r y / r - X.j.atPoint r x) * (tgrad f y ⬝ᵥ grad X f y) := by
  have hp := D.tilted_positive O hs (pt x)
  dsimp only
  rw [flow_lower Y h hd hs,flow,strain_square Y h (hd.above hs x) x (grad_tan Y h hd hs x),
    dotProduct_smul,smul_eq_mul,kappa_strain h (hd.above hs x)]
  field_simp
  ring

theorem cost_eq (x : Sph) :
    D.cost O (Y.expansion h.solves) (Radiation.fromFields X) s x =
      let f := D.tilted O s
      let y := pt x
      let r := f y
      let V := grad X f y
      let H := flow X f y
      let d := drift X r y
      let L := Z X D O s y
      let b := β D O s y
      let k := tgrad f y
      X.square X.w r x + (d^2 + X.kappa r y / r) * (k ⬝ᵥ V) + b ⬝ᵥ L +
      2 * d * (w X r y ⬝ᵥ V) - 2 * (w X r y ⬝ᵥ H) + 2 * (w X r y ⬝ᵥ L) -
      2 * d * (k ⬝ᵥ H) + d * (k ⬝ᵥ L + b ⬝ᵥ V) - 2 * (b ⬝ᵥ H) +
      r^2 * X.e.atPoint r x + current X r y ⬝ᵥ V := by
  rw [Gauge.cost,incoming_eq Y h hs D O x]
  change D.vector O (Y.expansion h.solves) s (pt x) ⬝ᵥ D.connection O (Y.expansion h.solves) s (pt x) + _ = _
  rw [dotProduct_comm,← vector_lower Y h hd hs x,vector_eq Y h hd hs x]
  dsimp only
  have hi := flow_norm Y h hd hs x
  dsimp only at hi
  rw [norm_sum _ _ _ _ _ _ (metric_symm h (hd.above hs x) x),
    W_lower Y h (hd.above hs x),grad_lower Y h hd hs,Z_lower Y h hd hs,hi,
    W_square Y h (hd.above hs x)]
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
