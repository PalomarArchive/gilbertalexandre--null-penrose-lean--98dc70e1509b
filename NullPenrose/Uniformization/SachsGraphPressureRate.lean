module

public import NullPenrose.Uniformization.SachsGraphPressure

/-!
# Affine derivative of pressure density

Differentiate each graph term before collecting the angular and
radial constraints. The calibrated lapse cancels the pressure term
in the luminosity equation.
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

def rawRate (X : Fields) (D : Gauge) (O : Observer) (s : ℝ) (x : Sph) :=
  let f := D.tilted O s
  let y := pt x
  let r := f y
  let V := grad X f y
  let L := changeGrad X D O s y
  (-X.curvature r x + X.div r x + X.square X.w r x + r^2 * X.e.atPoint r x -
    X.kappa r y * pressure X r y) +
  (Rest.divergence (Z X D O s) y - 2 * Rest.divergence (flow X f) y + β D O s y ⬝ᵥ L) +
  ((κDot X r y + (r^2)⁻¹) * (tgrad f y ⬝ᵥ V) +
    drift X r y * (β D O s y ⬝ᵥ V + tgrad f y ⬝ᵥ L)) +
  2 * (wDot X r y ⬝ᵥ V + w X r y ⬝ᵥ L)

variable {X : Fields} {p : Ex} {a s : ℝ} {D : Gauge} {O : Observer}
    (Y : Smooth.Orders X) (h : X.Kinematics p a)
    (hd : SkyFamily.Covers D O a) (hc : ContDiff ℝ 4 D.chart)

include Y h hd hc

theorem raw_deriv (hs : 0 < s) (x : Sph)
    (heq : Equations X (D.tilted O s (pt x)) x) :
    HasDerivAt (fun t => rawPressure X (D.tilted O t) (pt x))
      (speed O D s (pt x) * rawRate X D O s x) s := by
  let f := D.tilted O s
  let y := pt x
  have hα : HasDerivAt (fun t => D.tilted O t y) (speed O D s y) s := D.affine_speed O s y
  have hp := (pressure_radial x heq).scomp s hα
  have hD := gradDiv_deriv Y h hd hc hs x
  have hV := grad_deriv Y h hd hc hs x
  have ht := (drift_radial X y (D.tilted_positive O hs.le y)).scomp s hα
  have hq := hasDerivAt_dot (height_deriv D O hs y) hV
  have hw := hasDerivAt_dot ((w_radial X (f y) y).scomp s hα) hV
  refine (((hp.fun_add hD).fun_add (ht.fun_mul hq)).fun_add (hw.const_mul 2)).congr_deriv ?_
  simp only [rawRate,f,y,Function.comp_apply,smul_eq_mul,smul_dotProduct,dotProduct_smul]
  ring

theorem density_deriv (hcal : D.Calibrated O (Y.expansion h.solves)) (hs : 0 < s) (x : Sph)
    (heq : Equations X (D.tilted O s (pt x)) x) :
    HasDerivAt (fun t => D.pressureDensity O (Y.expansion h.solves) t x)
      (X.kappa (D.tilted O s (pt x)) (pt x) * rawPressure X (D.tilted O s) (pt x) +
        rawRate X D O s x) s := by
  have hα : HasDerivAt (fun t => D.scale O t (pt x))
      (X.kappa (D.tilted O s (pt x)) (pt x)) s :=
    D.scale_derivative O (Y.expansion h.solves) hcal hs (pt_dot_self x)
  have hi := hα.fun_mul (raw_deriv Y h hd hc hs x heq)
  rw [speed,mul_inv_cancel_left₀ (D.scale_pos O _ _).ne'] at hi
  refine hi.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with t ht
  exact density Y h hd ht.le x

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
