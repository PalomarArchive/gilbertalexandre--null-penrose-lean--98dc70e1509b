module

public import NullPenrose.Uniformization.SachsGraphVariation

/-!
# Pressure density of the tilted screen

The graph expansion after multiplication by the area factor
has a divergence of the raised height, a term quadratic in the
slope and the pairing of the normal connection with the height.
The change of generator multiplies this quantity by the scale.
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

def rawPressure (X : Fields) (f : V3 → ℝ) (y : V3) :=
  pressure X (f y) y + Rest.divergence (grad X f) y +
  drift X (f y) y * (tgrad f y ⬝ᵥ grad X f y) + 2 * (w X (f y) y ⬝ᵥ grad X f y)

variable {X : Fields} {p : Ex} {a s : ℝ} {D : Gauge} {O : Observer}
    (Y : Smooth.Orders X) (h : X.Kinematics p a)
    (hd : SkyFamily.Covers D O a)

lemma graph_flux (D : Gauge) (O : Observer) (hs : 0 ≤ s) (x : Sph) :
    Affine.flux O (Y.expansion h.solves) D.R s (pt x) =
      (D.tilted O s (pt x))⁻¹ • grad X (D.tilted O s) (pt x) := by
  rw [Affine.flux,slope D O hs,map_smul]
  rfl

include hd

lemma graph_flux_div (hs : 0 ≤ s) (x : Sph) :
    Rest.divergence (Affine.flux O (Y.expansion h.solves) D.R s) (pt x) =
      Rest.divergence (grad X (D.tilted O s)) (pt x) / D.tilted O s (pt x) -
      (tgrad (D.tilted O s) (pt x) ⬝ᵥ grad X (D.tilted O s) (pt x)) /
        D.tilted O s (pt x)^2 := by
  have hf := (D.tilted_smooth O hs).differentiable (by norm_num) (pt x)
  have hp := (D.tilted_positive O hs (pt x)).ne'
  have hg := (grad_smooth (D.tilted_smooth O hs) X).differentiable one_ne_zero (pt x)
  have hi := (D.graphFlux_section O hs (pt x) (SkyFamily.regular Y h.solves)).slice hs
  rw [divergence_congr (graph_flux Y h D O hs) (hi.differentiableAt one_ne_zero)
      ((hf.inv hp).fun_smul hg)]
  exact div_divide hf hp hg (grad_tan Y h hd hs x)

theorem graph_pressure (hs : 0 ≤ s) (x : Sph) :
    D.tilted O s (pt x)^2 * graphPressure O (Y.expansion h.solves) D.R s (pt x) =
      rawPressure X (D.tilted O s) (pt x) := by
  have hp := D.tilted_positive O hs (pt x)
  let R := D.tilted O s
  let y := pt x
  let F := Affine.flux O (Y.expansion h.solves) D.R s
  change R y ^ 2 * (X.pressure.atRadius (R y) y + Rest.divergence F y / R y +
    2 * (w X (R y) y ⬝ᵥ F y) / R y + X.kappa (R y) y * (logSlope O D.R s y ⬝ᵥ F y)) = _
  dsimp only [R,F,y]
  rw [graph_flux_div Y h hd hs,graph_flux Y h D O hs,slope D O hs,rawPressure,pressure,drift]
  simp only [dotProduct_smul,smul_dotProduct,smul_eq_mul]
  field_simp
  ring

theorem density (hs : 0 ≤ s) (x : Sph) :
    D.pressureDensity O (Y.expansion h.solves) s x =
      D.scale O s (pt x) * rawPressure X (D.tilted O s) (pt x) := by
  rw [← graph_pressure Y h hd hs x,Gauge.pressureDensity,Bundle.pressure,Gauge.scale,
    ← show D.R = Bundle.sectionRadius D.rays from rfl]
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
