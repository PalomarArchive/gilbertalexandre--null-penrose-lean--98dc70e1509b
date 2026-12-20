module

public import NullPenrose.Uniformization.SachsGraphVector

/-!
# Divergence of the transformed normal connection

The derivative of the boost contributes a gradient divergence.
The inverse-radius term appears as exactly the same divergence as
in the conformal change of the screen curvature.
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

variable {X : Fields} {p : Ex} {a s : ℝ} {D : Gauge} {O : Observer}
    (Y : Smooth.Orders X) (h : X.Kinematics p a)
    (hd : SkyFamily.Covers D O a) (hs : 0 ≤ s)

include hd hs

theorem vector_div (x : Sph) :
    Rest.divergence (D.vector O (Y.expansion h.solves) s) (pt x) =
      let f := D.tilted O s
      let y := pt x
      let r := f y
      let V := grad X f y
      X.div r x + wDot X r y ⬝ᵥ V - 2 * (w X r y ⬝ᵥ flow X f y) +
      (X.kappa r y * Rest.divergence (grad X f) y + tgrad (X.kappa r) y ⬝ᵥ V +
        κDot X r y * (tgrad f y ⬝ᵥ V)) -
      Rest.divergence (fun z => (f z)⁻¹ • grad X f z) y -
      Rest.divergence (flow X f) y + Rest.divergence (Z X D O s) y := by
  let f := D.tilted O s
  let A := pull (W X) f
  let B := fun y => pull X.kappa f y • grad X f y
  let C := fun y => (f y)⁻¹ • grad X f y
  let H := flow X f
  let L := Z X D O s
  have hf := D.tilted_smooth O hs
  have hf₁ := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hg := (grad_smooth hf X).differentiable one_ne_zero (pt x)
  have ha : DifferentiableAt ℝ A (pt x) :=
    (pull_smooth (F := W X) (W_smooth X) hf₁).differentiable one_ne_zero _
  have hb : DifferentiableAt ℝ B (pt x) :=
    ((pull_smooth (F := X.kappa) (SkyFamily.smooth_kappa X) hf₁).differentiable
      one_ne_zero (pt x)).fun_smul hg
  have hc : DifferentiableAt ℝ C (pt x) :=
    ((hf₁.differentiable one_ne_zero (pt x)).inv (D.tilted_positive O hs _).ne').fun_smul hg
  have ht := (flow_smooth hf X).differentiable one_ne_zero (pt x)
  have hl := (Z_smooth X D O hs).differentiable one_ne_zero (pt x)
  have he (z : Sph) : D.vector O (Y.expansion h.solves) s (pt z) =
      (A + B + -C + -H + L) (pt z) := by
    rw [vector_eq Y h hd hs z]
    simp only [A,B,C,H,L,f,Pi.add_apply,Pi.neg_apply,drift,pull,add_smul,neg_smul,
      sub_eq_add_neg,add_assoc]
  have hu := (D.vector_smooth O hs (SkyFamily.regular Y h.solves)).differentiable one_ne_zero (pt x)
  rw [divergence_congr he hu ((((ha.add hb).add hc.neg).add ht.neg).add hl),
    divergence_add (((ha.add hb).add hc.neg).add ht.neg) hl,
    divergence_add ((ha.add hb).add hc.neg) ht.neg,divergence_add (ha.add hb) hc.neg,
    divergence_add ha hb,divergence_neg,divergence_neg]
  dsimp only [A,B,C,H,L,f]
  rw [W_pull_div Y h hf (hd.above hs),drift_div Y h hf (hd.above hs)]
  ring

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
