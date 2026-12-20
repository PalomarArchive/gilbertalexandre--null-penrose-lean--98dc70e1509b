module

public import NullPenrose.Uniformization.BondiScaledAlgebra
public import NullPenrose.Uniformization.BondiBoostedGauge

/-!
# Lapse orders from the optical coefficients

Five differentiated orders on the deviation of the unit-area metric
and four on the outgoing contraction control the nonaffinity. The
calibrated affine coordinate is therefore available directly from
the luminosity fields, with no lapse or coordinate supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

open Luminosity Ambient

namespace SkyFamily

def perturb (X : Fields) (i j : Idx) (z : Base3) :=
  (X.g i j).val z - sphere i j z.2

structure Orders (X : Fields) : Prop where
  metric : ∀ i j, ScaledOrder 1 5 (perturb X i j)
  matter : ScaledOrder 4 4 X.j.val

namespace Orders
variable {X : Fields} (h : Orders X)
include h

lemma derivative (i j : Idx) : ScaledOrder 2 4 (X.g.dot i j).val := by
  have he : (X.g.dot i j).val = fun z => fderiv ℝ (perturb X i j) z (1,0) := by
    funext z
    have hs : ContDiff ℝ 1 (sphere i j) := by unfold sphere; fun_prop
    have hf := ((X.g i j).smooth.differentiable (by simp) z).hasFDerivAt
    have hh := (hs.differentiable one_ne_zero z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ))
    have hd : fderiv ℝ (perturb X i j) z =
        fderiv ℝ (X.g i j).val z -
          (fderiv ℝ (sphere i j) z.2).comp (ContinuousLinearMap.snd ℝ ℝ V3) := (hf.sub hh).fderiv
    rw [hd,sub_apply,ContinuousLinearMap.comp_apply]
    change _ = _ - fderiv ℝ (sphere i j) z.2 0
    rw [map_zero,sub_zero]
    rfl
  rw [he]
  exact (h.metric i j).radial_derivative

lemma inverse_order (i j : Idx) : ScaledOrder 0 4
    (fun z => Ambient.inverse (X.g.atRadius z.1 - sphere) i j z.2) := by
  have hS : ScaledOrder 0 4 (fun z => sphere i j z.2) :=
    ScaledOrder.fixed (by unfold sphere;fun_prop)
  have hh (a b : Idx) := ((h.metric a b).lower).weaken (Nat.zero_le _)
  have ht := ScaledOrder.sum Finset.univ (fun k => hh k k)
  exact (ScaledOrder.const (if i = j then (1:ℝ) else 0)).add
    ((ht.mul hS).sub (hh i j))

lemma shear_order (i j : Idx) : ScaledOrder 2 4 (fun z =>
    Ambient.raise (X.g.atRadius z.1-sphere) (X.g.dot.atRadius z.1) i j z.2 / 2) := by
  have hh := ScaledOrder.sum Finset.univ fun k =>
    (h.inverse_order k i).mul (h.derivative j k)
  simp only [div_eq_mul_inv]
  exact hh.mul (ScaledOrder.const ((2:ℝ)⁻¹))

lemma square_order : ScaledOrder 4 4
    (fun z => traceSq (X.g.atRadius z.1) (X.g.dot.atRadius z.1) z.2) :=
  ScaledOrder.sum Finset.univ fun i => ScaledOrder.sum Finset.univ fun j =>
    (h.shear_order i j).mul (h.shear_order j i)

theorem kappa : ScaledOrder 3 4 (Function.uncurry X.kappa) := by
  let f := fun z : Base3 => traceSq (X.g.atRadius z.1) (X.g.dot.atRadius z.1) z.2 +
    2 * X.j.val z
  have hf : ScaledOrder 4 4 f :=
    h.square_order.add ((ScaledOrder.const 2).mul h.matter)
  have he : Function.uncurry X.kappa = fun z : Base3 => z.1 • ((2:ℝ)⁻¹ * f z) := by
    funext z
    rw [Function.uncurry,Fields.kappa,smul_eq_mul,div_eq_mul_inv,mul_assoc]
    rfl
  rw [he]
  exact ((ScaledOrder.const ((2:ℝ)⁻¹)).mul hf).radius

end Orders
end SkyFamily

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
