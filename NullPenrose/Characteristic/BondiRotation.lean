module

public import NullPenrose.Characteristic.BondiRadiation

/-!
# Duality rotations of smooth spacetime data

The constants rotating the two-forms are independent of the affine chart,
the cut and the comparison potential. Closedness is therefore preserved.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky
open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.Characteristic.RotRay NullPenrose.NonzeroImpactAndBalance
open Tensor Horizon Horizon.Gaussian RN
open Collar (atH ell horizontal Tan)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Rest.Affine.Transport

open Luminosity

namespace Light

variable (c d : ℝ) (W U : EM.TwoForm)

def combine : EM.TwoForm where
  F y := c • W.F y + d • U.F y
  smooth := (W.smooth.const_smul c).add (U.smooth.const_smul d)
  skew y a b := by
    simp only [add_apply,smul_apply,smul_eq_mul,W.skew y a b,U.skew y a b]
    ring

lemma derivative_combine (y a b e : Event) :
    (combine c d W U).derivative y a b e =
      c * W.derivative y a b e + d * U.derivative y a b e := by
  have he : (combine c d W U).F = c • W.F + d • U.F := rfl
  simp only [EM.TwoForm.derivative,he]
  have hw := W.smooth.differentiable (by norm_num) y
  have hu := U.smooth.differentiable (by norm_num) y
  rw [fderiv_add (hw.const_smul c) (hu.const_smul d),fderiv_const_smul hw,
    fderiv_const_smul hu]
  simp only [add_apply,smul_apply,smul_eq_mul]

lemma closed_combine {y : Event} (hw : W.ClosedAt y) (hu : U.ClosedAt y) :
    (combine c d W U).ClosedAt y := by
  intro a b e ha hb he
  have h₁ := hw a b e ha hb he
  have h₂ := hu a b e ha hb he
  simp only [EM.TwoForm.exterior,derivative_combine] at *
  linear_combination c * h₁ + d * h₂

lemma wave_combine (z : Base3) :
    (combine c d W U).wave z = c • W.wave z + d • U.wave z := by
  ext i
  simp only [EM.TwoForm.wave,Horizon.Gaussian.Affine.read,combine,Pi.add_apply,
    Pi.smul_apply,add_apply,smul_apply,smul_eq_mul]

lemma radiation_combine (z : Base3) :
    (combine c d W U).radiation z = c • W.radiation z + d • U.radiation z := by
  simp only [EM.TwoForm.radiation,wave_combine,tproj,add_dotProduct,smul_dotProduct,smul_eq_mul]
  module

lemma current_combine (z : Base3) :
    (combine c d W U).current z = c • W.current z + d • U.current z := by
  simp only [EM.TwoForm.current,radiation_combine,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply]

lemma normal_combine (z : Base3) :
    (combine c d W U).density z = c * W.density z + d * U.density z := by
  have he : (combine c d W U).axial z = c • W.axial z + d • U.axial z := by
    ext i
    fin_cases i <;> simp [combine,EM.TwoForm.axial]
  rw [EM.TwoForm.density,he,add_dotProduct,smul_dotProduct,smul_dotProduct]
  rfl

lemma density_combine (z : Base3) :
    density (combine c d W U) z = c * density W z + d * density U z := by
  simp only [density,normal_combine]
  ring

lemma scaled_combine (hw : ScaledOrder 1 2 W.radiation) (hu : ScaledOrder 1 2 U.radiation) :
    ScaledOrder 1 2 (combine c d W U).radiation := by
  rw [funext (radiation_combine c d W U)]
  exact ((ScaledOrder.const c).smul hw).add ((ScaledOrder.const d).smul hu)

lemma graph_combine (r : V3 → ℝ) (x : V3) :
    graphFlux (combine c d W U) r x = c * graphFlux W r x + d * graphFlux U r x := by
  simp only [graphFlux,normal_combine,current_combine,map_add,map_smul,smul_eq_mul]
  ring

lemma charge_combine (C : Cut) :
    charge C (combine c d W U) = c * charge C W + d * charge C U := by
  have hi (V : EM.TwoForm) :
      Integrable (fun x => C.radius (pt x)^2 * initialFlux C V (pt x)) skyMeasure :=
    integrable_of_cont (((C.smooth.continuous.comp continuous_pt).pow 2).mul
      ((initialFlux_continuous C V).comp continuous_pt))
  rw [charge,charge,charge,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi W).const_mul _) ((hi U).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold initialFlux
  rw [graph_combine]
  ring

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
