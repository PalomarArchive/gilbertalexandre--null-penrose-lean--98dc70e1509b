module

public import NullPenrose.ShearedComplete.D3Comparison
public import NullPenrose.Uniformization.FGSheetArea
public import NullPenrose.Uniformization.SkyDiffeomorphism

/-!
# The total angular Jacobian of a positive sphere diffeomorphism
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


open NullPenrose.Uniformization NullPenrose.SphereGreenOperator
open NullPenrose.Uniformization.FG.AngularFlow

/-- Fixed-radius area change for any positive sphere diffeomorphism of
class C². The angular basis used to evaluate the determinant is immaterial. -/
theorem degree_one {F : V3 → V3} (h : Sky.PositiveDiffeo F 2) :
    (∫ ω : Angle, triple (fderiv ℝ F (sky ω) (axes ω 0))
      (fderiv ℝ F (sky ω) (axes ω 1)) (F (sky ω)) ∂skyProb) = 1 := by
  obtain ⟨φ,G,hg,hφ,hG⟩ := h.inverse
  let D : Diffeo := ⟨φ,F,G,h.smooth,fun _ => hg.contDiffAt,
    fun x => (hφ x).symm,fun x => (hG x).symm⟩
  have ho : D.Oriented := by
    intro x
    obtain ⟨u,v,huv⟩ := CK.frame_at (pt_dot_self x)
    rw [D.jacobian_apply x huv]
    exact h.positive x u v huv
  have hf : Continuous (fun x : Sph => ho.measure (pt x)^2) :=
    (ho.measure_regular.continuous.comp continuous_pt).pow _
  have he := FG.Rest.integral_change ho (fun _ => 1)
  simp only [integral_const,probReal_univ,one_smul,mul_one] at he
  rw [he,integral_skyMeasure hf.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [ho.measure_sq,D.jacobian_apply (skyPt ω) (axes_frame ω)]
  rfl

end RN


end

end NullPenrose.ShearedFit
