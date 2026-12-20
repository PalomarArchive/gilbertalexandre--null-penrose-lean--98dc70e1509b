module

public import NullPenrose.ShearedComplete.RadiationDegree
public import NullPenrose.Uniformization.BondiRNDirection

/-!
# A tilted comparison horizon has the fitted area radius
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


namespace Exterior

variable {θ : Voltage} {Z : Test θ} {S : Complete}

/-- At the comparison horizon D = 1, so the direction Jacobian
multiplied by the comparison area is precisely the observed area. -/
lemma Realized.horizon_density (h : Realized S Z) (ω : Angle) :
    (S.X ω).ρ 0 = Z.a ^ 2 *
      triple (fderiv ℝ (direction Z Z.a) (sky ω) (axes ω 0))
        (fderiv ℝ (direction Z Z.a) (sky ω) (axes ω 1)) (direction Z Z.a (sky ω)) := by
  have hr : Z.radius 0 (sky ω) = Z.a := (Z.domain ω).R_zero
  rw [← h.density ω le_rfl,hr,jacobian Z ω le_rfl (axes_frame ω)]
  have hg : g θ Z.a (Z.d ω^2) Z.a = Z.a := by
    simp [g,D,Q,f,factor,Z.ha.ne']
  rw [hg,pow_two]

/-- The extremal case is included. No factor of the horizon surface
gravity is divided out. -/
theorem Realized.horizon (h : Realized S Z) : S.area = Z.a := by
  unfold Complete.area
  simp_rw [h.horizon_density]
  rw [integral_const_mul,degree_one (h.diffeo le_rfl),mul_one,Real.sqrt_sq Z.ha.le]

end Exterior

end RN


end

end NullPenrose.ShearedFit
