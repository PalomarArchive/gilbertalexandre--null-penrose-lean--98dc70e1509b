module

public import NullPenrose.Uniformization.FGWarpedChargedLayer
public import NullPenrose.Uniformization.FGWarpedMaxwellTransition

/-!
# Charged AdS data at prescribed mass and charge

For each positive initial radius, positive AdS scale, nonnegative charge,
and mass above or at the spherical value, construct the Gaussian metric,
Maxwell fields, and compactified chart satisfying all the hypotheses of
the charged boundary theorem. At zero charge both fields vanish.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace Warped

open EM BoundaryMaxwell ChargedPenrose
namespace Charged

open AffineChart Static

theorem witness {a L m Q : ℝ} (ha : 0 < a) (hL : 0 < L) (hQ : 0 ≤ Q)
    (hm : (a + (1/L^2)*a^3 + Q^2/a)/2 ≤ m) :
    ∃ (A : Data) (S : Source) (W Y : TwoForm) (O : Observer) (T : ℝ → V3 → ℝ)
        (X : ℝ → Cyl → Event), A.L = L ∧ O.t = 0 ∧
      BoundaryMaxwell.Conditions S.M W Y A.nu ∧
      Metric S S.angular ∧ areaRadius S.angular = a ∧ measuredCharge S.angular W = Q ∧
      AtWall O Mass.label ∧ Joined A S Mass.label 0 T X ∧
      Nonempty (Compactification A W X) ∧ Nonempty (Compactification A Y X) ∧
      A.boundaryEnergy = m ∧ A.boundaryDipole = 0 ∧
      (Q = 0 → W.F = 0 ∧ Y.F = 0) := by
  have hv : reference (1/L^2) a Q ≤ m := le_trans (by
    apply le_of_eq
    unfold reference mν
    ring) hm
  let P := layer ha hL hv
  obtain ⟨V⟩ := solution P.γ P.β
  obtain ⟨O,_,ht⟩ := P.rest V
  obtain ⟨X,hj,hX⟩ := P.joined_transition V
  have hc : Supported P Q := fun s hs => slope ha hv s hs
  refine ⟨V.data P.length,P.source,field P Q,magnetic Q,O,P.stop V,X,rfl,ht,
    conditions P Q hc,P.source.componentMetric,P.area_eq,flux P Q hQ,Mass.label_wall ht,hj,
    ⟨compact_electric Q hX⟩,⟨compact_magnetic Q hX⟩,P.energy_eq V,P.dipole_zero V,?_⟩
  intro hzero
  constructor
  · funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change Q/P.denominator (P.a+y.1)^2 * plane u v = 0
    rw [hzero,zero_div,zero_mul]
  · funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change -Q * areaForm y.2.2 u v = 0
    rw [hzero,neg_zero,zero_mul]

end Charged
end Warped
end GaussianEnd

end NullPenrose.Uniformization.FG
end
