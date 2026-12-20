module

public import NullPenrose.ShearedComplete.RNBeamInt

/-!
# A one-sided fundamental theorem with a moving break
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

/-- An integrable upper bound on the derivative controls the endpoint jump
even before the derivative is known to be absolutely integrable. -/
lemma jump_le {T b : ℝ} {g φ r : ℝ → ℝ}
    (_hT : 0 < T) (hc : ContinuousOn g (Ici 0)) (ht : Tendsto g atTop (𝓝 b))
    (hd : ∀ s, 0 < s → s ≠ T → HasDerivAt g (r s) s)
    (hi : IntegrableOn φ (Ioi 0)) (hle : ∀ s, 0 < s → s ≠ T → r s ≤ φ s) :
    b - g 0 ≤ ∫ s in Ioi (0:ℝ), φ s :=
  finite_jump (Set.finite_singleton T) hc ht hd hi hle

/-- Absolute integrability of the nonnegative remainder follows from one-sided
control and convergence of the current at both endpoints. This avoids imposing
regularity at the extremal horizon or across the cut on any of its summands. -/
theorem integral_remainder {T b : ℝ} {g φ R : ℝ → ℝ}
    (_hT : 0 < T) (hc : ContinuousOn g (Ici 0)) (ht : Tendsto g atTop (𝓝 b))
    (hd : ∀ s, 0 < s → s ≠ T → HasDerivAt g (φ s - R s) s)
    (hi : IntegrableOn φ (Ioi 0)) (hr : ∀ s, 0 < s → s ≠ T → 0 ≤ R s) :
    IntegrableOn R (Ioi 0) ∧
      (∫ s in Ioi (0:ℝ), φ s) = b - g 0 + ∫ s in Ioi (0:ℝ), R s :=
  finite_remainder (Set.finite_singleton T) hc ht hd hi hr

end RN


end

end NullPenrose.ShearedFit
