module

public import NullPenrose.Uniformization.BondiCone

/-!
# Angular gradients in the luminosity equations

The weak gradient takes values in the actual sky Hilbert space.
A single integration by parts identity for the three coordinate
gradients suffices to integrate derivatives against angular weights.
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

variable {α : Exponent} [S : FunctionScale α]

/-- First-order calculus needed on the angular Banach algebra. -/
structure Gradient where
  op : Scalar →L[ℝ] OneForm
  tangent : ∀ f, Tangent (op f)
  constant : op 1 = 0
  direction : ∀ i, ∀ᵐ x ∂skyMeasure, op (Sky.direction i) x = coordGradient x i
  product : ∀ (f g : Scalar), ∀ᵐ x ∂skyMeasure, op (f * g) x = f x • op g x + g x • op f x
  parts : ∀ (f : Scalar) (i : Fin 3),
    (∫ x, op f x i ∂skyMeasure) = ∫ x : Sph, 2 * (x:Fit.E3) i * f x ∂skyMeasure

end NullPenrose.Uniformization.Bondi
