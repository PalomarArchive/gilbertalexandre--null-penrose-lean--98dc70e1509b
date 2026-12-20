module

public import NullPenrose.Characteristic.QuasilinearGauge
public import NullPenrose.Restart.CornerChart
public import NullPenrose.Restart.CornerSlab

/-!
# A local characteristic comparison problem

The normalized wave equation and its two null legs are required only on
the physical one-sided rectangle.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Goursat Goursat.Chart Goursat.Transverse

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local uniqueness hypotheses in a physical angular rectangle. All
analytic and geometric conditions are restricted to the given slab.
The unit scaling in the linear change of coordinates entails no loss of
generality since this argument uses no spatial periodicity. -/
structure LocalProblem (B : Point → Space) (C : Point → Coeff) (w : Point → F)
    (ε V : ℝ) (x : Plane) (r : ℝ) : Prop where
  width : 0 < ε
  radius : 0 < r
  regular : ∀ q ∈ slab ε V (closedBall x r),
    ContDiffAt ℝ 1 B (encode 1 q) ∧ ContDiffAt ℝ 1 C (encode 1 q)
  smooth : ∀ q ∈ slab ε V (closedBall x r), ContDiffAt ℝ ∞ w (encode 1 q)
  spatial : ∀ q ∈ slab ε V (closedBall x r),
    Symmetric (C (encode 1 q)) ∧ Positive (C (encode 1 q))
  data : ∀ q ∈ slab ε V (closedBall x r), q.1 = 0 ∨ q.2.1 = 0 → w (encode 1 q) = 0
  left : ∀ q ∈ slab ε V (closedBall x r), q.1 = 0 →
    NullCovector (B (encode 1 q)) (C (encode 1 q)) (-1) ∧
      ∀ i : Fin 2, B (encode 1 q) i.succ = 2 * C (encode 1 q) 0 i.succ
  right : ∀ q ∈ slab ε V (closedBall x r), q.2.1 = 0 →
    NullCovector (B (encode 1 q)) (C (encode 1 q)) 1
  bound : ∃ M : ℝ, ∀ q ∈ slab ε V (closedBall x r),
    ‖along time (along time w) (encode 1 q) -
      spatialPart (B (encode 1 q)) (C (encode 1 q)) w (encode 1 q)‖ ≤
        M * ‖firstJet w (encode 1 q)‖

end Wave

end NullPenrose.Characteristic.Quasilinear
