module

public import NullPenrose.Restart.CornerStereoPair

/-!
# Smooth fields on the extended upper transverse leg
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN.Pulse.Development
open GaugeData.Leg

namespace GaugeExtension

/-- The incoming fields extend smoothly across the cut on an open
transverse interval. On its known portion they are the normalized
characteristic data of the physical solution. -/
structure UpperFields (ν : ℝ) (O : Set ℝ) (D : Set Plane)
    (G : MetricFamily) (A : PotentialFamily) : Prop where
  opened : IsOpen O
  zero : 0 ∈ O
  window : IsOpen D
  covers : ∀ i, closure (cover.angle i).target ⊆ D
  metric : ∀ i, matrixSmooth (G i)
  symmetric : ∀ i p, (G i p).IsSymm
  potential : ∀ i, ContDiff ℝ ∞ (A i)
  natural : Natural 0 1 O G A
  block : ∀ i, ∀ p ∈ LegStrip 0 1 (O ∩ Iic 0) D, NullBlock 0 1 (G i p)
  affine : ∀ i, ∀ p ∈ LegStrip 0 1 (O ∩ Iic 0) D, pdM (G i) p 0 1 1 = 0
  positive : ScreenPositive 0 1 (O ∩ Iic 0) D G
  equations : DataEquations 0 1 ν (O ∩ Iic 0) D G A

end GaugeExtension

end NullPenrose.Characteristic.Goursat.Chart.Stereo
