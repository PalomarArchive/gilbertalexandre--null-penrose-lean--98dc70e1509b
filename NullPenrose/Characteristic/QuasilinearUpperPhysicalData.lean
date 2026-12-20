module

public import NullPenrose.Characteristic.QuasilinearUpperWindow
public import NullPenrose.Characteristic.QuasilinearStereoAssigned
public import NullPenrose.Restart.ExtensionFields

/-!
# Geometric data produced by the upper reparametrization
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.TransverseFamily Chart.Einstein Chart.Stereo Matrix
open Leg (Parameters)
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat Event)
open scoped Matrix.Norms.Operator

variable {ν W H : ℝ} {I : Set ℝ} {w : Bool → Slice → Value}
    {L R : Bool → LegJet Spacetime} {i j : Bool} {x : Plane} {q : Slice}
    {z : Parameters} {p : Spacetime} {s t : ℝ}

/-- A common signed collar in the adapted coordinates. The incoming
metric and Maxwell tensor agree as germs with the geometric pullbacks.
The one-form is allowed to differ by an exact differential. -/
structure Normalized (w : Bool → Slice → Value) (L : Bool → LegJet Spacetime)
    (ν a : ℝ) (O J : Set ℝ) (D : Set Plane) (G : MetricFamily) (A : PotentialFamily)
    (χ : Bool → Spacetime → Spacetime) : Prop where
  long : LegPatch 1 0 O D G A
  positive : ScreenPositive 1 0 O D G
  tangent : ∀ i, ∀ p ∈ LegStrip 1 0 O D, A i p 0 = 0
  natural : Natural 1 0 O G A
  incoming : GaugeExtension.Incoming G A a O D
  equations : ∀ i, ∀ p ∈ GaugeExtension.box (Icc a 0) O D,
    Lorentzian (G i p) ∧ EinsteinMaxwellAt (G i) (exterior (A i)) ν p
  upper : GaugeExtension.UpperFields ν J D G A
  subset : Icc a 0 ⊆ J
  represents : ∀ i (z : Parameters), z.1 ∈ O → z.2 ∈ D →
    Represents (χ i ∘ toChart) .u (L i) z
  smooth : ∀ i, ∀ p ∈ LegStrip 1 0 O D, ContDiffAt ℝ ∞ (χ i) p
  unit : ∀ i, ∀ p ∈ LegStrip 1 0 O D, IsUnit (jacMat (χ i) p)
  metric : ∀ i, ∀ p ∈ LegStrip 1 0 O D, G i =ᶠ[𝓝 p] pullMetric (χ i) (Einstein.metric (w i))
  maxwell : ∀ i, ∀ p ∈ LegStrip 1 0 O D,
    exterior (A i) =ᶠ[𝓝 p] pullMetric (χ i) (exterior (Einstein.potential (w i)))
  zero : ∀ i, ∀ p ∈ LegStrip 1 0 O D, Einstein.potential (w i) (χ i p) = 0 → A i p = 0
  changes : ∀ i j, ∀ p ∈ LegStrip 1 0 O D, p ∈ Global.domain i j →
    Φ i j p ∈ LegStrip 1 0 O D → Φ i j ∘ χ i =ᶠ[𝓝 p] χ j ∘ Φ i j
  regular : ∀ i, ∀ p ∈ LegStrip 1 0 O D, ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ (χ i) z

end NullPenrose.Characteristic.Goursat.Crossing.Upper
