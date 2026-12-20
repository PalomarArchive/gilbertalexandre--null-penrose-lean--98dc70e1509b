module

public import NullPenrose.Restart.CornerGeometricExtension
public import NullPenrose.Restart.ExtensionThroughCut
public import NullPenrose.Characteristic.QuasilinearUpperPhysicalData

/-!
# Open Einstein–Maxwell neighborhoods of a smooth incoming characteristic surface
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Stereo

open Einstein

variable {u v : Index} {i j : Bool} {q : Slice}
    {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
    {Z : Set Slice} {ν U V V' : ℝ}

open Crossing (strip collar KnownSide ConsistentStrip TwoSided)
open scoped Matrix.Norms.Operator

variable {a b d : ℝ} {S : Sources}
    {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {W : Bool → Set Slice} {f g : Bool → Slice → Value} {p : Spacetime}

/-- Extend the transverse data, impose the prescribed gauges, solve the
two-leg reduced evolution, remove gauge errors and paste all the jets. -/
theorem cross_geometric (L : LegPatch 1 0 O D G A)
    (hn : Natural 1 0 O G A) (hp : ScreenPositive 1 0 O D G)
    (ht : ∀ i, ∀ p ∈ LegStrip 1 0 O D, A i p 0 = 0)
    (hin : GaugeExtension.Incoming G A a O D)
    (hE : ∀ i, ∀ p ∈ GaugeExtension.box (Icc a 0) O D,
      Lorentzian (G i p) ∧ EinsteinMaxwellAt (G i) (exterior (A i)) ν p)
    (hU : GaugeExtension.UpperFields ν P D G A)
    (hv : 0 < V') (hv' : V' < V) (ho : Icc 0 V ⊆ O) :
    ∃ b ∈ Ioo a 0, ∃ d > 0, ∃ w, Collared L ν b d V' w := by
  obtain ⟨I,K,H,T,_,hK,hr,he,hm⟩ := Continuation.extend hU
  exact cross_with_extension L hn hp ht hin hE hK hr he hm hv hv' ho

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff
open Transverse Chart Chart.TransverseFamily Chart.Einstein Chart.Stereo Matrix
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat)
open scoped Matrix.Norms.Operator

variable {ν W H a b d V V' : ℝ} {O J I : Set ℝ} {D : Set Plane}
    {G : MetricFamily} {A : PotentialFamily} {χ : Bool → Spacetime → Spacetime}
    {w : Bool → Slice → Value} {L : Bool → LegJet Spacetime}

theorem Normalized.cross (h : Normalized w L ν a O J D G A χ)
    (hv : 0 < V') (hv' : V' < V) (ho : Icc 0 V ⊆ O) :
    ∃ b ∈ Ioo a 0, ∃ d > 0, ∃ y, Collared h.long ν b d V' y :=
  cross_geometric h.long h.natural h.positive h.tangent h.incoming h.equations h.upper
    hv hv' ho

end

end NullPenrose.Characteristic.Goursat.Crossing.Upper
