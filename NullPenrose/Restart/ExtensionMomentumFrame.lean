module

public import NullPenrose.Characteristic.LegRicci

/-!
# Affine component data on the transverse leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData (gamma Directional)
open GaugeData.Leg

namespace ExtensionMomentum

/-- The leg may be restricted to a finite interval and an angular patch. -/
structure Frame (g : Coord → Mat) (Ω : Set Coord) : Prop where
  smooth : matrixSmooth g
  symmetric : ∀ z, (g z).IsSymm
  through : ∀ z ∈ Ω, Through 0 Ω z
  axis : ∀ z ∈ Ω, z 0 = 0
  block : ∀ z ∈ Ω, NullBlock 0 1 (g z)
  affine : ∀ z ∈ Ω, pdM g z 0 1 1 = 0

def theta (g : Coord → Mat) (p : Coord) :=
  GaugeData.Leg.expansion 0 1 (g p) (pdM g p) 1

def cross (g : Coord → Mat) (a : Coord → Coord) (ν : ℝ) (p : Coord) :=
  angularTrace 0 1 (g p) (EinsteinResidual g a ν p)

lemma Frame.jet {g : Coord → Mat} {Ω : Set Coord} {p : Coord}
    (F : Frame g Ω) (hp : p ∈ Ω) : BlockJet 0 1 (g p) (pdM g p) :=
  blockJet F.smooth F.symmetric F.block hp (F.through p hp)

end ExtensionMomentum
end NullPenrose.ShearedFit.RN.Pulse.Development
