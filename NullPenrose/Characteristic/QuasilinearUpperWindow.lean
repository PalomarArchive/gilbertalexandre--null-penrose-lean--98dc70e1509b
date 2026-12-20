module

public import NullPenrose.Characteristic.QuasilinearUpperShort
public import NullPenrose.Restart.CornerGlobalPhysical
public import NullPenrose.Restart.CornerActualCongrStereo

/-!
# A reversed long leg inside the initial development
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

/-- The long leg lies inside an old smooth development, with the
opposite null vector pointing towards the known side for negative
values of the new transverse parameter. -/
structure Window (ν W H : ℝ) (I : Set ℝ) (w : Bool → Slice → Value)
    (L : Bool → LegJet Spacetime) : Prop where
  positive : 0 < W
  depth : 0 < H
  opened : IsOpen I
  zero : 0 ∈ I
  smooth : ∀ i, ContDiff ℝ ∞ (w i)
  coherent : Global.Coherent w
  physical : ∀ i q, q.1 ∈ Icc 0 W → q.2.1 ∈ Icc 0 H → Global.Physical ν (w i) q
  directed : ∀ i z, z.1 ∈ I → (L i).Directed (metric (w i)) z
  height : ∀ i z, z.1 ∈ I → (L i).point z 0 ∈ Ioo 0 H
  base : ∀ i z, (L i).point z 1 = 0
  angle : ∀ i z, (fromChart ((L i).point z)).2.2 = z.2
  negative : ∀ i z, z.1 ∈ I → (L i).normal z 1 < 0
  potential : ∀ i z, z.1 ∈ I →
    (L i).tangent z ⬝ᵥ Einstein.potential (w i) ((L i).point z) = 0
  torsion : ∀ i x w', (L i).torsion (metric (w i)) x w' = 0
  changes : ∀ i j t x, t ∈ I → x ∈ Global.overlap i j →
    (L j).point (t,angleChange i j x) = Φ i j ((L i).point (t,x)) ∧
    (L j).normal (t,angleChange i j x) =
      fderiv ℝ (Φ i j) ((L i).point (t,x)) ((L i).normal (t,x))

end NullPenrose.Characteristic.Goursat.Crossing.Upper
