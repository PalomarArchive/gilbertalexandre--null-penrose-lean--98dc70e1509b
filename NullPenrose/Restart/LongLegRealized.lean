module

public import NullPenrose.Restart.LongLegSeed
public import NullPenrose.Characteristic.LegRicci
public import NullPenrose.Restart.CornerGaugeRecovery

/-!
# Comparison of a realized geometry with the round initial jet
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData.Leg

open NullPenrose.Characteristic.Goursat.Chart
open Stereo

namespace LongLeg

namespace Data

/-- Only the low-weight transverse components are prescribed. The
screen shear and the angular Maxwell components are free at this stage. -/
structure Realized (D : Data) (i : Bool) (g : Coord → Mat) (a : Coord → Coord)
    (Ω : Set Coord) : Prop where
  metric : matrixSmooth g
  symmetric : ∀ z, (g z).IsSymm
  potential : ContDiff ℝ ∞ a
  plane : ∀ z ∈ Ω, z 1 = 0
  radial : ∀ z ∈ Ω, z 0 ∈ D.interval
  through : ∀ z ∈ Ω, Through 1 Ω z
  same : EqOn g (D.metric i) Ω
  field : EqOn a (D.potential i) Ω
  shift : ∀ z ∈ Ω, ∀ k, k ≠ 1 → pdM g z 1 0 k = 0
  electric : ∀ z ∈ Ω, pdA a z 1 0 = -D.P i z
  equations : ∀ z ∈ Ω, EinsteinMaxwellAt g (exterior a) D.ν z

namespace Realized

variable {D : Data} {i : Bool} {g : Coord → Mat} {a : Coord → Coord} {Ω : Set Coord}
  {p : Coord} {k l : Index} (H : D.Realized i g a Ω)

include H

theorem joined : Joined 1 0 g (D.metric i) Ω := by
  refine ⟨H.metric,D.metric_smooth i,H.through,H.same,?_,fun p _ => D.mixed i p 0⟩
  intro z hz
  have he : ∀ q ∈ Ω, NullBlock 1 0 (g q) := fun q hq => by
    rw [H.same hq]
    exact D.block i (H.plane q hq)
  refine ⟨blockJet H.metric H.symmetric he hz (H.through z hz),?_,?_,?_⟩
  · rw [H.same hz]
    exact blockJet (D.metric_smooth i) (D.symmetric i)
      (fun q hq => D.block i (H.plane q hq)) hz (H.through z hz)
  · intro r hr
    ext k l
    exact (H.through z hz).partial hr (H.metric k l) (D.metric_smooth i k l)
      (fun _ hq => congrFun (congrFun (H.same hq) k) l) hz
  intro r hr
  rw [H.shift z hz r hr,D.mixed]

theorem tangent_zero (hp : p ∈ Ω) (hk : k ≠ 1) (l : Index) : pdA a p k l = 0 :=
  (H.through p hp).constant hk (GaugeData.Directional.of_smooth
    (contDiff_pi.mp H.potential l) k) (c := 0) (fun z hz => by
      rw [H.field hz,D.potential_zero i (H.plane z hz)]; rfl) hp

theorem twoForm (hp : p ∈ Ω) :
    exterior a p = (radiation (D.P i p) (pdA a p 1 2) (pdA a p 1 3)).form := by
  rw [exterior_eq]
  ext k l
  simp only [Matrix.sub_apply,Matrix.transpose_apply]
  fin_cases k <;> fin_cases l <;>
    simp [radiation,Companion.Data.Radiation.form,H.electric p hp,
      H.tangent_zero hp (by decide : (0:Index) ≠ 1),
      H.tangent_zero hp (by decide : (2:Index) ≠ 1),
      H.tangent_zero hp (by decide : (3:Index) ≠ 1)]

theorem potential_zero (hp : p ∈ Ω) : a p = 0 :=
  (H.field hp).trans (D.potential_zero _ (H.plane p hp))

theorem angular_component (hp : p ∈ Ω) (hk : k ∈ screen 1 0) :
    exterior a p 1 k = pdA a p 1 k := by
  rw [exterior_eq,Matrix.sub_apply,Matrix.transpose_apply,
    H.tangent_zero hp (mem_screen.mp hk).1,sub_zero]

theorem axial_components (hp : p ∈ Ω) (hk : k ≠ 1) (hl : l ≠ 1) :
    exterior a p k l = 0 := by
  rw [exterior_eq,Matrix.sub_apply,Matrix.transpose_apply,
    H.tangent_zero hp hk,H.tangent_zero hp hl,sub_self]

theorem regular (hp : p ∈ Ω) : Gauge.Regular g p :=
  Gauge.regular_at (fun k l => (H.metric k l).contDiffAt)
    (Eventually.of_forall H.symmetric) (H.equations p hp).nonsingular

theorem ricci (hp : p ∈ Ω) :
    RadialChart.ricci g p = stress (g p) (exterior a p) - (3*D.ν) • g p :=
  (GaugeWave.einstein_iff (H := exterior a) (H.regular hp)).mp (H.equations p hp).einstein

end Realized
end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
