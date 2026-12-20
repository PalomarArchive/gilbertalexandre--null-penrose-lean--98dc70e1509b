module

public import NullPenrose.Restart.LongLegConserved

/-!
# Propagation of the two transverse screen jets from their corner values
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

/-- The remaining first transverse derivatives of geometric interest. -/
structure Transverse (D : Data) (i : Bool) (g : Coord → Mat) (a : Coord → Coord)
    (p : Coord) : Prop where
  metric : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
    pdM g p 1 k l = pdM (D.metric i) p 1 k l
  potential : ∀ k ∈ screen 1 0, pdA a p 1 k = D.η i p k

/-- All the geometric components in (E1), in the orthogonal affine
coordinate gauge. The angular second fundamental forms are written
covariantly before raising a screen index. -/
structure E1 (D : Data) (i : Bool) (g : Coord → Mat) (a : Coord → Coord)
    (p : Coord) : Prop where
  metric : g p = metricTable 0 (D.r (p 0)^2 * σ (p 2) (p 3)^2)
  potential : a p = 0
  affine : pdM g p 1 0 0 = 0
  torsion : ∀ k ∈ screen 1 0, pdM g p 1 0 k = 0
  outgoing : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
    pdM g p 0 k l / 2 = (1 / D.r (p 0)) * g p k l
  incoming : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
    pdM g p 1 k l / 2 = (-D.A i p / (2 * D.r (p 0))) * g p k l
  field : exterior a p = (radiation (D.P i p) (D.η i p 2) (D.η i p 3)).form

namespace Realized

variable {D : Data} {i : Bool} {g : Coord → Mat} {a : Coord → Coord} {Ω : Set Coord}
  {p : Coord} {k l : Index} (H : D.Realized i g a Ω)

include H

theorem incoming_start (hp : p ∈ Ω) (ht : D.Transverse i g a p) :
    incoming 1 0 g p = incoming 1 0 (D.metric i) p := by
  rw [incoming,incoming,H.same hp]
  refine trace_congr fun k hk l hl => ?_
  rw [form,form,ht.metric k hk l hl]

theorem full (hp : p ∈ Ω) (ht : D.Transverse i g a p) : D.E1 i g a p := by
  have hu := H.plane p hp
  have hv := H.radial p hp
  refine ⟨?_,H.potential_zero hp,H.shift p hp 0 (by decide),
    fun k hk => H.shift p hp k (mem_screen.mp hk).1,?_,?_,?_⟩
  · rw [H.same hp,Data.metric,D.height_eq i hu]
  · intro k hk l hl
    rw [(H.joined.matching p hp).tangent 0 (by decide),H.same hp,
      D.radial_metric i hu hv]
    rw [show screen 1 0 = {2,3} by decide] at hk hl
    simp at hk hl
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
      simp [Companion.block,Data.metric,metricTable] <;> ring
  · intro k hk l hl
    rw [ht.metric k hk l hl,H.same hp,D.transverse_metric i hu]
    rw [show screen 1 0 = {2,3} by decide] at hk hl
    simp at hk hl
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
      simp [Companion.block,Data.metric,metricTable,trace] <;> ring
  rw [H.twoForm hp,ht.potential 2 (by decide),ht.potential 3 (by decide)]

variable (hplus : ∀ z ∈ Ω, 0 ≤ z 0)
  (hseg : ∀ z ∈ Ω, ∀ t ∈ Icc 0 (z 0), update z 0 t ∈ Ω)
  (hstart : ∀ z ∈ Ω, z 0 = 0 → D.Transverse i g a z)

include hplus hseg hstart

theorem expansion_transport (hp : p ∈ Ω) :
    incoming 1 0 g p = incoming 1 0 (D.metric i) p := by
  have hv := hseg p hp 0 (left_mem_Icc.mpr (hplus p hp))
  have hz := H.incoming_start hv (hstart _ hv (update_self _ _ _))
  have he := conserved (hplus p hp) (hseg p hp) (fun _ hq => H.expansion_conserved hq)
  rw [hz,sub_self,mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (D.r_pos _).ne' (D.r_pos _).ne'))

theorem transverse_transport (hp : p ∈ Ω) :
    D.Transverse i g a p := by
  have hv := hseg p hp 0 (left_mem_Icc.mpr (hplus p hp))
  have hz := hstart _ hv (update_self _ _ _)
  constructor
  · intro k hk l hl
    have he := conserved (hplus p hp) (hseg p hp) (fun _ hq =>
      H.form_conserved hq (H.expansion_transport hplus hseg hstart hq) hk hl)
    rw [hz.metric k hk l hl,sub_self,zero_div] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (D.r_pos _).ne')
  intro k hk
  have he := conserved (hplus p hp) (hseg p hp) (fun _ hq => H.radiation_conserved hq hk)
  rw [H.angular_component hp hk,H.angular_component hv hk,hz.potential k hk,sub_self] at he
  exact sub_eq_zero.mp he

theorem geometry (hp : p ∈ Ω) : D.E1 i g a p :=
  H.full hp (H.transverse_transport hplus hseg hstart hp)

end Realized
end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
