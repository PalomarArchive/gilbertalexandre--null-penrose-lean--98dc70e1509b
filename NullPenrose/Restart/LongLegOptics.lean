module

public import NullPenrose.Restart.LongLegScreen

/-!
# Transport of the transverse expansion and the full second form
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

theorem round_pair {s r : ℝ} (hs : s ≠ 0) (Q : Index → Index → ℝ) {k : Index}
    (hk : k ∈ screen 1 0) (l : Index) :
    GaugeData.Leg.pair 1 0 (metricTable 0 s)
        (fun a b => Companion.block (2 / r * s) 0 0 a b / 2) Q k l =
      Q k l / r := by
  rw [show screen 1 0 = {2,3} by decide] at hk
  simp at hk
  simp only [GaugeData.Leg.pair,lift,metricTable_inv hs,show screen 1 0 = {2,3} by decide]
  rcases hk with rfl|rfl <;> simp [Companion.block,dualTable] <;> field_simp

namespace Data

variable {D : Data} {i : Bool} {g : Coord → Mat} {p : Coord} {k l : Index}

theorem round_transport (hp : p 1 = 0) (hv : p 0 ∈ D.interval)
    (hG : g p = D.metric i p)
    (hT : pdM g p 0 = pdM (D.metric i) p 0)
    (hg : matrixSmooth g) (hs : (pdM g p 1).IsSymm)
    (hk : k ∈ screen 1 0) (hl : l ∈ screen 1 0) :
    transportForm 1 0 g p k l =
      pd 0 (fun z => pdM g z 1 k l) p / 2 - pdM g p 1 k l / D.r (p 0) := by
  have hf : form (pdM g p) 0 =
      fun a b => Companion.block (2 / D.r (p 0) * D.height i p) 0 0 a b / 2 := by
    funext a b
    rw [form,hT,D.radial_metric i hp hv]
  simp only [transportForm,mixed_eq hg,hG,hf]
  rw [metric,round_pair (D.height_pos i hp).ne' _ hk,
    round_pair (D.height_pos i hp).ne' _ hl]
  rw [form,form,hs.apply k l]
  ring

namespace Realized

variable {a : Coord → Coord} {Ω : Set Coord} (H : D.Realized i g a Ω)

include H

theorem theta (hp : p ∈ Ω) : GaugeData.Leg.expansion 1 0 (g p) (pdM g p) 0 =
    2 / D.r (p 0) := by
  rw [← D.theta i (H.plane p hp) (H.radial p hp),GaugeData.Leg.expansion,
    GaugeData.Leg.expansion,H.same hp,(H.joined.matching p hp).tangent 0 (by decide)]

theorem incoming_ode (hp : p ∈ Ω) :
    pd 0 (incoming 1 0 g) p - pd 0 (incoming 1 0 (D.metric i)) p =
      -(2 / D.r (p 0)) * (incoming 1 0 g p - incoming 1 0 (D.metric i) p) := by
  have hz := H.joined.ricci_trace hp
  rw [trace_zero (fun _ hk _ hl => sub_eq_zero.mpr (H.angular_ricci hp hk hl)),H.theta hp] at hz
  linear_combination -hz/2

theorem form_ode (hp : p ∈ Ω)
    (he : incoming 1 0 g p = incoming 1 0 (D.metric i) p)
    (hk : k ∈ screen 1 0) (hl : l ∈ screen 1 0) :
    pd 0 (fun z => pdM g z 1 k l) p - pd 0 (fun z => pdM (D.metric i) z 1 k l) p =
      (pdM g p 1 k l - pdM (D.metric i) p 1 k l) / D.r (p 0) := by
  have hv := H.radial p hp
  have hu := H.plane p hp
  have ht := (H.joined.matching p hp).tangent 0 (by decide)
  have hs := (H.joined.matching p hp).left.symmetric 1
  have hs' := (H.joined.matching p hp).right.symmetric 1
  have hr := H.joined.ricci_diff hp hk hl
  rw [H.angular_ricci hp hk hl,sub_self,he,sub_self,zero_mul,add_zero,
    round_transport hu hv (H.same hp) ht H.metric hs hk hl,
    round_transport hu hv (g := D.metric i) rfl rfl (D.metric_smooth i) hs' hk hl,
    H.theta hp,GaugeData.Leg.form,GaugeData.Leg.form] at hr
  linear_combination -hr

end Realized
end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
