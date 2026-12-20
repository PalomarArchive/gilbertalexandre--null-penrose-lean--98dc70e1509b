module

public import NullPenrose.Restart.LongLegRealized

/-!
# The angular Ricci tensor and stress of the round data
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

namespace Screen

variable (D : Screen)

set_option maxHeartbeats 2700000 in
theorem isotropic (h : D.s ≠ 0) :
    D.model.jet.Ricci 2 2 = D.model.jet.Ricci 3 3 := by
  simp only [MetricJet.Ricci,MetricJet.principal,MetricJet.gammaDiff,D.model.variation h,
    quadratic,RadialChart.contraction,D.model.gamma h,Matrix.add_apply,Matrix.of_apply]
  simp [Companion.Data.jet,model,metricTable_inv h,Fin.sum_univ_four,dualTable,
    Companion.Data.upper,Companion.Data.inverseD,Companion.block]
  field_simp
  ring

set_option maxHeartbeats 2000000 in
theorem cross_zero (h : D.s ≠ 0) (hs : D.H.IsSymm) :
    D.model.jet.Ricci 2 3 = 0 ∧ D.model.jet.Ricci 3 2 = 0 := by
  have he : D.H 3 2 = D.H 2 3 := hs.apply 2 3
  simp only [MetricJet.Ricci,MetricJet.principal,MetricJet.gammaDiff,D.model.variation h,
    quadratic,RadialChart.contraction,D.model.gamma h,Matrix.add_apply,Matrix.of_apply]
  simp [Companion.Data.jet,model,metricTable_inv h,Fin.sum_univ_four,dualTable,
    Companion.Data.upper,Companion.Data.inverseD,Companion.block,he]
  constructor <;> field_simp <;> ring

theorem screen_curvature {ν P Pe : ℝ} (h : D.s ≠ 0) (hs : D.H.IsSymm)
    (L : D.Laws ν P Pe) {k l : Index} (hk : k ∈ screen 1 0) (hl : l ∈ screen 1 0) :
    D.model.jet.Ricci k l = (P^2 - 3*ν) * D.model.jet.value k l := by
  have ht := D.model.screenTrace h (hs.apply 0 1)
  change (D.model.jet.Ricci 2 2 + D.model.jet.Ricci 3 3) / 2 = D.H 0 1 -
    (0+0)/2 - (0^2+0^2)/4 -
    ((D.H 2 2 + D.H 3 3) / D.s - (D.d 2 ^ 2 + D.d 3 ^ 2) / D.s ^ 2) / 2 at ht
  rw [L.cross,D.isotropic h] at ht
  have hm : D.model.jet.Ricci 3 3 = (P^2 - 3*ν) * D.s := by linear_combination ht
  obtain ⟨hz,hw⟩ := D.cross_zero h hs
  rw [show screen 1 0 = {2,3} by decide] at hk hl
  simp at hk hl
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl
  · exact (D.isotropic h).trans hm
  · rw [hz,show D.model.jet.value 2 3 = 0 from rfl,mul_zero]
  · rw [hw,show D.model.jet.value 3 2 = 0 from rfl,mul_zero]
  exact hm

end Screen

set_option maxHeartbeats 2000000 in
theorem angular_stress {s : ℝ} (h : s ≠ 0) (P n m : ℝ)
    {k l : Index} (hk : k ∈ screen 1 0) (hl : l ∈ screen 1 0) :
    stress (metricTable 0 s) (radiation P n m).form k l =
      P^2 * metricTable 0 s k l := by
  rw [show screen 1 0 = {2,3} by decide] at hk hl
  simp at hk hl
  simp only [stress,raised,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,
    Matrix.transpose_apply,smul_eq_mul,metricTable_inv h]
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp [Fin.sum_univ_four,dualTable,metricTable,Companion.Data.Radiation.form,radiation] <;>
    ring

namespace Data
namespace Realized

variable {D : Data} {i : Bool} {g : Coord → Mat} {a : Coord → Coord} {Ω : Set Coord}
  {p : Coord} {k l : Index} (H : D.Realized i g a Ω)

include H

theorem angular_ricci (hp : p ∈ Ω) (hk : k ∈ screen 1 0) (hl : l ∈ screen 1 0) :
    RadialChart.ricci g p k l = RadialChart.ricci (D.metric i) p k l := by
  have h₁ := H.plane p hp
  have h₂ := H.radial p hp
  have hs := (D.height_pos i h₁).ne'
  rw [H.ricci hp,H.same hp,H.twoForm hp,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,jet_ricci (D.metric_smooth i) (D.block i h₁).unit,D.jet]
  rw [(D.screenJet i p).screen_curvature hs (D.hess i p) (D.laws i h₁ h₂) hk hl]
  change stress (metricTable 0 (D.height i p)) _ k l - 3*D.ν * D.metric i p k l =
    (D.P i p ^ 2 - 3*D.ν) * D.metric i p k l
  rw [angular_stress hs _ _ _ hk hl, sub_mul]
  rfl

end Realized
end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
