module

public import NullPenrose.Restart.CompanionJet

/-!
# Optical and mixed Ricci components on the short leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff


open GaugeData.Leg

namespace Companion

namespace Data
variable (D : Data)

set_option maxHeartbeats 1500000 in
lemma focus (h : D.s ≠ 0) :
    D.jet.Ricci 1 1 = -D.H 1 1 / D.s + D.d 1 ^ 2 / (2 * D.s ^ 2) := by
  simp only [MetricJet.Ricci,MetricJet.principal,MetricJet.gammaDiff,D.variation h,
    quadratic,RadialChart.contraction,D.gamma h,Matrix.add_apply,Matrix.of_apply]
  simp [jet,metricTable_inv h,Fin.sum_univ_four,dualTable,upper,inverseD,block]
  field_simp
  ring

set_option maxHeartbeats 1800000 in
lemma mixed2 (h : D.s ≠ 0) (he : D.H 2 1 = D.H 1 2) :
    D.jet.Ricci 1 2 = (D.X 1 + D.d 1 / D.s * D.x -
      (D.H 1 2 / D.s - D.d 1 * D.d 2 / D.s ^ 2)) / 2 := by
  simp only [MetricJet.Ricci,MetricJet.principal,MetricJet.gammaDiff,D.variation h,
    quadratic,RadialChart.contraction,D.gamma h,Matrix.add_apply,Matrix.of_apply]
  simp [jet,metricTable_inv h,Fin.sum_univ_four,dualTable,upper,inverseD,block,he]
  field_simp
  ring

set_option maxHeartbeats 1800000 in
lemma mixed3 (h : D.s ≠ 0) (he : D.H 3 1 = D.H 1 3) :
    D.jet.Ricci 1 3 = (D.Y 1 + D.d 1 / D.s * D.y -
      (D.H 1 3 / D.s - D.d 1 * D.d 3 / D.s ^ 2)) / 2 := by
  simp only [MetricJet.Ricci,MetricJet.principal,MetricJet.gammaDiff,D.variation h,
    quadratic,RadialChart.contraction,D.gamma h,Matrix.add_apply,Matrix.of_apply]
  simp [jet,metricTable_inv h,Fin.sum_univ_four,dualTable,upper,inverseD,block,he]
  field_simp
  ring

set_option maxHeartbeats 2600000 in
lemma screenTrace (h : D.s ≠ 0) (he : D.H 1 0 = D.H 0 1) :
    (D.jet.Ricci 2 2 + D.jet.Ricci 3 3) / 2 =
      D.H 0 1 - (D.X 2 + D.Y 3) / 2 - (D.x^2 + D.y^2) / 4 -
        ((D.H 2 2 + D.H 3 3) / D.s - (D.d 2 ^ 2 + D.d 3 ^ 2) / D.s ^ 2) / 2 := by
  simp only [MetricJet.Ricci,MetricJet.principal,MetricJet.gammaDiff,D.variation h,
    quadratic,RadialChart.contraction,D.gamma h,Matrix.add_apply,Matrix.of_apply]
  simp [jet,metricTable_inv h,Fin.sum_univ_four,dualTable,upper,inverseD,block,he]
  field_simp
  ring

end Data
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
