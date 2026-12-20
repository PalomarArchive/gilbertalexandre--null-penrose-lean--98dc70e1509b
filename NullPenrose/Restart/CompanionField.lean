module

public import NullPenrose.Restart.CompanionJet

/-!
# Electric current and the radiative stress on a null screen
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

/-- Components with electric scalar P = F₁₀ and oriented magnetic density B = F₂₃. -/
structure Radiation where
  P : ℝ
  B : ℝ
  t : ℝ
  z : ℝ
  n : ℝ
  m : ℝ

def Radiation.form (F : Radiation) : Mat :=
  !![0,-F.P,F.n,F.m; F.P,0,F.t,F.z; -F.n,-F.t,0,F.B; -F.m,-F.z,-F.B,0]

variable (F : Radiation)

set_option maxHeartbeats 1800000 in
lemma electric (h : D.s ≠ 0) (dF : Index → Mat) (hs : dF 0 1 1 = 0) :
    D.jet.current F.form dF 1 = -dF 1 0 1 + D.d 1 / D.s * F.P +
      (dF 2 2 1 + dF 3 3 1) / D.s := by
  simp only [MetricJet.current,D.gamma h]
  simp [jet,metricTable_inv h,Fin.sum_univ_four,dualTable,upper,Radiation.form,hs]
  field_simp
  ring

def flux := stress D.jet.value F.form

set_option maxHeartbeats 2600000 in
lemma stress_components (h : D.s ≠ 0) :
    D.flux F 1 1 = 2 * (F.t^2 + F.z^2)/D.s ∧
    D.flux F 1 2 = 2 * (F.P * F.t + F.B / D.s * F.z) ∧
    D.flux F 1 3 = 2 * (F.P * F.z - F.B / D.s * F.t) ∧
    (D.flux F 2 2 + D.flux F 3 3) / 2 = D.s * F.P^2 + F.B^2 / D.s := by
  simp only [flux,stress,raised,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,
    Matrix.transpose_apply,smul_eq_mul]
  simp only [jet,metricTable_inv h]
  simp [Fin.sum_univ_four,dualTable,metricTable,Radiation.form]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

end Data
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
