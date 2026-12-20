module

public import NullPenrose.Restart.CompanionExtension

/-!
# Null Einstein–Maxwell data on the companion characteristic
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff


open GaugeData.Leg

namespace Companion

open NullPenrose.Characteristic

namespace Seed

variable (C : Seed)


variable (ν : ℝ) {q : Coord}

lemma nondegenerate (h : q 0 = 0) : (C.screen ν).s q ≠ 0 := by
  rw [C.on_leg ν h]
  exact (C.area_pos q).ne'

lemma values (h : q 0 = 0) : C.metric ν q = metricTable 0 (C.area q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric,Screen.metric,metricTable,C.on_leg ν h,h]

lemma nullBlock (h : q 0 = 0) : NullBlock 0 1 (C.metric ν q) := by
  have he := congrArg MetricJet.value ((C.screen ν).jet h)
  change C.metric ν q = _ at he
  rw [he]
  exact ((C.screen ν).data q).frame (C.nondegenerate ν h)

lemma affine (p : Coord) : pdM (C.metric ν) p 0 1 1 = 0 := by
  change pd 0 (fun _ => 0) p = 0
  exact deriv_const 0 0 p

lemma tangential (h : q 0 = 0) : C.potential q 1 = 0 := by simp [potential,h]

lemma equations (h : q 0 = 0) (hr : 1/2 < C.raw q) :
    Constraints 0 1 (C.metric ν) C.potential ν q := by
  refine C.readings.constraints (C.screen ν) C.potential h (C.nondegenerate ν h)
    C.matched ?_
  have eq (i : Index) (hi : i ≠ 0) := C.tangent_rate ν hi h
  have he (i j : Index) (hi : i ≠ 0) (hj : j ≠ 0) := C.tangent_hessian ν hi hj h
  constructor <;>
    simp only [Screen.data,Matrix.of_apply,Readings.imposed,readings,C.on_leg ν h,
      eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),C.transverse_rate ν h,
      he 1 1 (by decide) (by decide),he 1 2 (by decide) (by decide),
      he 1 3 (by decide) (by decide),he 2 2 (by decide) (by decide),he 3 3 (by decide) (by decide)]
  · exact C.focusing hr
  · exact C.gauss q
  · exact C.mixed₂ q
  · exact C.mixed₃ q
  · rfl
end Seed
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
