module

public import NullPenrose.Restart.CompanionGauss

/-!
# An electromagnetic potential with the prescribed values and first derivatives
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

def potential (q : Coord) : Coord :=
  ![-(q 1 * C.P q),-(q 0 * (C.P q + C.electric q)),C.A q,C.B q]

lemma smooth_potential : ContDiff ℝ ∞ C.potential := by
  have hv (i : Index) : ContDiff ℝ ∞ (fun z : Coord => z i) := by fun_prop
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact ((hv 1).mul C.hP).neg
  · exact ((hv 0).mul (C.hP.add C.smooth_electric)).neg
  · exact C.smooth_A
  · exact C.smooth_B

lemma electric_in (q : Coord) : pdA C.potential q 1 0 = -C.P q := by
  change pd 1 (fun z => -(z 1 * C.P z)) q = _
  rw [negative,Fields.pd_product (by fun_prop) C.hP,Component.pd_coordinate,
    C.sP.zero 1 (Or.inr rfl)]
  simp [Component.unit]

lemma electric_out {q : Coord} (h : q 0 = 0) :
    pdA C.potential q 0 1 = -(C.P q + C.electric q) := by
  change pd 0 (fun z => -(z 0 * (C.P z + C.electric z))) q = _
  rw [negative,product_zero (C.hP.add C.smooth_electric) h,ite_eq_left rfl]

lemma matched : C.readings.Matches C.potential := by
  intro q h
  have hv (i : Index) (hi : i ≠ 0) :
      pdA C.potential q i 1 = 0 := by
    change pd i (fun z => -(z 0 * (C.P z + C.electric z))) q = _
    rw [negative,product_zero (C.hP.add C.smooth_electric) h,ite_eq_right hi,neg_zero]
  refine ⟨?_,rfl,?_,?_⟩
  · change pdA C.potential q 1 0 - pdA C.potential q 0 1 = C.electric q
    rw [C.electric_in,C.electric_out h]
    ring
  · change pd 1 C.A q - pdA C.potential q 2 1 = C.t q
    rw [C.transport_A,hv 2 (by decide),sub_zero]
  · change pd 1 C.B q - pdA C.potential q 3 1 = C.z q
    rw [C.transport_B,hv 3 (by decide),sub_zero]

lemma potential_start {q : Coord} (hv : q 1 = 0) :
    C.potential q = ![0,0,C.a q,C.b q] := by
  simp [potential,hv,C.electric_start hv,A,B,primitive_start _ hv]

lemma radiation_start {q : Coord} (hu : q 0 = 0) (hv : q 1 = 0) :
    pdA C.potential q 1 0 = -C.P q ∧ pdA C.potential q 0 1 = 0 ∧
    exterior C.potential q 1 2 = C.e q ∧ exterior C.potential q 1 3 = C.f q := by
  obtain ⟨_,_,ht,hz⟩ := C.matched q hu
  exact ⟨C.electric_in q,by rw [C.electric_out hu,C.electric_start hv,add_neg_cancel,neg_zero],
    ht.trans (C.start hv).2.1,hz.trans (C.start hv).2.2⟩

end Seed
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
