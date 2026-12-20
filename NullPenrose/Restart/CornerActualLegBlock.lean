module

public import NullPenrose.Characteristic.QuasilinearUpperFrame

/-!
# A graph-adapted null basis for the reversed long leg
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

def e (i : Index) : Spacetime := Pi.single i 1

def embed (w : Plane) : Spacetime := ![0,0,w 0,w 1]

def graphTangent (k : Plane →L[ℝ] ℝ) (w : Plane) : Spacetime := embed w + k w • e 0

def sharp (G : Mat) (k : Plane →L[ℝ] ℝ) : Spacetime :=
  G⁻¹ *ᵥ ![0,0,k ![1,0],k ![0,1]]

def unscaled (G : Mat) (k : Plane →L[ℝ] ℝ) : Spacetime :=
  e 1 + sharp G k + (pair G (sharp G k) (sharp G k) / 2) • e 0

def normal (G : Mat) (k : Plane →L[ℝ] ℝ) (c : ℝ) : Spacetime :=
  (-c⁻¹) • unscaled G k

variable {G : Mat} (h : NullBlock 1 0 G) (k : Plane →L[ℝ] ℝ)
    (v : Spacetime) (w : Plane) {c : ℝ}

theorem immersion : Injective (graphTangent k) := by
  intro v w he
  funext i
  have h₂ := congrFun he 2
  have h₃ := congrFun he 3
  fin_cases i
  · simpa [graphTangent,e,embed,Pi.single_apply] using h₂
  · simpa [graphTangent,e,embed,Pi.single_apply] using h₃

include h

theorem generator : pair G (e 0) v = -v 1 := by
  simp [RadialChart.pair,e,mulVec,dotProduct,Pi.single_apply,h.generator,ite_mul]

theorem transverse : pair G (e 1) v = -v 0 := by
  simp [RadialChart.pair,e,mulVec,dotProduct,Pi.single_apply,h.transverse,ite_mul]

theorem sharp_pair : pair G (sharp G k) v = k ![v 2,v 3] := by
  rw [Normal.pair_symm h.symm,RadialChart.pair,sharp,mulVec_mulVec,h.inverse,one_mulVec]
  rw [show (![v 2,v 3] : Plane) = v 2 • ![1,0] + v 3 • ![0,1] by
    funext i
    fin_cases i <;> simp]
  rw [map_add,map_smul,map_smul]
  simp [dotProduct,Fin.sum_univ_four]

theorem zero_sharp : pair G (sharp G k) (e 0) = 0 := by
  rw [sharp_pair h]
  have he : (![(e 0) 2,(e 0) 3] : Plane) = 0 := by
    funext i
    fin_cases i <;> simp [e]
  rw [he,map_zero]

theorem one_sharp : pair G (sharp G k) (e 1) = 0 := by
  rw [sharp_pair h]
  have he : (![(e 1) 2,(e 1) 3] : Plane) = 0 := by
    funext i
    fin_cases i <;> simp [e]
  rw [he,map_zero]

omit h in
theorem unscaled_pair : pair G (unscaled G k) v =
    pair G (e 1) v + pair G (sharp G k) v +
      pair G (sharp G k) (sharp G k) / 2 * pair G (e 0) v := by
  simp only [RadialChart.pair,unscaled,add_dotProduct,smul_dotProduct,smul_eq_mul]

theorem unscaled_normalized : pair G (unscaled G k) (e 0) = -1 := by
  rw [unscaled_pair, zero_sharp h,transverse h,generator h]
  simp [e]

theorem unscaled_null : pair G (unscaled G k) (unscaled G k) = 0 := by
  rw [unscaled_pair,Normal.pair_symm h.symm (e 1),Normal.pair_symm h.symm (sharp G k),
    Normal.pair_symm h.symm (e 0),unscaled_normalized h,unscaled_pair,unscaled_pair,
    one_sharp h,Normal.pair_symm h.symm (e 1) (sharp G k),one_sharp h,
    Normal.pair_symm h.symm (e 0) (sharp G k),zero_sharp h,
    transverse h,generator h]
  simp [e]
  ring

theorem unscaled_angular : pair G (unscaled G k) (graphTangent k w) = 0 := by
  have he : (![(graphTangent k w) 2,(graphTangent k w) 3] : Plane) = w := by
    funext i
    fin_cases i <;> simp [graphTangent,e,embed]
  rw [unscaled_pair,transverse h,generator h,sharp_pair h,he]
  simp [graphTangent,e,embed]

omit h in
theorem pair_left (a : ℝ) (u v : Spacetime) : pair G (a • u) v = a * pair G u v :=
  smul_dotProduct _ _ _

omit h in
theorem pair_right (a : ℝ) (u v : Spacetime) : pair G u (a • v) = a * pair G u v := by
  rw [RadialChart.pair,mulVec_smul,dotProduct_smul]
  rfl

theorem isOpposite (hc : 0 < c) {A : Plane →L[ℝ] Spacetime}
    (ha : ∀ w, A w = graphTangent k w) :
    IsOpposite G ((-c) • e 0) A (normal G k c) := by
  refine ⟨?_,?_,fun w => ?_⟩
  · rw [normal,pair_left,pair_right,unscaled_null h,mul_zero,mul_zero]
  · rw [normal,pair_left,pair_right,unscaled_normalized h]
    field_simp
  · rw [normal,pair_left,ha,unscaled_angular h,mul_zero]

theorem normalized_component : normal G k c 1 = -c⁻¹ := by
  have hn := unscaled_normalized h k
  rw [Normal.pair_symm h.symm,generator h,neg_inj] at hn
  rw [normal,Pi.smul_apply,smul_eq_mul,hn,mul_one]

theorem tangent_null (c : ℝ) : pair G ((-c) • e 0) ((-c) • e 0) = 0 := by
  rw [pair_left,pair_right,generator h]
  simp [e]

theorem tangent_angular (c : ℝ) : pair G ((-c) • e 0) (graphTangent k w) = 0 := by
  rw [pair_left,generator h]
  simp [graphTangent,embed,e]


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
