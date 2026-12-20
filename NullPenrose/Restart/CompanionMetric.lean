module

public import NullPenrose.Restart.CompanionConstraints
public import NullPenrose.Restart.PulseComposition

/-!
# Realization of a two-jet by a smooth metric on a short leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff


open GaugeData.Leg

namespace Companion

abbrev Scalar := Coord → ℝ

variable {f : Scalar} {p : Coord}

lemma deriv_const (a : Index) (c : ℝ) (q : Coord) :
    pd a (fun _ => c) q = 0 := _root_.deriv_const _ _

lemma product_zero (hf : ContDiff ℝ ∞ f) (hp : p 0 = 0) (a : Index) :
    pd a (fun z => z 0 * f z) p = if a=0 then f p else 0 := by
  rw [Fields.pd_product (by fun_prop) hf,Component.pd_coordinate,hp]
  simp [Component.unit,eq_comm]

lemma product_mixed (hf : ContDiff ℝ ∞ f) (hp : p 0 = 0) (a b : Index) :
    pd a (pd b (fun z => z 0 * f z)) p =
      (if a=0 then pd b f p else 0) + (if b=0 then pd a f p else 0) := by
  have he : pd b (fun z => z 0 * f z) =
      fun z => Component.unit 0 b * f z + z 0 * pd b f z := by
    funext z
    rw [Fields.pd_product (by fun_prop) hf,Component.pd_coordinate]
  have hp₁ : ContDiff ℝ ∞ (fun z : Coord => z 0 * pd b f z) :=
    (show ContDiff ℝ ∞ (fun z : Coord => z 0) by fun_prop).mul (pd_smooth hf b)
  have hs := ((pd_spec hf p a).const_mul (Component.unit 0 b)).fun_add
    (pd_spec hp₁ p a)
  rw [he,show pd a (fun z => Component.unit 0 b * f z + z 0 * pd b f z) p =
    Component.unit 0 b * pd a f p + pd a (fun z => z 0 * pd b f z) p from hs.deriv,
    product_zero (pd_smooth hf b) hp]
  simp [Component.unit,eq_comm,add_comm]

structure Screen where
  s : Scalar
  x : Scalar
  y : Scalar
  hs : ContDiff ℝ ∞ s
  hx : ContDiff ℝ ∞ x
  hy : ContDiff ℝ ∞ y

namespace Screen

variable (A : Screen)

def metric (z : Coord) : Mat :=
  !![0,-1,0,0; -1,0,z 0*A.x z,z 0*A.y z; 0,z 0*A.x z,A.s z,0; 0,z 0*A.y z,0,A.s z]

def data (q : Coord) : Data where
  s := A.s q
  d i := pd i A.s q
  H := Matrix.of fun i j => pd i (pd j A.s) q
  x := A.x q
  y := A.y q
  X i := pd i A.x q
  Y i := pd i A.y q

lemma hess (q : Coord) : (A.data q).H.IsSymm := by
  ext i j
  exact Component.pd_mixed A.hs j i q

lemma smooth : matrixSmooth A.metric := by
  have hs := A.hs
  have hv : ContDiff ℝ ∞ (fun z : Coord => z 0) := by fun_prop
  have hx := hv.mul A.hx
  have hy := hv.mul A.hy
  intro i j
  fin_cases i <;> fin_cases j <;> simp [metric] <;>
    first | exact hs | exact hx | exact hy | exact contDiff_const

lemma symm (q : Coord) : (A.metric q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric]

set_option maxHeartbeats 1600000 in
lemma jet (hp : p 0 = 0) : metricJet A.metric p = (A.data p).jet := by
  simp only [metricJet,Data.jet,MetricJet.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [metric,data,metricTable,hp]
  · funext a
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pdM,metric,data,block,product_zero A.hx hp,product_zero A.hy hp,deriv_const]
  · funext a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pdM,metric,data,block,product_mixed A.hx hp,product_mixed A.hy hp,deriv_const]

end Screen
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
