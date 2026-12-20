module

public import NullPenrose.Restart.PulseCoordinateJet
public import NullPenrose.Characteristic.LegTarget

/-!
# Conformal screen jets on the short characteristic leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff


open GaugeData.Leg

namespace Companion

/-- The generator is slot 1, transverse is slot 0. The screen metric is
s times the coordinate Euclidean form. The only free mixed derivatives on
the initial surface are recorded by x and y. -/
structure Data where
  s : ℝ
  d : Coord
  H : Mat
  x : ℝ
  y : ℝ
  X : Coord
  Y : Coord

def block (s x y : ℝ) : Mat :=
  !![0,0,0,0; 0,0,x,y; 0,x,s,0; 0,y,0,s]

namespace Data
variable (D : Data)

def jet : MetricJet where
  value := metricTable 0 D.s
  first a := block (D.d a) (if a=0 then D.x else 0) (if a=0 then D.y else 0)
  second a b := block (D.H a b)
    ((if a=0 then D.X b else 0) + (if b=0 then D.X a else 0))
    ((if a=0 then D.Y b else 0) + (if b=0 then D.Y a else 0))

def upper : Index → Mat :=
  let w := D.d 1 / (2*D.s)
  let z := D.d 0 / (2*D.s)
  let a := D.d 2 / (2*D.s)
  let b := D.d 3 / (2*D.s)
  ![!![0,0,-D.x/2,-D.y/2; 0,0,0,0; -D.x/2,0,D.d 1/2,0; -D.y/2,0,0,D.d 1/2],
    !![0,0,0,0; 0,0,D.x/2,D.y/2; 0,D.x/2,D.d 0/2,0; 0,D.y/2,0,D.d 0/2],
    !![0,D.x/(2*D.s),z,0; D.x/(2*D.s),0,w,0; z,w,a,b; 0,0,b,-a],
    !![0,D.y/(2*D.s),0,z; D.y/(2*D.s),0,0,w; 0,0,-b,a; z,w,a,b]]

def inverseD (a : Index) : Mat :=
  let x := if a=0 then D.x/D.s else 0
  let y := if a=0 then D.y/D.s else 0
  let e := -D.d a/D.s^2
  !![0,0,x,y; 0,0,0,0; x,0,e,0; y,0,0,e]

set_option maxHeartbeats 1000000 in
lemma variation (h : D.s ≠ 0) (a : Index) : D.jet.variation a = D.inverseD a := by
  simp only [MetricJet.variation,jet,metricTable_inv h]
  ext i j
  simp only [Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [dualTable,block,inverseD] <;> (try split_ifs) <;> ring

set_option maxHeartbeats 1500000 in
lemma gamma (h : D.s ≠ 0) : D.jet.gamma = D.upper := by
  funext k
  ext i j
  simp only [MetricJet.gamma,jet,metricTable_inv h,Matrix.of_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four,dualTable,block,upper] <;> ring

end Data
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
