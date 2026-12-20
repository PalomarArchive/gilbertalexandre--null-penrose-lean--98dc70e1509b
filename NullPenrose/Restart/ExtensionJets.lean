module

public import NullPenrose.Restart.ExtensionPast

/-!
# Jets and gauge sources inherited from the closed known leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg
open TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
variable {G H J : MetricFamily} {A T W : PotentialFamily}
variable {p : Coord} {i j : Bool}


namespace Window
variable (w : Window O D)
include w

lemma matrix_eq {g h : Coord → Mat} (hg : matrixSmooth g) (hh : matrixSmooth h)
    (he : EqOn g h (Past O D)) (hp : p ∈ strip (O ∩ Iic 0) D) : g p = h p := by
  ext a b
  exact w.extend (fun _ hz => congrArg (fun M : Mat => M a b) (he hz)) (hg a b) (hh a b) hp

lemma matrix_deriv {g h : Coord → Mat}
    (he : EqOn g h (Past O D)) (k : Index) :
    EqOn (fun p => pdM g p k) (fun p => pdM h p k) (Past O D) := by
  intro z hz
  ext a b
  exact w.deriv (f := fun q => g q a b) (g := fun q => h q a b)
    (fun _ hy => congrArg (fun M : Mat => M a b) (he hy)) k hz

lemma jet {g h : Coord → Mat} (hg : matrixSmooth g) (hh : matrixSmooth h)
    (he : EqOn g h (Past O D)) (hp : p ∈ strip (O ∩ Iic 0) D) :
    metricJet g p = metricJet h p := by
  have h₁ : pdM g p = pdM h p := funext fun k =>
    w.matrix_eq (pdM_smooth hg k) (pdM_smooth hh k) (w.matrix_deriv he k) hp
  have h₂ (k l : Index) :
      pdM (fun z => pdM g z l) p k = pdM (fun z => pdM h z l) p k :=
    w.matrix_eq (pdM_smooth (pdM_smooth hg l) k) (pdM_smooth (pdM_smooth hh l) k)
      (w.matrix_deriv (w.matrix_deriv he l) k) hp
  unfold metricJet
  rw [w.matrix_eq hg hh he hp,h₁]
  simp only [h₂]

lemma form_deriv {a b : Coord → Coord} (he : EqOn a b (Past O D)) :
    EqOn (pdA a) (pdA b) (Past O D) := by
  intro z hz
  ext k l
  exact w.deriv (f := fun q => a q l) (g := fun q => b q l)
    (fun _ hy => congrFun (he hy) l) k hz

lemma field {a b : Coord → Coord} (he : EqOn a b (Past O D)) :
    EqOn (exterior a) (exterior b) (Past O D) := by
  intro z hz
  ext k l
  exact congrArg₂ (· - ·) (congrArg (fun M : Mat => M k l) (w.form_deriv he hz))
    (congrArg (fun M : Mat => M l k) (w.form_deriv he hz))

lemma form_jet {a b : Coord → Coord} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (he : EqOn a b (Past O D)) (hp : p ∈ strip (O ∩ Iic 0) D) :
    a p = b p ∧ pdA a p = pdA b p := by
  constructor
  · funext k
    exact w.extend (fun _ hz => congrFun (he hz) k)
      (contDiff_pi.mp ha k) (contDiff_pi.mp hb k) hp
  · exact w.matrix_eq (fun s t => pd_smooth (contDiff_pi.mp ha t) s)
      (fun s t => pd_smooth (contDiff_pi.mp hb t) s) (w.form_deriv he) hp

end Window

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
