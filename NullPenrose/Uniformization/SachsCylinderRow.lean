module

public import NullPenrose.Uniformization.SachsCylinderTrace

/-!
# The outgoing Einstein row in the physical luminosity frame

Two derivatives tangent to the sheet suffice. Scalar curvature cancels
the component with two transverse slots in the null-pair contraction.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Foliation

open Jet
open Sachs.Metric (Dir Label)

variable {D : Cylinder} {a r : ℝ} {X : Fields} {L : D.Foliation a}

def component (L : D.Foliation a) (X : Fields) (T : Tetrad)
    (r : ℝ) (x : Sph) (A B : Dir) (C : Label) : Event :=
  L.raised X r x (T.R D.M (L.chart (r,pt x)) (L.frame (spatial A) (r,pt x))
    (L.frame (spatial B) (r,pt x)) (L.frame C (r,pt x)))

namespace Physical

variable (H : L.Physical X) (hr : a < r) {x : Sph} {T : Tetrad}
    (ht : T.Valid D.M (L.chart (r,pt x)))
include hr ht

local notation "y₀" => L.chart (r,pt x)
local notation "F" => fun b => L.frame b (r,pt x)
local notation "R" => T.R D.M (L.chart (r,pt x))
local notation "Ric" => T.ricci D.M (L.chart (r,pt x))

lemma R_first (u v w : Event) : R u u v w = 0 := by
  obtain ⟨a,b,h⟩ := L.pair_exists hr x
  rw [(h.valid (L.split hr x)).R_eq ht,Tetrad.R_standard,D.M.R_first]

lemma R_last (u v w : Event) : R u v w w = 0 := by
  obtain ⟨a,b,h⟩ := L.pair_exists hr x
  rw [(h.valid (L.split hr x)).R_eq ht,Tetrad.R_standard,D.M.R_last]

lemma R_flip (u v w z : Event) : R u v w z = R w z u v := by
  obtain ⟨a,b,h⟩ := L.pair_exists hr x
  rw [(h.valid (L.split hr x)).R_eq ht,Tetrad.R_standard,Tetrad.R_standard,D.M.R_flip]

lemma R_swap (u v w z : Event) : R u v w z = -R u v z w := by
  obtain ⟨a,b,h⟩ := L.pair_exists hr x
  rw [(h.valid (L.split hr x)).R_eq ht,Tetrad.R_standard,Tetrad.R_standard,D.M.R_skew']

lemma ricci_symm (u v : Event) : Ric u v = Ric v u := by
  obtain ⟨a,b,h⟩ := L.pair_exists hr x
  rw [(h.valid (L.split hr x)).ricci_eq ht,Tetrad.ricci_standard,Tetrad.ricci_standard,
    D.M.ricci_symm]

include H

lemma ricci (u v : Event) :
    Ric u v =
      -R ((F) .out) u v ((F) .inward) - R ((F) .inward) u v ((F) .out) +
      ∑ i, ∑ j, (product X).qInv r x i j *
        R ((F) (.axis i)) u v ((F) (.axis j)) := by
  change T.trace (fun a b => R a u v b) = _
  exact H.trace hr ht (fun _ => T.R1 D.M _ ..) (fun _ => T.R4 D.M _ ..)

lemma outgoing_row :
    T.einstein D.M 0 y₀ ((F) .out) ((F) .out) =
      ∑ i, (L.component X T r x (some i) none .out).2.2 i := by
  rw [Tetrad.einstein,H.ricci hr ht,R_first hr ht,R_last hr ht,H.out_null hr]
  simp [component,raised,Sachs.Metric.liftForm,spatial]

lemma mixed_row (i : Idx) :
    T.einstein D.M 0 y₀ ((F) .out) ((F) (.axis i)) =
      (∑ j, (L.component X T r x (some j) (some i) .out).2.2 j) +
      (L.component X T r x none (some i) .out).1 := by
  rw [Tetrad.einstein,ricci_symm hr ht,H.ricci hr ht,R_last hr ht,H.out_axis hr]
  simp only [component,raised,Sachs.Metric.liftForm,spatial]
  ring

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
