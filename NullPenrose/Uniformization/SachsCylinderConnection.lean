module

public import NullPenrose.Uniformization.SachsCylinderSource

/-!
# Frame compatibility and the torsion-free connection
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

variable (L)

/-- Generator acceleration in luminosity gauge. -/
def acceleration (r : ℝ) (x : Sph) := -L.lowerFrame none .out .inward (r,pt x)

/-- Incoming second form on the projected coordinate fields. -/
def incomingForm (r : ℝ) (x : Sph) (i j : Idx) :=
  L.lowerFrame (some i) .inward (.axis j) (r,pt x)

variable {L}

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma compatible (A : Dir) (B C : Label) (x : Sph) {b : ℝ}
    (he : ∀ t > a, ∀ y : Sph, L.gram B C (t,pt y) = b) :
    L.lowerFrame A B C (r,pt x) + L.lowerFrame A C B (r,pt x) = 0 := by
  rw [← H.gram_rate,Jet.congr A hr x ((H.joint.gram_cont B C).differentiable
    one_ne_zero _) (differentiableAt_const b) he]
  simp [d]

lemma swap_out (A : Dir) (B : Label) (x : Sph) :
    L.lowerFrame A B .out (r,pt x) = -L.lowerFrame A .out B (r,pt x) := by
  apply eq_neg_of_add_eq_zero_right
  cases B with
  | out => exact H.compatible hr A _ _ x (fun _ ht y => H.out_null ht y)
  | inward => exact H.compatible hr A _ _ x (fun _ ht y => H.pair ht y)
  | axis i => exact H.compatible hr A _ _ x (fun _ ht y => H.out_axis ht y i)

lemma swap_in (A : Dir) (B : Label) (x : Sph) :
    L.lowerFrame A .inward B (r,pt x) = -L.lowerFrame A B .inward (r,pt x) := by
  apply eq_neg_of_add_eq_zero_left
  cases B with
  | out => exact H.compatible hr A _ _ x (fun _ ht y => (D.M.symm ..).trans (H.pair ht y))
  | inward => exact H.compatible hr A _ _ x (fun _ ht y => in_null ht L y)
  | axis i => exact H.compatible hr A _ _ x (fun _ ht y => H.in_axis ht y i)

lemma oo (A : Dir) (x : Sph) : L.lowerFrame A .out .out (r,pt x) = 0 := by
  linarith only [H.swap_out hr A .out x]

lemma nn (A : Dir) (x : Sph) : L.lowerFrame A .inward .inward (r,pt x) = 0 := by
  linarith only [H.swap_in hr A .inward x]

omit hr in
lemma torsion_radial (z : Base) (i : Idx) (C : Label) :
    L.lowerFrame none (.axis i) C z = L.lowerFrame (some i) .out C z := by
  have he := Jet.torsion D.M (L.frame C) z (dir_cont none (by simp))
    (dir_cont (some i) (by simp)) H.joint.chart_two
  rw [bracket_none] at he
  exact sub_eq_zero.mp (he.trans (by simp [d]))

omit hr in
lemma torsion_angular (r : ℝ) (x : Sph) (i j : Idx) (C : Label) :
    L.lowerFrame (some i) (.axis j) C (r,pt x) -
      L.lowerFrame (some j) (.axis i) C (r,pt x) =
      pt x i * L.gram (.axis j) C (r,pt x) - pt x j * L.gram (.axis i) C (r,pt x) := by
  have he := Jet.torsion D.M (L.frame C) (r,pt x) (dir_cont (some i) (by simp))
    (dir_cont (some j) (by simp)) H.joint.chart_two
  refine he.trans ?_
  simp only [d,bracket_some,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
  rfl

lemma acceleration_angular (x : Sph) (i : Idx) :
    L.lowerFrame none .out (.axis i) (r,pt x) = 0 := by
  have he := H.swap_out hr none (.axis i) x
  rw [H.torsion_radial,H.oo hr] at he
  exact (neg_eq_zero.mp he.symm)

lemma outgoing_symm (x : Sph) (i j : Idx) :
    L.lowerFrame (some i) .out (.axis j) (r,pt x) =
      L.lowerFrame (some j) .out (.axis i) (r,pt x) := by
  have ht := H.torsion_angular r x i j .out
  simp only [gram,D.M.symm _ (L.frame (.axis _) _) (L.frame .out _),H.out_axis hr,
    H.swap_out hr,mul_zero,sub_zero,sub_eq_zero,neg_inj] at ht
  exact ht

lemma incoming_symm (x : Sph) (i j : Idx) :
    L.incomingForm r x i j = L.incomingForm r x j i := by
  have ht := H.torsion_angular r x i j .inward
  simp only [gram,D.M.symm _ (L.frame (.axis _) _) (L.frame .inward _),H.in_axis hr,
    mul_zero,sub_zero,sub_eq_zero] at ht
  rw [incomingForm,incomingForm,H.swap_in hr,H.swap_in hr,ht]

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
