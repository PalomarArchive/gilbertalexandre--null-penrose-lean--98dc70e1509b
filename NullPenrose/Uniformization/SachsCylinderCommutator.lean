module

public import NullPenrose.Uniformization.SachsCylinderNabla

/-!
# The spacetime curvature commutator along a cut family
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

variable (L X)

def bracketLower (A B : Dir) (C : Label) (r : ℝ) (x : Sph) (E : Label) :=
  symbol D.M L.chart (bracket (dir A) (dir B)) (L.frame C) (L.frame E) (r,pt x)

lemma bracket_lower (i j : Idx) (C : Label) (r : ℝ) (x : Sph) :
    L.bracketLower (some i) (some j) C r x =
      pt x i • (fun E => L.lowerFrame (some j) C E (r,pt x)) -
      pt x j • (fun E => L.lowerFrame (some i) C E (r,pt x)) := by
  funext E
  simp only [bracketLower,lowerFrame,symbol,Jet.form,Jet.lower,d,bracket_some,Pi.sub_apply,
    Pi.smul_apply,map_sub,map_smul,sub_apply,smul_apply,Gaussian.Raw.K,Gaussian.Raw.d,smul_eq_mul]
  ring

lemma upper_adjust (A B : Dir) (C : Label) (r : ℝ) (x : Sph) :
    upper X r x (L.bracketLower A B C r x) = L.adjust X A B C r x := by
  cases A <;> cases B
  case some.some i j =>
    rw [bracket_lower,map_sub,map_smul,map_smul]
    rfl
  all_goals
    rw [adjust,← map_zero (upper X r x)] <;> try (solve | simp)
    congr 1
    funext E
    simp [bracketLower,symbol,Jet.form,Jet.lower,d,bracket_none,none_bracket,Gaussian.Raw.K,Gaussian.Raw.d]

variable {L X}

namespace Physical

variable (H : L.Physical X) (hr : a < r) {x : Sph} {T : Tetrad}
    (ht : T.Valid D.M (L.chart (r,pt x)))
include H hr ht

lemma curvature_lower (A B : Dir) (C : Label) :
    (fun E => T.R D.M (L.chart (r,pt x)) (L.frame (spatial A) (r,pt x))
      (L.frame (spatial B) (r,pt x)) (L.frame C (r,pt x)) (L.frame E (r,pt x))) =
      L.iterate T A B C r x - L.iterate T B A C r x - L.bracketLower A B C r x := by
  funext E
  have tan (U : Dir) : Tan (pt x) (d (dir U) L.chart (r,pt x)) := by
    rw [← L.spatial_eq]
    exact H.joint.tangent hr x _
  rw [L.spatial_eq,L.spatial_eq,
    Jet.gauss D.M ht (L.split hr x) (dir_cont A (by simp)) (dir_cont B (by simp))
      H.joint.chart_two (H.joint.frame_cont C) (H.joint.frame_cont E) (tan A) (tan B)
      (H.joint.tangent hr x C) (H.joint.tangent hr x E)
      (H.joint.normal_deriv hr A C x) (H.joint.normal_deriv hr B C x)
      (H.joint.normal_deriv hr A E x) (H.joint.normal_deriv hr B E x)]
  simp only [Pi.sub_apply,iterate,bracketLower,lowerFrame]
  ring

theorem curvature (A B : Dir) (C : Label) :
    L.component X T r x A B C = L.R X A B C r x := by
  rw [component,raised_eq,H.curvature_lower hr ht A B C,map_sub,map_sub,
    H.iterate_eq hr ht,H.iterate_eq hr ht,L.upper_adjust,R]

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
