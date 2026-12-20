module

public import NullPenrose.Uniformization.FGGaussianSource

/-!
# Restriction to an angle-dependent finite strip

The horizon metric, incoming expansion, torsion and matter of the
normalized strip are pullbacks from a single affine metric. This
identification uses only the angular labeling of its generators.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace Source

variable {S : Source} {I : Input} {F : Diffeo} {ν : ℝ}

lemma input_affine (hm : I.M = S.M) : IsAffine I := by
  intro z hz
  rw [hm]
  exact S.affine z hz.1 hz.2.1

lemma label_derivative (hφ : ∀ x : Sph, I.φ (pt x) = pt (F.φ x))
    {x : Sph} {u : V3} (hu : u ⬝ᵥ pt x = 0) : I.ψ (pt x) u = fderiv ℝ F.F (pt x) u :=
  derivative_on_sphere (I.label.differentiable (by norm_num) _) (F.diff x)
    (fun y => (hφ y).trans (F.f_eq y).symm) ((dotProduct_comm _ _).trans hu)

lemma source_time (hm : I.M = S.M) {x : Sph} {s : ℝ}
    (hs : s ∈ Icc 0 (I.A.screen.T (pt x))) :
    I.τ (s,pt x) = s / dilation I (pt x) := by
  rw [time_eq (input_affine hm) (z := (s,pt x)) ⟨pt_dot_self _,hs⟩,dilation,div_inv_eq_mul]

lemma source_center (hm : I.M = S.M) (hφ : ∀ x : Sph, I.φ (pt x) = pt (F.φ x))
    {x : Sph} {s : ℝ} (hs : s ∈ Icc 0 (I.A.screen.T (pt x))) :
    I.center (s,pt x) = point (F.φ x,s / dilation I (pt x)) := by
  rw [Input.center,Input.oldBase,source_time hm hs,hφ,point_eq
    (div_nonneg hs.1 (dilation_pos _ _).le)]

lemma metric (hm : I.M = S.M) (hφ : ∀ x : Sph, I.φ (pt x) = pt (F.φ x))
    {x : Sph} {s : ℝ} (hs : s ∈ Icc 0 (I.A.screen.T (pt x))) {u v : V3}
    (hu : u ⬝ᵥ pt x = 0) (hv : v ⬝ᵥ pt x = 0) :
    I.A.screen.q (s,pt x) u ⬝ᵥ v = S.angular (s / dilation I (pt x),pt (F.φ x))
      (fderiv ℝ F.F (pt x) u) ⬝ᵥ fderiv ℝ F.F (pt x) v := by
  have hz : (s,pt x) ∈ tube I.A.screen.T := ⟨pt_dot_self _,hs⟩
  rw [← Input.screen_eq hz hv hu,hm,S.angular_pair,Input.center,Input.oldBase,
    source_time hm hs,hφ,label_derivative hφ hu,label_derivative hφ hv]

lemma torsion (hm : I.M = S.M) (hφ : ∀ x : Sph, I.φ (pt x) = pt (F.φ x))
    (x : Sph) {b : V3} (hb : b ⬝ᵥ pt x = 0) :
    I.chart.M.torsion (0,pt x) ⬝ᵥ b =
      (S.sheet ν).w (F.φ x) ⬝ᵥ fderiv ℝ F.F (pt x) b + backShift (dilation I) (pt x) ⬝ᵥ b := by
  have ht := I.ψ_tan (pt_dot_self x) hb
  rw [hφ x,label_derivative hφ hb] at ht
  rw [initial_connection I (pt_dot_self x) hb,hm,hφ x,label_derivative hφ hb,sheet,tproj_dot_tan ht]

lemma expansion (hm : I.M = S.M) (hφ : ∀ x : Sph, I.φ (pt x) = pt (F.φ x))
    (H : I.chart.Admissible ν) (x : Sph) :
    pressure H (0,pt x) = dilation I (pt x) * (S.sheet ν).p (F.φ x) := by
  let a := (S.valid (F.φ x,0)).choose
  have hv : (Tetrad.standard a.1 a.2).Valid I.M (atH (0,I.φ (pt x))) := by
    rw [hm,hφ x,← point_eq (s := 0) le_rfl]
    exact (S.valid (F.φ x,0)).choose_spec
  rw [initial_pressure H (pt_dot_self x) hv,hm,hφ x,← point_eq (s := 0) le_rfl]
  rfl

lemma matter (hm : I.M = S.M) (hφ : ∀ x : Sph, I.φ (pt x) = pt (F.φ x))
    (H : I.chart.Admissible ν) (w : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Ioo 0 (I.A.screen.T (nVec w.1 w.2))) :
    Rest.Screen.mixed I.A.screen I.chart.M.torsion (stress H) (backShift (dilation I)) w s =
      (S.sheet ν).e (F.φ (skyPt w)) (s / dilation I (pt (skyPt w))) := by
  let x := skyPt w
  let p := (F.φ x,s / dilation I (pt x))
  have hc : I.center (s,nVec w.1 w.2) = point p :=
    source_center hm hφ (x := x) (Ioo_subset_Icc_self hs)
  have hv : (Tetrad.standard (S.valid p).choose.1 (S.valid p).choose.2).Valid
      I.M (I.center (s,nVec w.1 w.2)) := by
    rw [hm,hc]
    exact (S.valid p).choose_spec
  exact (mixed_source H (input_affine hm) w hs hv).trans
    (by rw [hm,hc]; rfl)

/-- All fields of a finite strip descend from the same affine Gaussian
source. The chosen sky coordinates enter only through their restriction
to the unit sphere. -/
def identification (hm : I.M = S.M) (hφ : ∀ x : Sph, I.φ (pt x) = pt (F.φ x))
    (H : I.chart.Admissible ν) :
    Rest.Screen.Identification (S.sheet ν) I.A.screen I.chart.M.torsion (stress H)
      (fun x => pressure H (0,x)) F where
  scale := dilation I
  smooth := (dilation_C5 I).of_le (by norm_num)
  positive x := dilation_pos _ _
  metric _ _ hs _ _ := metric hm hφ hs
  pressure := expansion hm hφ H
  torsion x _ := torsion hm hφ x
  matter w _ := matter hm hφ H w

end Source
end GaussianEnd

end NullPenrose.Uniformization.FG
end
