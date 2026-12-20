module

public import NullPenrose.Uniformization.SachsCylinderDirections

/-!
# The physical null frame over an increasing family of sections

The outgoing field is the pushforward of the radius derivative. Angular
fields are pushforwards of the three projected Cartesian frame fields.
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

/-- Joint regularity needed for the curvature commutator. -/
structure Joint : Prop where
  time : ContDiff ℝ 3 (fun z : Base => L.time z.1 z.2)
  normal : ContDiff ℝ 2 (fun z : Base => L.N z.1 z.2)

def chart (z : Base) := L.point z.1 z.2

def frame : Label → Vector
  | .out => d (dir none) L.chart
  | .inward => fun z => L.N z.1 z.2
  | .axis i => d (dir (some i)) L.chart

def spatial : Dir → Label
  | none => .out
  | some i => .axis i

lemma spatial_eq (A : Dir) : L.frame (spatial A) = d (dir A) L.chart := by
  cases A <;> rfl

variable {L}

namespace Joint

variable (J : L.Joint)
include J

lemma chart_cont : ContDiff ℝ 3 L.chart :=
  J.time.prodMk (contDiff_const.prodMk contDiff_snd)

lemma chart_two : ContDiff ℝ 2 L.chart := J.chart_cont.of_le (by norm_num)

lemma push_cont (A : Dir) : ContDiff ℝ 2 (d (dir A) L.chart) :=
  (J.chart_cont.fderiv_right (by norm_num)).clm_apply (dir_cont A (by simp))

lemma frame_cont (B : Label) : ContDiff ℝ 2 (L.frame B) := by
  cases B with
  | out => exact J.push_cont none
  | inward => exact J.normal
  | axis i => exact J.push_cont (some i)

lemma frame_one (B : Label) : ContDiff ℝ 1 (L.frame B) :=
  (J.frame_cont B).of_le (by norm_num)

variable (hr : a < r)

include hr in
lemma out (x : Sph) : L.frame .out (r,pt x) = L.speed r (pt x) • ell := by
  have hg : HasDerivAt (fun t => L.chart (t,pt x)) (L.speed r (pt x) • ell) r := by
    refine ((L.derivative r hr _ (pt_mem_S2 x)).prodMk
      ((hasDerivAt_const r (0:ℝ)).prodMk (hasDerivAt_const r (pt x)))).congr_deriv ?_
    simp [ell]
  exact (Jet.radial r (pt x) (J.chart_cont.differentiable (by norm_num) _)).unique hg

include hr in
lemma axis (x : Sph) (i : Idx) :
    L.frame (.axis i) (r,pt x) = L.lift r (pt x) (project (pt x) (basis i)) := by
  have hg := ((L.cut r hr).differentiable (by norm_num) (pt x)).hasFDerivAt.prodMk
    ((hasFDerivAt_const (0:ℝ) (pt x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (pt x)))
  rw [frame,Jet.angular i r (pt x) (J.chart_cont.differentiable (by norm_num) _)]
  erw [hg.fderiv]
  rfl

include hr in
lemma tangent (x : Sph) (B : Label) :
    Tan (pt x) (L.frame B (r,pt x)) := by
  cases B with
  | out => rw [J.out hr]; simp [Tan,ell]
  | inward => exact L.tangent _ hr _ (pt_mem_S2 x)
  | axis i =>
    rw [J.axis hr]
    exact (dotProduct_comm _ _).trans (project_tan _ _)

include hr in
lemma normal_deriv (A : Dir) (B : Label) (x : Sph) :
    (d (dir A) (L.frame B) (r,pt x)).2.2 ⬝ᵥ pt x =
      -Gaussian.inner (d (dir A) L.chart (r,pt x)) (L.frame B (r,pt x)) :=
  normal_rate A hr x (J.chart_two.of_le (by norm_num)) (J.frame_one B)
    (fun _ ht y => J.tangent ht y B)

end Joint

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
