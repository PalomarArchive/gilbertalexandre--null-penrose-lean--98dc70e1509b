module

public import NullPenrose.Uniformization.SachsCylinderFrame

/-!
# Measured null data of an exterior luminosity foliation

The angular fields use the extension to the ambient three-space that
annihilates the radial direction. The matter scalars are the outgoing
row of the actual Einstein tensor of the chart. No transport equations
enter their definition.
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

open Sobolev.ContinuousGradient (coordinate_dot)

/-- Smooth representatives of the measured fields. -/
structure Physical (L : D.Foliation a) (X : Fields) : Prop where
  joint : L.Joint
  start : 0 < a
  area : ∀ r > a, ∀ x : Sph, det2 (X.g.atRadius r) (pt x) = 2
  metric : ∀ r > a, ∀ x : Sph, ∀ u v : V3,
    L.q r (pt x) (project (pt x) u) (project (pt x) v) =
      r ^ 2 * (X.angularMetric r (pt x) u ⬝ᵥ v)
  pressure : ∀ r > a, ∀ x : Sph, ∀ u v,
    D.M.ScreenPair (L.point r (pt x)) u v →
      L.incoming r (pt x) u + L.incoming r (pt x) v = X.pressure.atPoint r x
  connection : ∀ r > a, ∀ x : Sph, ∀ v : V3,
    (fun i => (X.w i).atPoint r x) ⬝ᵥ v = L.torsion r (pt x) (project (pt x) v)
  source : ∀ r > a, ∀ x : Sph, ∃ T : Tetrad, T.Valid D.M (L.point r (pt x)) ∧
    let l := L.speed r (pt x) • ell
    let G := T.einstein D.M 0 (L.point r (pt x)) l
    G l = 2 * X.j.atPoint r x ∧ G (L.N r (pt x)) = X.e.atPoint r x ∧
      ∀ v : V3, G (L.lift r (pt x) (project (pt x) v)) =
        (fun i => (X.J i).atPoint r x) ⬝ᵥ v

lemma split (L : D.Foliation a) (hr : a < r) (x : Sph) :
    D.M.Split (L.chart (r,pt x)) :=
  D.split _ (L.height r hr _ (pt_mem_S2 x)).le _ (pt_mem_S2 x)

lemma spacelike (L : D.Foliation a) (hr : a < r) (x : Sph) :
    D.M.Positive (L.chart (r,pt x)) :=
  D.spacelike _ (L.height r hr _ (pt_mem_S2 x)).le _ (pt_mem_S2 x)

lemma pair_exists (L : D.Foliation a) (hr : a < r) (x : Sph) :
    ∃ u v, D.M.ScreenPair (L.chart (r,pt x)) u v :=
  (L.spacelike hr x).pair (pt_mem_S2 x)

namespace Physical

variable (H : L.Physical X)
include H

lemma represents : L.Represents X := by
  refine ⟨?_,H.pressure,?_⟩
  · intro r hr x u v hu hv
    have he := H.metric r hr x u v
    rwa [project_eq ((dotProduct_comm _ _).trans hu),project_eq
      ((dotProduct_comm _ _).trans hv)] at he
  intro r hr x v hv
  rw [H.connection _ hr,project_eq ((dotProduct_comm _ _).trans hv)]

lemma matter : L.Matter X := by
  intro r hr x T ht
  obtain ⟨S,hs,_,he,_⟩ := H.source r hr x
  rw [hs.einstein_eq ht]
  exact he

variable (hr : a < r)
include hr

lemma radius : 0 < r := H.start.trans hr

lemma entry (x : Sph) (i j : Idx) :
    L.q r (pt x) (project (pt x) (basis i)) (project (pt x) (basis j)) =
      r ^ 2 * (X.g i j).atPoint r x := by
  rw [H.metric r hr,coordinate_dot]
  exact congrArg (r ^ 2 * ·) (coordinate_dot (fun k => (X.g k j).atPoint r x) i)

lemma symmetric (x : Sph) (i j : Idx) :
    (X.g i j).atPoint r x = (X.g j i).atPoint r x := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (H.radius hr).ne')
  rw [← H.entry hr,← H.entry hr]
  exact D.M.symm ..

lemma normal (x : Sph) (j : Idx) : ∑ i, pt x i * (X.g i j).atPoint r x = 0 := by
  have he := H.metric r hr x (pt x) (basis j)
  rw [project_self,coordinate_dot,q,show horizontal 0 = 0 from rfl,map_zero,
    zero_apply] at he
  have ht := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 2 (H.radius hr).ne')
  exact (dotProduct_comm (pt x) (fun i => (X.g i j).atPoint r x)).trans ht

lemma positive (x : Sph) (v : V3) (hv : pt x ⬝ᵥ v = 0) (hn : v ≠ 0) :
    0 < ∑ i, ∑ j, (X.g i j).atPoint r x * v i * v j := by
  have hq : 0 < L.q r (pt x) v v := L.spacelike hr x v ((dotProduct_comm _ _).trans hv) hn
  have he := H.metric r hr x v v
  rw [project_eq hv] at he
  rw [he] at hq
  have ht := pos_of_mul_pos_right hq (sq_nonneg _)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  exact ht

omit hr in
lemma regular : Sachs.RegularMetric X.g a :=
  ⟨H.start,fun _ ht => H.symmetric ht,fun _ ht => H.normal ht,H.area,
    fun _ ht => H.positive ht⟩

lemma w_normal (x : Sph) : ∑ i, pt x i * (X.w i).atPoint r x = 0 := by
  change pt x ⬝ᵥ (fun i => (X.w i).atPoint r x) = _
  rw [dotProduct_comm,H.connection _ hr,project_self]
  have ht : L.lift r (pt x) 0 = 0 := by simp [lift]
  simp [torsion,ht,Gaussian.Raw.K,Gaussian.Raw.d]

lemma J_normal (x : Sph) : ∑ i, pt x i * (X.J i).atPoint r x = 0 := by
  obtain ⟨T,_,_,_,hj⟩ := H.source _ hr x
  change pt x ⬝ᵥ (fun i => (X.J i).atPoint r x) = _
  rw [dotProduct_comm,← hj,project_self]
  have ht : L.lift r (pt x) 0 = 0 := by simp [lift]
  rw [ht,Tetrad.einstein,(T.ricci_last ..).map_zero,map_zero]
  ring

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
