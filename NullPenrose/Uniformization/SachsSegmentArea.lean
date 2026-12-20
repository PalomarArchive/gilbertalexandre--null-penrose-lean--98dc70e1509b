module

public import NullPenrose.Uniformization.SachsSegmentSheet

/-!
# Expansion of luminosity cuts in an arbitrary generator time

Differentiate the angular Gram determinant in fixed tangent directions.
The two directions need only be orthonormal at the section under study.
-/

@[expose] public section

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

variable {D : Cylinder} {a r : ℝ} {X : Fields} {p : Ex} {L : D.Foliation a}
    (H : L.Represents X) (h : X.Solves p a)

open FG.Rest.Geometry (gramDet det_tangent)

lemma angular_metric (X : Fields) (p : Ex) (r : ℝ) (x : Sph) :
    X.angularMetric r (pt x) =
      @Sky.mat (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r) x := by
  let s := Sobolev.scale p
  ext u i
  change ∑ j, (X.g j i).atPoint r x * u j = _
  rw [mat_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (· * u j) ((X.g.sky_extends p r).eq j i x)

include h in
lemma angular_area (hr : a < r) (x : Sph) :
    gramDet x (X.angularMetric r (pt x)) = 1 := by
  let s := Sobolev.scale p
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  have H : Frame (![u,v] 0) (![u,v] 1) (pt x) := F
  rw [gramDet,det_block H,angular_metric X p]
  simp only [Matrix.det_fin_two,Momentum.block,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [(h.covariant hr).symm x v u,← sq]
  exact h.unit_area hr x u v F

def q (L : D.Foliation a) (r : ℝ) (x u v : V3) :=
  D.M.g (L.point r x) (horizontal u) (horizontal v)

include H h in
lemma determinant (hr : a < r) (x : Sph) {u v : V3}
    (hu : u ⬝ᵥ pt x = 0) (hv : v ⬝ᵥ pt x = 0) :
    L.q r (pt x) u u * L.q r (pt x) v v - L.q r (pt x) u v ^ 2 =
      r ^ 4 * triple u v (pt x) ^ 2 := by
  let s := Sobolev.scale p
  have ht (i : Fin 2) : ![u,v] i ⬝ᵥ pt x = 0 := by fin_cases i <;> assumption
  have he := det_tangent x (X.angularMetric r (pt x)) ![u,v] ht
  rw [angular_area h hr,mul_one,angular_metric X p] at he
  simp only [Matrix.det_fin_two,Momentum.block,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one] at he
  rw [(h.covariant hr).symm x v u,← sq] at he
  rw [q,q,q,H.metric r hr x _ _ hu hu,H.metric r hr x _ _ hv hv,H.metric r hr x _ _ hu hv,
    angular_metric X p,← he]
  ring

lemma q_deriv (L : D.Foliation a) (hr : a < r) {x : V3} (hx : x ∈ S2) (u v : V3) :
    HasDerivAt (fun t => L.q t x u v)
      (L.speed r x * D.M.d (L.point r x) ell (horizontal u) (horizontal v)) r := by
  have hp : HasDerivAt (fun t => L.point t x) (L.speed r x • ell) r := by
    simpa only [point,atH,ell,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one,mul_zero] using
      (L.derivative r hr x hx).prodMk ((hasDerivAt_const r (0:ℝ)).prodMk (hasDerivAt_const r x))
  have hg := (D.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r hp
  exact ((hg.clm_apply (hasDerivAt_const r (horizontal u))).clm_apply
    (hasDerivAt_const r (horizontal v))).congr_deriv (by simp [Gaussian.Raw.d])

include H h in
lemma trace (hr : a < r) (x : Sph) {u v : V3} {b : ℝ} (hb : 0 < b)
    (hu : u ⬝ᵥ pt x = 0) (hv : v ⬝ᵥ pt x = 0)
    (h₁ : L.q r (pt x) u u = b) (h₂ : L.q r (pt x) u v = 0) (h₃ : L.q r (pt x) v v = b) :
    r * L.speed r (pt x) *
      (D.M.d (L.point r (pt x)) ell (horizontal u) (horizontal u) +
       D.M.d (L.point r (pt x)) ell (horizontal v) (horizontal v)) = 4 * b := by
  have hd := determinant H h hr x hu hv
  have e := L.q_deriv hr (pt_dot_self x)
  have he := ((e u u).mul (e v v)).sub ((e u v).pow 2)
  have hg := ((hasDerivAt_id' r).pow 4).mul_const (triple u v (pt x) ^ 2)
  have ht := he.unique (hg.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact determinant H h ht x hu hv))
  rw [h₁,h₂,h₃] at hd ht
  apply mul_right_cancel₀ hb.ne'
  norm_num at ht hd
  linear_combination r * ht - 4 * hd

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
