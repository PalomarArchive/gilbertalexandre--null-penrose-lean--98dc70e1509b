module

public import NullPenrose.Uniformization.BondiAbove

/-!
# Geometry of a cut with a variable lower radius

The normalized screen metric remains positive by continuity from
the asymptotic sky. Dominance is needed only at points traversed by
the affine rays.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity.Fields

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Rest.Affine.SkyFamily

variable {X : Fields} {p : Ex} {a r : ℝ} {C : Cut} {D : Gauge} {O : Observer}

namespace Kinematics

variable (h : X.Kinematics p a) (Y : Smooth.Orders X)

include Y h in
theorem metric_positive {x : Sph} {r : ℝ} (hr : a < r)
    {w : V3} (hw : w ⬝ᵥ pt x = 0) (hn : w ≠ 0) :
    0 < metric X x r w ⬝ᵥ w := by
  let s := Sobolev.scale p
  let q := fun t => metric X x t w ⬝ᵥ w
  have hc : Continuous q := ((metric_continuous X x).clm_apply continuous_const).dotProduct
    continuous_const
  have he : Tendsto q atTop (𝓝 (w ⬝ᵥ w)) := by
    have ht := tendsto_dot (tendsto_eval (unscale (Y.metric x)) w)
      (tendsto_const_nhds (x := w))
    have hv := ht.const_add (w ⬝ᵥ w)
    rw [zero_apply,zero_dotProduct,add_zero] at hv
    refine hv.congr (fun t => ?_)
    have hw' : pt x ⬝ᵥ w = 0 := by rw [dotProduct_comm,hw]
    unfold q
    rw [metric,Affine.angular,add_apply,project_eq hw',add_dotProduct]
  have hp : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (by unfold dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
  obtain ⟨t,ht,hq⟩ := ((eventually_ge_atTop r).and
    (he.eventually (eventually_gt_nhds hp))).exists
  by_contra! hz
  obtain ⟨z,hz',hzq⟩ := intermediate_value_Icc ht hc.continuousOn
    (show (0:ℝ) ∈ Icc (q r) (q t) from ⟨hz,hq.le⟩)
  have hw'' := hr.trans_le hz'.1
  unfold q at hzq
  rw [metric_eq _ p] at hzq
  exact nondegenerate (h.covariant hw'') (h.unit_area hw'') hw hn hzq

include Y h in
theorem geometry (x : Sph) {r : ℝ} (hr : a < r) :
    Riemannian x (Smooth.deviation X (r,pt x)) := by
  let s := Sobolev.scale p
  have he := Smooth.deviation_eq X p r x
  have ha := h.covariant hr
  have hc := perturbation ha
  refine ⟨?_,?_,?_,fun _ hw hn => metric_positive h Y hr hw hn⟩
  · rw [he]
    exact hc.normal _
  · rw [he]
    exact hc.symm _
  intro u v F
  change (metric X x r u ⬝ᵥ u) * (metric X x r v ⬝ᵥ v) -
    (metric X x r u ⬝ᵥ v)^2 = 1
  rw [metric_eq _ p]
  exact h.unit_area hr x u v F

theorem normalized (hd : Covers D O a) {s : ℝ} (hs : 0 ≤ s) :
    D.Normalized O (Y.expansion h.solves) s :=
  fun x => h.geometry Y x (hd.above hs x)

include h in
lemma kappa_eq (x : Sph) (hr : a < r) :
    X.kappa r (pt x) = r / 2 * (Rest.quadratic
      (optical (Smooth.deviation X (r,pt x)) (Transport.rate (Smooth.deviation X) (r,pt x))) +
        2 * X.j.atPoint r x) := by
  let s := Sobolev.scale p
  rw [Smooth.deviation_eq X p,Transport.rate,Smooth.deviation_derivative X p]
  change X.kappa r (pt x) = r / 2 * (Rest.quadratic
    (optical (mat (X.g.sky p r - round) x) (mat (X.g.dot.sky p r) x)) + 2 * X.j.atPoint r x)
  rw [optical_mat (h.deriv_covariant hr), Rest.quadratic, trace3_comp, Fields.kappa,
    traceSq_eq (X.g.sky_extends p r) (X.g.dot.sky_extends p r).at_one (h.deriv_covariant hr)]
  rfl

end Kinematics

namespace SolvesAbove

variable (h : X.SolvesAbove p C a)

include h in
lemma lower {x : Sph} (hr : C.radius (pt x) ≤ r) : a < r :=
  (h.below x).trans_le hr

include h in
theorem matter (x : Sph) {r : ℝ} (hr : C.radius (pt x) ≤ r) :
    Matter.Cone (reciprocal (Smooth.deviation X (r,pt x))) r (X.j.atPoint r x)
      (X.e.atPoint r x) (Matter.covector X x r) ∧ Matter.covector X x r ⬝ᵥ pt x = 0 := by
  let s := Sobolev.scale p
  have hv : pt x ⬝ᵥ Matter.covector X x r = 0 := h.mixed r (h.lower hr) x
  refine ⟨⟨h.outgoing r x hr,h.incoming r x hr,?_⟩,by rw [dotProduct_comm,hv]⟩
  have hc := h.cone r x hr
  rw [X.square_eq p (h.J_tangent (h.lower hr))] at hc
  rw [Matter.charge,reciprocal_metric (S := s) (Smooth.deviation_eq X p r x) hv]
  exact hc

theorem dominant (Y : Smooth.Orders X) (hd : ∀ x : Sph, C.radius (pt x) ≤ D.tilted O 0 (pt x))
    {s : ℝ} (hs : 0 ≤ s) :
    D.Dominant O (Y.expansion h.solves) (Radiation.fromFields X) s :=
  fun x => h.matter x ((hd x).trans (div_le_div_of_nonneg_right
    ((D.rays (pt x)).radius.monotone hs) (O.fpos _).le))

lemma tilted (O : Observer) (Y : Smooth.Orders X) (d : Differentiated X)
    {s : ℝ} (hs : 0 ≤ s) (x : Sph) :
    C.radius (pt x) ≤ (affine C O Y h.solves d).tilted O s (pt x) := by
  have H := C.initial O (S := Y.expansion h.solves) d.toOrders.kappa (pt x)
  exact H.symm.trans_le (div_le_div_of_nonneg_right
    (((affine C O Y h.solves d).rays (pt x)).radius.monotone hs) (O.fpos _).le)

end SolvesAbove

end Luminosity.Fields

end NullPenrose.Uniformization.Bondi
end
