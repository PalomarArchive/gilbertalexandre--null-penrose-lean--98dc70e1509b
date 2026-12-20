module

public import NullPenrose.Uniformization.SachsEinstein

/-!
# The three luminosity equations from the geometric fields

Smooth coefficient profiles are specified by their restrictions on
the sheet. The matter profiles are the indicated curvature contractions
of the metric. No derivatives of the chosen extensions need to be
identified separately.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


namespace Sachs


namespace Metric


open AngularFrame (D D_trace)

variable (M : Metric)

/-- Smooth representatives of the fields read from the geometry. -/
structure Restriction (X : Fields) (a : ℝ) : Prop where
  regular : M.Regular a
  metric : X.g = M.slice
  connection : ∀ r > a, ∀ x i, (X.w i).atPoint r x = M.connection r x i
  pressure : ∀ r > a, ∀ x, X.pressure.atPoint r x = M.pressure r x
  outgoing : ∀ r > a, ∀ x, 2 * X.j.atPoint r x = M.ricciLL r x
  mixed : ∀ r > a, ∀ x i, (X.J i).atPoint r x = M.ricciLA r x i
  incoming : ∀ r > a, ∀ x, X.e.atPoint r x = M.einsteinLN r x

lemma liftForm_eq (r : ℝ) (x : Sph) (u : Ambient.One) (i : Idx)
    (hu : ∑ j, pt x j * u j (pt x) = 0) :
    M.liftForm r x (fun j => u j (pt x)) i =
      Ambient.up (M.slice.atRadius r) u i (pt x) / r ^ 2 := by
  simp only [liftForm,qInv,Ambient.up,RegularMetric.inverse_eq,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum,hu,mul_zero,add_zero,div_mul_eq_mul_div,
    ← Finset.sum_div]

namespace Restriction

variable {M : Metric} {X : Fields} {a r : ℝ} (h : M.Restriction X a) (hr : a < r)
include h hr

lemma tangent (x : Sph) : ∑ i, pt x i * (X.w i).atPoint r x = 0 := by
  simp only [h.connection r hr]
  exact h.regular.W_normal hr x

lemma w_tangent : TangentForm (X.w.atRadius r) := ⟨X.w.regular r,h.tangent hr⟩

/-- The acceleration follows from the outgoing Einstein component. -/
theorem acceleration (x : Sph) : X.kappa r (pt x) = M.nonaffinity r x := by
  rw [h.regular.nonaffinity_eq hr,Fields.kappa,h.metric]
  exact congrArg (fun y => (r/2) * (traceSq (M.slice.atRadius r)
    (M.slice.dot.atRadius r) (pt x) + y)) (h.outgoing r hr x)

omit hr in
theorem induces : M.Induces X a :=
  ⟨h.regular,by rw [h.metric]; intros; rfl,h.connection,
    fun _ ht => h.acceleration ht,h.pressure⟩

lemma derivative_kappa (x : Sph) (i : Idx) :
    D i (M.nonaffinity r) x = Sobolev.tangentD i (X.kappa r) (pt x) := by
  have he : M.nonaffinity r = fun y => X.kappa r (pt y) := funext fun y => (h.acceleration hr y).symm
  rw [he]
  exact D_trace i x ((X.kappa_cont exponent r).differentiable one_ne_zero _)

lemma derivative_w (x : Sph) (i : Idx) :
    _root_.deriv (fun t => M.connection t x i) r = (X.w.dot i).atPoint r x := by
  apply HasDerivAt.deriv
  refine ((X.w i).point_deriv r x).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with t ht
  exact (h.connection t ht x i).symm

lemma raised (x : Sph) (i : Idx) :
    M.W r x i = Ambient.up (X.g.atRadius r) (X.w.atRadius r) i (pt x) / r ^ 2 := by
  have he : M.connection r x = fun j => X.w.atRadius r j (pt x) :=
    funext fun j => (h.connection r hr x j).symm
  rw [W,he,h.metric,M.liftForm_eq _ _ _ i (h.tangent hr x)]

lemma square (x : Sph) : M.squareW r x = X.square X.w r x / r ^ 2 := by
  simp only [squareW,h.raised hr,Fields.square,h.connection r hr,mul_div_assoc,
    Finset.sum_div]

lemma D_raised (x : Sph) (i l : Idx) :
    D i (fun y => M.W r y l) x =
      Sobolev.tangentD i (Ambient.up (X.g.atRadius r) (X.w.atRadius r) l) (pt x) / r ^ 2 := by
  let s := Sobolev.scale exponent
  let u := Ambient.up (X.g.atRadius r) (X.w.atRadius r) l
  have hc : ContDiff ℝ 1 u := up_cont (X.g.sky_extends exponent r) (h.w_tangent hr) l
  have he : (fun y => M.W r y l) = fun y => (fun z => u z / r ^ 2) (pt y) :=
    funext fun y => h.raised hr y l
  rw [he,D_trace i x ((hc.div_const _).differentiable one_ne_zero _)]
  simp only [div_eq_mul_inv,Sobolev.tangentD]
  rw [fderiv_mul_const (hc.differentiable one_ne_zero _)]
  simp [u,mul_comm]

lemma divergence (x : Sph) : M.divW r x = X.div r x / r ^ 2 := by
  have he (i l : Idx) : M.nablaW r x i l =
      derivativeUp (X.g.atRadius r) (X.w.atRadius r) i l x / r ^ 2 := by
    rw [nablaW,h.D_raised hr]
    simp only [h.raised hr,Γ,derivativeUp,h.metric,mul_div_assoc,add_div,Finset.sum_div]
  simp only [divW,he,Fields.div,Ambient.divergence,Finset.sum_div]

lemma derivative_pressure (x : Sph) :
    _root_.deriv (fun t => M.pressure t x) r = X.pressure.dot.atPoint r x := by
  apply HasDerivAt.deriv
  refine (X.pressure.point_deriv r x).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with t ht
  exact (h.pressure t ht x).symm

omit h hr in
lemma z_dot (X : Fields) (r : ℝ) (x : Sph) :
    X.z.dot.atPoint r x =
      2 * r * X.pressure.atPoint r x + r ^ 2 * X.pressure.dot.atPoint r x + 1 := by
  exact (X.z.point_deriv r x).unique
    (((((hasDerivAt_id' r).pow 2).mul (X.pressure.point_deriv r x)).add
      (hasDerivAt_id' r)).congr_deriv (by simp))

theorem connection_equation (x : Sph) (i : Idx) :
    2 * r * (X.w i).atPoint r x + r ^ 2 * (X.w.dot i).atPoint r x =
      r ^ 2 * (-X.divShear r i (pt x) + Sobolev.tangentD i (X.kappa r) (pt x) +
        (X.J i).atPoint r x) := by
  rw [h.connection r hr,h.mixed r hr,h.regular.ricci_LA hr,h.derivative_kappa hr,
    h.derivative_w hr,Fields.divShear,h.metric]
  have hr' := h.regular.start.trans hr
  field_simp
  ring

theorem luminosity_equation (x : Sph) :
    X.z.dot.atPoint r x + X.kappa r (pt x) * X.z.atPoint r x =
      1 - X.curvature r x + X.div r x + X.square X.w r x + r * X.kappa r (pt x) +
        r ^ 2 * X.e.atPoint r x := by
  have he : X.z.atPoint r x = r ^ 2 * X.pressure.atPoint r x + r := rfl
  rw [z_dot,he,h.incoming r hr,h.regular.einstein_LN hr,h.divergence hr,h.square hr,
    h.derivative_pressure hr,h.acceleration hr,h.pressure r hr,Fields.curvature,h.metric]
  have hr' := h.regular.start.trans hr
  field_simp
  ring

end Restriction

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
