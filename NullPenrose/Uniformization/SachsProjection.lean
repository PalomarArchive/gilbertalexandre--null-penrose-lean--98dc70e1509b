module

public import NullPenrose.Uniformization.SachsDifferential

/-!
# The angular Christoffel symbol of the spacetime metric

Project the ambient angular coordinate vectors onto the sphere.
When differentiating the angular coefficients, the radial kernel
contributes the two correction terms of the covariant round derivative.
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


variable (M : Metric)

def hDot (z v : Event) (b c : V3) :=
  ∑ i, ∑ j, (M.h i j).d z v * b i * c j

lemma hDot_angular {z : Event} (hr : z.1 ≠ 0) (v : Event) (b c : V3) :
    M.dg z v (angular b) (angular c) =
      2 * z.1 * v.1 * M.hForm z b c + z.1 ^ 2 * M.hDot z v b c := by
  apply (M.dg_deriv hr v _ _).unique
  simp only [g_angular,hForm]
  refine (((line_fst z v).pow 2).mul
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (((M.h i j).line_deriv z v).mul_const (b i)).mul_const (c j))).congr_deriv ?_
  simp [line_zero,hDot]

lemma hDot_basis (z v : Event) (i j : Idx) :
    M.hDot z v (basis i) (basis j) = (M.h i j).d z v := by
  simp [hDot,basis,Pi.single_apply,mul_ite]

lemma hDot_project (r : ℝ) (x : Sph) (v : Event) (i j : Idx) :
    M.hDot (point r x) v (project (pt x) (basis i)) (project (pt x) (basis j)) =
      (M.h i j).d (point r x) v -
      pt x i * (∑ k, pt x k * (M.h k j).d (point r x) v) -
      pt x j * (∑ k, pt x k * (M.h i k).d (point r x) v) +
      pt x i * pt x j * (∑ k, ∑ l, pt x k * pt x l * (M.h k l).d (point r x) v) := by
  have he (k l : Idx) (a : ℝ) : a * (basis i k - pt x i * pt x k) *
        (basis j l - pt x j * pt x l) =
      a * basis i k * basis j l -
        pt x i * (pt x k * a * basis j l) - pt x j * (pt x l * a * basis i k) +
        pt x i * pt x j * (pt x k * pt x l * a) := by ring
  simp only [hDot,project_apply,Sobolev.ContinuousGradient.coordinate_dot,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul]
  simp [basis,Pi.single_apply,mul_ite]

namespace Regular

variable {M : Metric} {a r : ℝ} {x : Sph} {v : Event}
  (h : M.Regular a) (hr : a < r)
include h hr

lemma h_project (x : Sph) (i j : Idx) :
    M.hForm (point r x) (project (pt x) (basis i)) (project (pt x) (basis j)) =
      (M.h i j).val (point r x) := by
  rw [hForm,Finset.sum_comm]
  simp only [← Finset.sum_mul,h.projected_metric hr]
  have he (l : Idx) : (M.h i l).val (point r x) = (M.h l i).val (point r x) :=
    (h.cut hr x).symmetric i l
  rw [he j]
  simp only [he]
  exact h.projected_metric hr x j i

lemma g_screen (x : Sph) (i j : Idx) :
    M.g (point r x) (screen x i) (screen x j) = r ^ 2 * (M.h i j).val (point r x) := by
  rw [screen,screen,g_angular,h.h_project hr]
  rfl

lemma dh_symm (hv : tangent (point r x) v) (i j : Idx) :
    (M.h i j).d (point r x) v = (M.h j i).d (point r x) v :=
  (coeff_deriv hv (M.h i j)).unique ((coeff_deriv hv (M.h j i)).congr_of_eventuallyEq
    ((h.curve_valid hr hv).mono fun _ ht => ht.symmetric i j))

lemma hDot_projected (hv : tangent (point r x) v) (i j : Idx) :
    M.hDot (point r x) v (project (pt x) (basis i)) (project (pt x) (basis j)) =
      (M.h i j).d (point r x) v +
        pt x i * (∑ k, (M.h k j).val (point r x) * v.2.2 k) +
        pt x j * (∑ k, (M.h k i).val (point r x) * v.2.2 k) := by
  have he (k : Idx) : (M.h i k).d (point r x) v = (M.h k i).d (point r x) v :=
    h.dh_symm hr hv i k
  rw [hDot_project,h.dh_double_normal hr hv,h.dh_normal hr hv]
  conv_lhs => enter [1,2,2,2,k]; rw [he]
  rw [h.dh_normal hr hv]
  simp only [mul_comm (v.2.2 _),mul_neg,sub_neg_eq_add,mul_zero,add_zero]

lemma dg_out (x : Sph) (i j : Idx) :
    M.dg (point r x) ell (screen x i) (screen x j) =
      2 * r * (M.slice i j).atPoint r x + r ^ 2 * (M.slice.dot i j).atPoint r x := by
  rw [screen,screen,M.hDot_angular (h.cut hr x).radius.ne',
    h.h_project hr,h.hDot_projected hr (ell_tangent r x),Field.radial]
  simp only [ell,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,mul_one]
  rfl

lemma dg_screen (x : Sph) (k i j : Idx) :
    M.dg (point r x) (screen x k) (screen x i) (screen x j) =
      r ^ 2 * deriv (M.slice.atRadius r) k i j (pt x) := by
  rw [show screen x i = angular (project (pt x) (basis i)) from rfl,
    show screen x j = angular (project (pt x) (basis j)) from rfl,
    M.hDot_angular (h.cut hr x).radius.ne',
    h.hDot_projected hr (screen_tangent r x k),Field.horizontal]
  rw [show (screen x k).2.2 = project (pt x) (basis k) from rfl,h.projected_metric hr,
    h.projected_metric hr,show (screen x k).1 = 0 from rfl,mul_zero,zero_mul,zero_add]
  have he := (h.cut hr x).symmetric k i
  rw [he]
  rfl

theorem K_screen (x : Sph) (i j k : Idx) :
    M.K (point r x) (screen x i) (screen x j) (screen x k) =
      r ^ 2 * lower (M.slice.atRadius r - sphere) k i j (pt x) := by
  let s := Sobolev.scale exponent
  rw [K,h.dg_screen hr,h.dg_screen hr,h.dg_screen hr,Ambient.lower]
  simp only [deriv_sub_sphere (M.slice.sky_extends exponent r)]
  ring

theorem K_out (x : Sph) (i j : Idx) :
    M.K (point r x) (screen x i) ell (screen x j) =
      r * (M.slice i j).atPoint r x + r ^ 2 / 2 * (M.slice.dot i j).atPoint r x := by
  have hh := (h.cut hr x).radius.ne'
  rw [K,M.dg_ell hh,h.dg_out hr,M.dg_ell' hh]
  simp only [show (screen x j).2.1 = 0 from rfl,show (screen x i).2.1 = 0 from rfl,
    mul_zero,zero_add,sub_zero]
  ring

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
