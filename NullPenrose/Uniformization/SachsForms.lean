module

public import NullPenrose.Uniformization.SachsVariation
public import NullPenrose.Uniformization.SobolevContinuousGradient

/-!
# Reading null quantities from the spacetime metric

In the normalization g(ℓ,n) = −1 the nonaffinity and the normal
connection are opposite components of the covariant derivative of ℓ.
The incoming expansion is the inverse trace of the second form
obtained by pairing the angular Christoffel symbol with −n.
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

def nonaffinity (r : ℝ) (x : Sph) :=
  -M.K (point r x) ell ell (M.n (point r x))

def connection (r : ℝ) (x : Sph) (i : Idx) :=
  -M.K (point r x) (screen x i) ell (M.n (point r x))

def second (r : ℝ) (x : Sph) (i j : Idx) :=
  -M.K (point r x) (screen x i) (screen x j) (M.n (point r x))

def pressure (r : ℝ) (x : Sph) :=
  (∑ i, ∑ j, co M.slice r x i j * M.second r x i j) / r ^ 2

lemma screen_eq (x : Sph) (i : Idx) :
    screen x i = angular (basis i) + (-pt x i) • angular (pt x) := by
  rw [screen,project_apply,Sobolev.ContinuousGradient.coordinate_dot]
  simp [angular, sub_eq_add_neg]

lemma screen_tangent (r : ℝ) (x : Sph) (i : Idx) :
    tangent (point r x) (screen x i) := project_tan x _

lemma ell_tangent (r : ℝ) (x : Sph) : tangent (point r x) ell := by
  simp [tangent,ell]

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

lemma N_tangent (x : Sph) :
    tangent (point r x) (M.N (point r x)) := (h.cut hr x).tangent

lemma n_tangent (x : Sph) :
    tangent (point r x) (M.n (point r x)) := by
  simp only [tangent,n,N,Prod.smul_snd,dotProduct_smul,(h.cut hr x).tangent,smul_zero]

lemma second_symmetric (x : Sph) (i j : Idx) :
    M.second r x i j = M.second r x j i := by
  rw [second,second,h.K_symm hr _ (h.n_tangent hr x)]

theorem lapse (x : Sph) :
    M.profiles.Q.dot.atPoint r x = M.nonaffinity r x * M.profiles.Q.atPoint r x := by
  have v := h.cut hr x
  change M.Q.restrict.dot.atPoint r x = M.nonaffinity r x * M.Q.val (point r x)
  rw [← Field.radial,nonaffinity,n,M.K_smul_right v.radius.ne',M.K_ellell v.radius.ne']
  simp only [N,mul_one,mul_neg,neg_neg]
  field_simp [v.lapse.ne']

lemma projected_metric (x : Sph) (i j : Idx) :
    ∑ k, (M.h k j).val (point r x) * project (pt x) (basis i) k =
      (M.h i j).val (point r x) := by
  have hv := h.cut hr x
  have hn : ∑ k, pt x k * (M.h k j).val (point r x) = 0 := hv.normal j
  have he (k : Idx) : (M.h k j).val (point r x) * (pt x i * pt x k) =
      pt x i * (pt x k * (M.h k j).val (point r x)) := by ring
  simp only [project_apply,Sobolev.ContinuousGradient.coordinate_dot,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,he,← Finset.mul_sum,hn,
    mul_zero,sub_zero]
  simp [basis,Pi.single_apply,mul_ite]

theorem shift (x : Sph) (i : Idx) :
    r ^ 2 * (∑ j, (M.slice j i).atPoint r x * (M.profiles.U.dot j).atPoint r x) =
      2 * M.profiles.Q.atPoint r x * M.connection r x i -
        Sobolev.tangentD i (M.profiles.Q.atRadius r) (pt x) := by
  have v := h.cut hr x
  have he : (∑ k, ∑ j, (M.h k j).val (point r x) *
      project (pt x) (basis i) k * (M.U j).d (point r x) ell) =
      ∑ j, (M.slice j i).atPoint r x * (M.profiles.U.dot j).atPoint r x := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,h.projected_metric hr,Field.radial,v.symmetric i]
    rfl
  have hd : Sobolev.tangentD i (M.profiles.Q.atRadius r) (pt x) =
      M.Q.d (point r x) (screen x i) := (M.Q.horizontal r x i).symm
  rw [hd,connection,n,M.K_smul_right v.radius.ne',screen,M.K_w v.radius.ne',he]
  change r ^ 2 * _ = 2 * M.Q.val (point r x) * _ - _
  rw [show (point r x).1 = r from rfl]
  field_simp [v.lapse.ne']
  ring

lemma co_K_left (x : Sph) (j : Idx) (b c : Event) :
    ∑ i, co M.slice r x i j * M.K (point r x) (screen x i) b c =
    ∑ i, co M.slice r x i j * M.K (point r x) (angular (basis i)) b c := by
  have hn := (h.cut hr x).radius.ne'
  have he (i : Idx) (d : ℝ) :
      co M.slice r x i j * (-pt x i * d) = -(pt x i * co M.slice r x i j) * d := by ring
  simp only [screen_eq,M.K_add_left hn,M.K_smul_left hn,mul_add,he,
    Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_neg_distrib,h.metric.co_normal hr,
    neg_zero,zero_mul,add_zero]

lemma co_K_middle (x : Sph) (i : Idx) (b c : Event) :
    ∑ j, co M.slice r x i j * M.K (point r x) b (screen x j) c =
    ∑ j, co M.slice r x i j * M.K (point r x) b (angular (basis j)) c := by
  have hn := (h.cut hr x).radius.ne'
  have he (j : Idx) (d : ℝ) :
      co M.slice r x i j * (-pt x j * d) = -(pt x j * co M.slice r x i j) * d := by ring
  simp only [screen_eq,M.K_add_middle hn,M.K_smul_middle hn,mul_add,he,
    Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_neg_distrib,h.metric.co_normal_last hr,
    neg_zero,zero_mul,add_zero]

theorem pressure_K (x : Sph) :
    M.profiles.Q.atPoint r x * M.pressure r x =
      -(∑ i, ∑ j, co M.slice r x i j *
        M.K (point r x) (angular (basis i)) (angular (basis j)) (M.N (point r x))) / r ^ 2 := by
  have v := h.cut hr x
  have he (i j : Idx) : co M.slice r x i j * M.second r x i j =
      -(M.Q.val (point r x))⁻¹ * (co M.slice r x i j *
        M.K (point r x) (screen x i) (screen x j) (M.N (point r x))) := by
    rw [second,n,M.K_smul_right v.radius.ne']
    ring
  have hq : M.profiles.Q.atPoint r x = M.Q.val (point r x) := rfl
  simp only [pressure,hq,he,← Finset.mul_sum,h.co_K_middle hr]
  rw [Finset.sum_comm (f := fun i j => co M.slice r x i j *
    M.K (point r x) (screen x i) (angular (basis j)) (M.N (point r x)))]
  simp only [h.co_K_left hr]
  rw [Finset.sum_comm]
  field_simp [v.lapse.ne']

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
