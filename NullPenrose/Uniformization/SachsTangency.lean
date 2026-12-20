module

public import NullPenrose.Uniformization.SachsConstraints

/-!
# Tangency of the mixed Ricci component

The projected coordinate fields obey one relation. Differentiating
it for the shape operator gives the corresponding relation for the
Codazzi divergence. Thus the mixed Ricci components form a genuine
one-form on the sphere.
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


open AngularFrame (D)

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

lemma D_B_normal (x : Sph) (i l : Idx) :
    ∑ j, pt x j * D i (fun t => M.B r t j l) x = -M.B r x i l := by
  have hd := AngularFrame.D_sum i x (u := fun j t => pt t j * M.B r t j l)
    (fun j => (AngularFrame.smooth_coord j 1).mul (h.B_component hr j l))
  have he : (fun t => ∑ j, pt t j * M.B r t j l) = fun _ => 0 :=
    funext fun t => h.B_normal hr t l
  have hp : ∑ j, sphere i j (pt x) * M.B r x j l = M.B r x i l := by
    simp only [sphere,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum,
      h.B_normal hr,mul_zero,sub_zero]
  have hm (j : Idx) : D i (fun t => pt t j * M.B r t j l) x =
      sphere i j (pt x) * M.B r x j l + pt x j * D i (fun y => M.B r y j l) x := by
    rw [AngularFrame.D_mul i x (AngularFrame.smooth_coord j 1) (h.B_component hr j l),
      AngularFrame.D_coord]
  rw [he,AngularFrame.D_const] at hd
  simp only [hm,Finset.sum_add_distrib,hp] at hd
  exact eq_neg_of_add_eq_zero_right hd.symm

lemma DB_normal (x : Sph) (i l : Idx) : ∑ j, pt x j * M.DB r x i j l = 0 := by
  have hu : ∑ j, pt x j * pt x j = 1 := pt_dot_self x
  have hs : ∑ j, pt x j * (∑ k, (M.Γ r x i k l * M.B r x j k -
      M.Γ r x i j k * M.B r x k l)) = 0 := by
    simp only [Finset.mul_sum,mul_sub,mul_left_comm (pt x _) (M.Γ r x i _ l)]
    rw [Finset.sum_comm]
    have hz (j k : Idx) : pt x j * (M.Γ r x i j k * M.B r x k l) =
        (pt x j * M.Γ r x i j k) * M.B r x k l := by ring
    simp only [hz,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,h.B_normal hr,
      h.Γ_zero hr,mul_zero,zero_mul,sub_zero,Finset.sum_const_zero]
  have hx (j : Idx) : pt x j * (pt x j * M.B r x i l) = pt x j * pt x j * M.B r x i l :=
    (mul_assoc _ _ _).symm
  simp only [DB,mul_add,Finset.sum_add_distrib,hs,h.D_B_normal hr,hx,
    mul_left_comm (pt x _) (pt x l),← Finset.mul_sum,← Finset.sum_mul,h.B_normal hr,
    hu,one_mul,mul_zero,add_zero,neg_add_cancel]

lemma divShear_normal (x : Sph) :
    ∑ j, pt x j * shearDiv (M.slice.atRadius r) (M.slice.dot.atRadius r) j (pt x) = 0 := by
  simp only [← h.DB_divergence hr,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h.DB_normal hr,Finset.sum_const_zero]

end Regular

lemma gradient_tangent (f : V3 → ℝ) (x : Sph) :
    ∑ i, pt x i * Sobolev.tangentD i f (pt x) = 0 := by
  have he : (∑ i, pt x i • basis i) = pt x := by
    funext j
    simp [Finset.sum_apply,basis,Pi.single_apply,mul_ite]
  have hd := congrArg (fun v => fderiv ℝ f (pt x) (project (pt x) v)) he
  simpa only [map_sum,map_smul,smul_eq_mul,project_self,map_zero] using! hd

namespace Restriction

variable {M : Metric} {X : Fields} {a r : ℝ} (h : M.Restriction X a) (hr : a < r)
include h hr

lemma radial_normal (x : Sph) : ∑ i, pt x i * (X.w.dot i).atPoint r x = 0 := by
  have he : (fun t => ∑ i, pt x i * (X.w i).atPoint t x) =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hr] with t ht
    exact h.tangent ht x
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((X.w i).point_deriv r x).const_mul (pt x i)).unique
      ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq he)

theorem ricci_normal (x : Sph) : ∑ i, pt x i * M.ricciLA r x i = 0 := by
  simp only [h.regular.ricci_LA hr,h.derivative_kappa hr,h.derivative_w hr,
    mul_sub,mul_add,mul_left_comm (pt x _) (2 / r),Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,h.regular.W_normal hr,h.radial_normal hr,
    h.regular.divShear_normal hr,gradient_tangent,mul_zero,add_zero,sub_zero]

theorem mixed_tangent (x : Sph) : ∑ i, pt x i * (X.J i).atPoint r x = 0 := by
  simp only [h.mixed r hr,h.ricci_normal hr]

end Restriction

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
