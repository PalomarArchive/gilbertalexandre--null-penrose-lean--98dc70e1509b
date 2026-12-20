module

public import NullPenrose.Uniformization.SachsRaychaudhuri

/-!
# Covariant derivative of the outgoing shape

The scalar multiple of the identity in the outgoing shape is
covariantly constant on each section. The remaining derivative
is the derivative of the shear in the Sobolev angular equations.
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


open AngularFrame (D Smooth D_trace)
open Sobolev (tangentD)

variable (M : Metric)

def DB (r : ℝ) (x : Sph) (i j l : Idx) : ℝ :=
  D i (fun y => M.B r y j l) x + pt x l * M.B r x j i + pt x j * M.B r x i l +
    ∑ k, (M.Γ r x i k l * M.B r x j k - M.Γ r x i j k * M.B r x k l)

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

lemma Γ_zero (x : Sph) (i l : Idx) : ∑ j, pt x j * M.Γ r x i j l = 0 := by
  let s := Sobolev.scale exponent
  exact gamma_normal_last (classical_sobolev exponent)
    ((M.slice.sky_extends exponent r).sub extends_sphere)
    (perturbation (h.metric.covariant hr exponent)) x l i

lemma Γ_sphere (x : Sph) (i j l : Idx) :
    ∑ k, M.Γ r x i k l * sphere j k (pt x) = M.Γ r x i j l := by
  have he (k : Idx) : M.Γ r x i k l * (pt x j * pt x k) =
      pt x j * (pt x k * M.Γ r x i k l) := by ring
  simp only [sphere,mul_sub,mul_ite,mul_one,mul_zero,he,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.mul_sum,h.Γ_zero hr,mul_zero,sub_zero]

lemma sphere_Γ (x : Sph) (i j l : Idx) :
    ∑ k, M.Γ r x i j k * sphere k l (pt x) = M.Γ r x i j l := by
  have he (k : Idx) : M.Γ r x i j k * (pt x k * pt x l) =
      pt x l * (pt x k * M.Γ r x i j k) := by ring
  have ht : ∑ k, pt x k * M.Γ r x i j k = 0 := h.Γ_tangent hr x i j
  simp only [sphere,mul_sub,mul_ite,mul_one,mul_zero,he,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.mul_sum,ht,mul_zero,sub_zero]

lemma B_component (j l : Idx) :
    Smooth 1 (fun x => M.B r x j l) := by
  have he : (fun x => M.B r x j l) = fun x => (M.move (some j) .out r x).2.2 l := by
    simp only [h.move_ie hr]
  rw [he]
  exact (h.move_spatial hr (some j) .out).comp (F := fun u => u l) (coord l).contDiff

lemma D_B (x : Sph) (i j l : Idx) :
    D i (fun t => M.B r t j l) x =
      tangentD i (sphere j l) (pt x) / r +
        tangentD i (Ambient.raise (M.slice.atRadius r-sphere) (M.slice.dot.atRadius r) l j)
          (pt x) / 2 := by
  let s := Sobolev.scale exponent
  let T := Ambient.raise (M.slice.atRadius r-sphere) (M.slice.dot.atRadius r) l j
  have h₁ : ContDiff ℝ 1 (sphere j l) := extends_sphere.smooth j l
  have h₂ : ContDiff ℝ 1 T := raise_cont ((M.slice.sky_extends exponent r).sub extends_sphere)
    (M.slice.dot.sky_extends exponent r).at_one l j
  have he : (fun t => M.B r t j l) = fun t => (fun u => sphere j l u / r + T u / 2) (pt t) :=
    funext fun y => h.B_eq hr y j l
  have hf := ((h₁.div_const r).add (h₂.div_const 2)).differentiable one_ne_zero
  rw [he,D_trace i x (hf _)]
  simp only [tangentD]
  rw [fderiv_fun_add ((h₁.div_const _).differentiable one_ne_zero _)
    ((h₂.div_const _).differentiable one_ne_zero _)]
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const (h₁.differentiable one_ne_zero _),
    fderiv_mul_const (h₂.differentiable one_ne_zero _)]
  simp [T,mul_comm]

lemma DB_round (x : Sph) (i j l : Idx) :
    D i (fun t => M.B r t j l) x + pt x l * M.B r x j i + pt x j * M.B r x i l =
      Ambient.deriv (Ambient.raise (M.slice.atRadius r-sphere) (M.slice.dot.atRadius r))
        i l j (pt x) / 2 := by
  rw [h.D_B hr,h.B_eq hr,h.B_eq hr,tangentD_sphere,
    show sphere j i (pt x) = sphere i j (pt x) by simp [sphere,eq_comm,mul_comm]]
  unfold S Ambient.deriv
  ring

lemma DB_eq (x : Sph) (i j l : Idx) :
    M.DB r x i j l = shapeDerivative (M.slice.atRadius r) (M.slice.dot.atRadius r)
      i l j (pt x) := by
  have he (k : Idx) :
      M.Γ r x i k l * M.B r x j k - M.Γ r x i j k * M.B r x k l =
        (M.Γ r x i k l * sphere j k (pt x) - M.Γ r x i j k * sphere k l (pt x)) / r +
        (M.Γ r x i k l * M.S r x j k - M.Γ r x i j k * M.S r x k l) := by
    rw [h.B_eq hr,h.B_eq hr]
    ring
  rw [DB,h.DB_round hr]
  simp only [he,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,
    h.Γ_sphere hr,h.sphere_Γ hr,sub_self,zero_div,zero_add]
  simp only [shapeDerivative,Γ,S,Finset.sum_sub_distrib,add_div,sub_div,mul_div_assoc,
    Finset.sum_div]

lemma D_B_trace (x : Sph) (i : Idx) :
    ∑ j, D i (fun t => M.B r t j j) x = 0 := by
  have he : (fun t => ∑ j, M.B r t j j) = fun _ => 2 / r := funext (h.B_trace hr)
  rw [← AngularFrame.D_sum i x (u := fun j t => M.B r t j j)
      (fun j => h.B_component hr j j),he,AngularFrame.D_const]

lemma DB_trace (x : Sph) (i : Idx) : ∑ j, M.DB r x i j j = 0 := by
  simp only [DB,Finset.sum_add_distrib,Finset.sum_sub_distrib,h.D_B_trace hr,
    h.B_tangent hr,h.B_normal hr,zero_add]
  rw [Finset.sum_comm,sub_self]

lemma DB_divergence (x : Sph) (i : Idx) :
    ∑ j, M.DB r x j i j =
      shearDiv (M.slice.atRadius r) (M.slice.dot.atRadius r) i (pt x) := by
  simp only [h.DB_eq hr,shearDiv]

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
