module

public import NullPenrose.Uniformization.SachsMixed

/-!
# Gauss equation on a luminosity cut

Compute the angular part of the curvature commutator in the
projected frame. Its intrinsic part is the round sphere tensor
plus the first derivative and quadratic connection terms.
The two mixed products contain the null second forms.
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

variable (M : Metric)

def intrinsicTerm (r : ℝ) (x : Sph) (i j k l : Idx) :=
  deriv3 (gamma (M.slice.atRadius r - sphere)) i l j k (pt x) +
    ∑ m, M.Γ r x i m l * M.Γ r x j k m

def intrinsic (r : ℝ) (x : Sph) (i j k l : Idx) :=
  sphere j k (pt x) * sphere i l (pt x) - sphere i k (pt x) * sphere j l (pt x) +
    (M.intrinsicTerm r x i j k l - M.intrinsicTerm r x j i k l)

lemma projection_eq (x : Sph) (i j : Idx) :
    project (pt x) (basis i) j = sphere i j (pt x) := by
  rw [project_apply,Sobolev.ContinuousGradient.coordinate_dot]
  simp [sphere,basis,Pi.single_apply,eq_comm]

lemma L_eq (r : ℝ) (x : Sph) (i j l : Idx) :
    M.L r x i j l = M.Γ r x i j l - pt x j * sphere i l (pt x) := by
  rw [L,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,projection_eq]

lemma D_Γ (r : ℝ) (x : Sph) (i j k l : Idx) :
    D i (fun y => M.Γ r y j k l) x =
      Sobolev.tangentD i (gamma (M.slice.atRadius r-sphere) l j k) (pt x) := by
  let s := Sobolev.scale exponent
  exact D_trace i x (((M.slice.sky_extends exponent r).sub extends_sphere).gamma_cont l j k
    |>.differentiable one_ne_zero _)

lemma D_sphere (x : Sph) (i j l : Idx) :
    D i (fun y => sphere j l (pt y)) x =
      -(sphere i j (pt x) * pt x l + pt x j * sphere i l (pt x)) := by
  let s := Sobolev.scale exponent
  have hh : ContDiff ℝ 1 (sphere j l) := extends_sphere.smooth _ _
  rw [D_trace i x (hh.differentiable one_ne_zero _)]
  exact tangentD_sphere _ _ _ _

lemma D_L (r : ℝ) (x : Sph) (i j k l : Idx) :
    D i (fun y => M.L r y j k l) x =
      Sobolev.tangentD i (gamma (M.slice.atRadius r-sphere) l j k) (pt x) -
        (sphere i k (pt x) * sphere j l (pt x) -
          pt x k * (sphere i j (pt x) * pt x l + pt x j * sphere i l (pt x))) := by
  let s := Sobolev.scale exponent
  have hg : Smooth 1 (fun y => M.Γ r y j k l) :=
    (AngularFrame.smooth_pt 1).comp
      (((M.slice.sky_extends exponent r).sub extends_sphere).gamma_cont l j k)
  have hp : Smooth 1 (fun y => sphere j l (pt y)) :=
    (AngularFrame.smooth_pt 1).comp (extends_sphere.smooth _ _)
  have hc := AngularFrame.smooth_coord k 1
  simp only [L_eq]
  rw [AngularFrame.D_sub i x hg (hc.mul hp),AngularFrame.D_mul i x hc hp,D_Γ,
    AngularFrame.D_coord,D_sphere]
  ring

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

lemma action_L (x : Sph) (i j k l : Idx) :
    ∑ m, M.L r x j k m * M.L r x i m l =
      (∑ m, M.Γ r x i m l * M.Γ r x j k m) - pt x k * M.Γ r x i j l := by
  rw [tangent_action (h.L_tangent hr x j k)]
  simp only [L_eq,mul_sub,Finset.sum_sub_distrib,
    mul_left_comm (M.Γ r x i _ l) (pt x k),← Finset.mul_sum,h.Γ_sphere hr]

lemma double_angular (x : Sph) (i j k l : Idx) :
    (M.nabla (some i) (M.move (some j) (.axis k)) r x).2.2 l =
      M.intrinsicTerm r x i j k l + M.second r x j k * M.B r x i l +
        M.outgoing r x j k * M.C r x i l - sphere i k (pt x) * sphere j l (pt x) -
        pt x j * M.L r x i k l - pt x k * (M.Γ r x j i l + M.Γ r x i j l) := by
  simp only [nabla,delta,correction,h.move_ij hr,h.move_ie hr,h.move_in hr,h.action_L hr]
  rw [D_L,L_eq,L_eq,intrinsicTerm,deriv3]
  rw [show sphere j i (pt x) = sphere i j (pt x) by simp [sphere,eq_comm,mul_comm]]
  unfold Γ
  ring

theorem gauss_equation (x : Sph) (i j k l : Idx) :
    (M.R (some i) (some j) (.axis k) r x).2.2 l =
      M.intrinsic r x i j k l + M.second r x j k * M.B r x i l +
        M.outgoing r x j k * M.C r x i l - M.second r x i k * M.B r x j l -
        M.outgoing r x i k * M.C r x j l := by
  simp only [R,bracket,Prod.snd_sub,Prod.smul_snd,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,h.double_angular hr,h.move_ij hr,intrinsic]
  ring

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
