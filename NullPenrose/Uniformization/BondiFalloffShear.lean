module

public import NullPenrose.Uniformization.BondiFalloff
public import NullPenrose.Uniformization.BondiLeadingTensor

/-!
# Leading shear and its divergence

The radial derivative of the conformal metric has leading
coefficient minus the metric perturbation. Commuting the round
derivative with this expansion identifies the leading term of the
divergence in the mixed constraint.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

namespace Falloff

variable {X : Fields} (P : Falloff X)

def slope : Two := fun i j => -P.front j i

def W (x : V3) : V3 := fun j => -(∑ i, Ambient.deriv P.slope i i j x / 2)

def metricPart (X : Fields) (r : ℝ) : Two := X.g.atRadius r - sphere

def shearPart (X : Fields) (r : ℝ) : Two := Ambient.raise (metricPart X r) (X.g.dot.atRadius r)

lemma perturbation (i j : Idx) :
    Leading 1 5 (fun z => metricPart X z.1 i j z.2) (P.front i j) := P.metric i j

include P in
lemma inv (i j : Idx) :
    Leading 0 5 (fun z => Ambient.inverse (metricPart X z.1) i j z.2)
      (fun _ => if i = j then 1 else 0) := by
  exact Leading.inv (H := metricPart X) (A := P.front) P.perturbation i j

lemma gamma (l i j : Idx) :
    Leading 1 4 (fun z => Ambient.gamma (metricPart X z.1) l i j z.2)
      (Ambient.lower P.front l i j) :=
  Leading.gamma (H := metricPart X) (A := P.front) P.perturbation l i j

lemma velocity (i j : Idx) :
    Leading 2 4 (fun z => X.g.dot.atRadius z.1 i j z.2) (-P.front i j) := by
  have hd := (P.metric i j).derivative
  convert hd using 1
  funext z
  have hs : ContDiff ℝ 1 (sphere i j) := by unfold sphere; fun_prop
  have he := (((X.g i j).smooth.differentiable (by simp) z).hasFDerivAt.sub
    ((hs.differentiable one_ne_zero z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ)))).fderiv
  unfold SkyFamily.perturb
  erw [he]
  simp
  rfl

lemma shape (i j : Idx) :
    Leading 2 4 (fun z => shearPart X z.1 i j z.2) (P.slope i j) :=
  Leading.raised (H := metricPart X) (A := P.front) (L := X.g.dot.atRadius) (B := -P.front)
    (fun a b => (P.perturbation a b).lower) P.velocity i j

lemma shear_derivative (l i j : Idx) :
    Leading 2 3
      (fun z => Ambient.shapeDerivative (X.g.atRadius z.1) (X.g.dot.atRadius z.1) l i j z.2)
      (fun x => Ambient.deriv P.slope l i j x / 2) := by
  have hc := Leading.sum Finset.univ fun t =>
    ((P.gamma i l t).drop.lower.mul (P.shape t j).lower).sub
      ((P.gamma t l j).drop.lower.mul (P.shape i t).lower)
  have hd := Leading.covariant (H := shearPart X) (A := P.slope) P.shape l i j
  simpa only [zero_mul,sub_zero,Finset.sum_const_zero,add_zero] using! (hd.add hc).div 2

lemma divergence (j : Idx) :
    Leading 2 3 (fun z => X.divShear z.1 j z.2) (fun x => -P.W x j) := by
  simp only [W,neg_neg]
  exact Leading.sum Finset.univ fun i => P.shear_derivative i i j

lemma W_smooth (j : Idx) : ContDiff ℝ 3 (fun x => P.W x j) := by
  simpa only [neg_neg] using! (P.divergence j).regular.neg

lemma tensor_div (x u : V3) :
    tensorDiv P.leading x u = ∑ j, (∑ i, Sobolev.tangentD i (P.front j i) x) * u j := by
  have hd : fderiv ℝ P.leading x = Smooth.matrix.comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        fderiv ℝ (P.front i j) x) := by
    exact (Smooth.matrix.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun i =>
      hasFDerivAt_pi.mpr fun j => ((P.metric i j).regular.differentiable
        (by norm_num) x).hasFDerivAt)).fderiv
  rw [tensorDiv,tangentialTrace,trace3_apply,hd]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

variable {p : Ex} {a : ℝ} (s : X.Solves p a)
include s

lemma normal (x : Sph) (j : Idx) : ∑ i, pt x i * P.front j i (pt x) = 0 := by
  let _ := Sobolev.scale p
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    ((P.perturbation j i).limit (pt x)).const_mul (pt x i)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop a] with r hr
  have hn := ((X.g.sky_extends p r).sub extends_sphere).normal_last
    (Bondi.perturbation (s.covariant hr)) x j
  simp only [pow_one,mul_left_comm _ r,← Finset.mul_sum]
  exact (congrArg (r * ·) hn).trans (mul_zero _) |>.symm

lemma connection_coefficient (x : Sph) (j : Idx) :
    2 * P.W (pt x) j = (∑ i, Sobolev.tangentD i (P.front j i) (pt x)) +
      pt x j * ∑ i, P.front i i (pt x) := by
  simp only [W,slope,Ambient.deriv,Sobolev.tangentD,fderiv_neg,neg_apply,Pi.neg_apply,
    mul_neg,← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    P.normal s x,← Finset.mul_sum]
  ring

lemma mixed (x : Sph) (u : V3) (hu : u ⬝ᵥ pt x = 0) :
    2 * (P.W (pt x) ⬝ᵥ u) = tensorDiv P.leading (pt x) u := by
  rw [P.tensor_div,dotProduct,Finset.mul_sum]
  simp only [← mul_assoc,P.connection_coefficient s x,add_mul,Finset.sum_add_distrib]
  rw [add_eq_left]
  simp only [mul_comm _ (u _),← mul_assoc,← Finset.sum_mul]
  exact (congrArg (fun t => t * (∑ i, P.front i i (pt x))) hu).trans (zero_mul _)

end Falloff

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
