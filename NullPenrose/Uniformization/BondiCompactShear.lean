module

public import NullPenrose.Uniformization.BondiCompactData

/-!
# Compactified shear divergence

The full angular derivative of the raised radial metric derivative is
taken before setting the inverse radius to zero. The change of angular
connection disappears at the boundary, leaving the round divergence of
the first coefficient, with the minus sign from radial differentiation.

-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

open NullPenrose.ShearedFit
open scoped ContDiff

namespace Compact

open Luminosity Ambient NullPenrose.Potential.Schauder

lemma Profile.angularD {n : ℕ} {F G : Base3 → ℝ} (h : Profile n F G) (i : Idx) (x : V3) :
    Tendsto (fun r : ℝ => r^n * Sobolev.tangentD i (fun y => F (r,y)) x) atTop
      (𝓝 (Sobolev.tangentD i (fun y => G (0,y)) x)) := by
  have he (r : ℝ) : fderiv ℝ (fun y : V3 => F (r,y)) x =
      (fderiv ℝ F (r,x)).comp (ContinuousLinearMap.inr ℝ ℝ V3) :=
    ((h.smooth.differentiable (by simp) _).hasFDerivAt.comp x
      ((hasFDerivAt_const r x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x))).fderiv
  simp only [Sobolev.tangentD,he,ContinuousLinearMap.comp_apply]
  exact h.angular x _

namespace Profiles

variable {X : Fields} (P : Profiles X)

def perturbation (s : ℝ) : Two := fun i j y => s * P.H i j (s,y)
def slope (s : ℝ) : Two := fun i j y => Profile.radialPart 1 (P.H i j) (s,y)
def dual (s : ℝ) := Ambient.inverse (P.perturbation s)
def shape (s : ℝ) := Ambient.raise (P.perturbation s) (P.slope s)
def front : Two := fun i j y => P.H i j (0,y)

lemma perturbation_tail : ∀ᶠ r : ℝ in atTop, X.g.atRadius r - sphere = P.perturbation (r⁻¹) := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (P.metric i j).tail] with r hr
  funext i j x
  simpa only [pow_one] using! hr i j x

lemma dual_smooth (i j : Idx) :
    ContDiff ℝ ∞ (fun z : Base3 => P.dual z.1 i j z.2) := by
  have hp (a b : Idx) : ContDiff ℝ ∞ (fun z : Base3 => P.perturbation z.1 a b z.2) :=
    contDiff_fst.mul (P.metric a b).regular
  have hs : ContDiff ℝ ∞ (fun z : Base3 => sphere i j z.2) := by
    unfold sphere
    fun_prop
  exact contDiff_const.add (((ContDiff.sum fun k _ => hp k k).mul hs).sub (hp i j))

lemma dual_zero (i j : Idx) (x : V3) :
    P.dual 0 i j x = if i = j then 1 else 0 := by
  simp [dual,Ambient.inverse,Ambient.adj,perturbation]

lemma shape_zero (i j : Idx) :
    P.shape 0 i j = -P.front j i := by
  funext x
  change ∑ k, P.dual 0 k i x * P.slope 0 j k x = _
  simp [dual_zero,ite_mul,slope,Profile.radialPart,
    show ((0:ℝ),(0:V3)) = (0:Base3) from rfl,front]

lemma shape_profile (i j : Idx) : Profile 2
    (fun z => Ambient.raise (X.g.atRadius z.1 - sphere) (X.g.dot.atRadius z.1) i j z.2)
    (fun z => P.shape z.1 i j z.2) := by
  have hp (a b : Idx) :
      ContDiff ℝ ∞ (fun z : Base3 => Ambient.inverse (X.g.atRadius z.1 - sphere) a b z.2) := by
    have hs : ContDiff ℝ ∞ (fun z : Base3 => sphere a b z.2) := by unfold sphere; fun_prop
    exact contDiff_const.add (((ContDiff.sum fun k _ =>
      (P.metric k k).smooth).mul hs).sub (P.metric a b).smooth)
  refine ⟨ContDiff.sum fun k _ => (hp k i).mul (X.g.dot j k).smooth,
    ?_,?_⟩
  · change ContDiff ℝ ∞ (fun z : Base3 => ∑ k, P.dual z.1 k i z.2 *
      Profile.radialPart 1 (P.H j k) z)
    exact ContDiff.sum fun k _ => (P.dual_smooth k i).mul (P.derivative j k).regular
  filter_upwards [P.perturbation_tail, eventually_all.mpr fun k => (P.derivative j k).tail]
    with r hr hd
  intro x
  rw [hr,shape,Ambient.raise,Ambient.raise,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ * (X.g.dot j k).val (r,x) = _
  rw [hd k x,smul_eq_mul,smul_eq_mul,mul_left_comm]
  rfl

include P

lemma dual_limit (i j : Idx) (x : V3) :
    Tendsto (fun r => Ambient.inverse (X.g.atRadius r - sphere) i j x) atTop
      (𝓝 (if i = j then 1 else 0)) := by
  rw [← P.dual_zero i j x]
  have ht := ((P.dual_smooth i j).continuous.tendsto (0,x)).comp
    (tendsto_inv_atTop_zero.prodMk_nhds tendsto_const_nhds)
  refine ht.congr' ?_
  filter_upwards [P.perturbation_tail] with r hr
  rw [hr]
  rfl

lemma angular_zero (i j : Idx) (x : V3) :
    Tendsto (fun r => (X.g.atRadius r - sphere) i j x) atTop (𝓝 0) :=
  ((P.metric i j).uniform.zero x).comp (tendsto_id.prodMk tendsto_const_nhds)

lemma deriv_limit (k i j : Idx) (x : V3) :
    Tendsto (fun r => Ambient.deriv (X.g.atRadius r - sphere) k i j x) atTop (𝓝 0) := by
  have ht : Decays (0+1) (fun r => Sobolev.tangentD k ((X.g.atRadius r - sphere) i j) x) :=
    ((P.metric i j).angularD k x).isBigO_one ℝ
  have hv := ht.lower
  simp only [pow_zero,one_mul] at hv
  simpa only [mul_zero,add_zero] using! (hv.add ((P.angular_zero k j x).const_mul
    (x i))).add ((P.angular_zero i k x).const_mul (x j))

lemma gamma_limit (l i j : Idx) (x : V3) :
    Tendsto (fun r => Ambient.gamma (X.g.atRadius r - sphere) l i j x) atTop (𝓝 0) := by
  have ht (b : Idx) :
      Tendsto (fun r => Ambient.lower (X.g.atRadius r - sphere) b i j x) atTop (𝓝 0) := by
    simpa only [add_zero,sub_zero,zero_div] using!
      (((P.deriv_limit i j b x).add (P.deriv_limit j i b x)).sub
        (P.deriv_limit b i j x)).div_const 2
  rw [show (0:ℝ) = ∑ _b : Idx, 0 from by simp]
  unfold Ambient.gamma
  exact tendsto_finsetSum _ fun b _ => by
    simpa only [mul_zero] using (P.dual_limit l b x).mul (ht b)

lemma shape_limit (i j : Idx) (x : V3) :
    Tendsto (fun r : ℝ => r^2 * Ambient.raise (X.g.atRadius r - sphere)
      (X.g.dot.atRadius r) i j x) atTop (𝓝 (-P.front j i x)) := by
  simpa only [P.shape_zero,Pi.neg_apply] using! (P.shape_profile i j).atPoint x

lemma covariant_limit (i j : Idx) (x : V3) :
    Tendsto (fun r : ℝ => r^2 * Ambient.deriv
      (Ambient.raise (X.g.atRadius r - sphere) (X.g.dot.atRadius r)) i i j x)
      atTop (𝓝 (-Ambient.deriv P.front i j i x)) := by
  have ht := (P.shape_profile i j).angularD i x
  simp only [P.shape_zero, Sobolev.tangentD, fderiv_neg, neg_apply] at ht
  have hu := (ht.add ((P.shape_limit i j x).const_mul (x i))).add
    ((P.shape_limit i i x).const_mul (x j))
  rw [show -Ambient.deriv P.front i j i x =
    -Sobolev.tangentD i (P.front j i) x + x i * -P.front j i x + x j * -P.front i i x by
      unfold Ambient.deriv
      ring]
  refine hu.congr' (Eventually.of_forall fun r => ?_)
  change r^2 * Sobolev.tangentD i
    (Ambient.raise (X.g.atRadius r - sphere) (X.g.dot.atRadius r) i j) x +
    x i * _ + x j * _ = _
  unfold Ambient.deriv
  ring

lemma correction_limit (i j : Idx) (x : V3) :
    Tendsto (fun r : ℝ => r^2 * ∑ k,
      (Ambient.gamma (X.g.atRadius r - sphere) i i k x *
        Ambient.raise (X.g.atRadius r - sphere) (X.g.dot.atRadius r) k j x -
      Ambient.gamma (X.g.atRadius r - sphere) k i j x *
        Ambient.raise (X.g.atRadius r - sphere) (X.g.dot.atRadius r) i k x))
      atTop (𝓝 0) := by
  simp only [Finset.mul_sum]
  rw [show (0:ℝ) = ∑ _k : Idx, 0 from by simp]
  refine tendsto_finsetSum _ fun k _ => ?_
  have ht := ((P.gamma_limit i i k x).mul (P.shape_limit k j x)).sub
    ((P.gamma_limit k i j x).mul (P.shape_limit i k x))
  rw [zero_mul,zero_mul,sub_zero] at ht
  exact ht.congr (fun r => by ring)

lemma divergence_limit (j : Idx) (x : V3) :
    Tendsto (fun r : ℝ => r^2 * X.divShear r j x)
      atTop (𝓝 (∑ i, -Ambient.deriv P.front i j i x / 2)) := by
  simp only [Fields.divShear,shearDiv,Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  have ht := ((P.covariant_limit i j x).add (P.correction_limit i j x)).div_const 2
  rw [add_zero] at ht
  unfold shapeDerivative
  exact ht.congr (fun r => by ring)

end Profiles

end Compact

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
