module

public import NullPenrose.Uniformization.BondiCompactCurrent

/-!
# Recovery of the geometric orders at null infinity

Contracting the limiting connection equation against each tangent
vector recovers the first angular divergence law. This supplies the
full input to the change of observer and the affine normalization.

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

namespace Profiles

variable {X : Fields} {p : Ex} {a : ℝ} (P : Profiles X) (s : X.Solves p a)

def leading (x : V3) := P.first (0,x)

lemma leading_basis (x : V3) (i j : Idx) :
    P.leading x (basis j) i = P.front j i x := by
  change ∑ k, P.front k i x * basis j k = _
  simp [basis,Pi.single_apply,mul_ite]

lemma leading_derivative (x : V3) (i j : Idx) (d : V3) :
    fderiv ℝ P.leading x d (basis j) i = fderiv ℝ (P.front j i) x d := by
  have hm : DifferentiableAt ℝ P.leading x :=
    P.deviation.leading_smooth.differentiable (by simp) _
  have hh := ((CK.coord i).hasFDerivAt.comp x
    (hm.hasFDerivAt.clm_apply (hasFDerivAt_const (basis j) x))).fderiv
  change fderiv ℝ (fun y => P.leading y (basis j) i) x = _ at hh
  simp only [P.leading_basis,ContinuousLinearMap.comp_zero,zero_add] at hh
  rw [hh]
  rfl

lemma tensor_div (x u : V3) :
    tensorDiv P.leading x u = ∑ j, (∑ i, Sobolev.tangentD i (P.front j i) x) * u j := by
  rw [tensorDiv,tangentialTrace,trace3_apply]
  change ∑ i, fderiv ℝ P.leading x (project x (basis i)) u i = _
  conv_lhs => rw [← basis_decomp u]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    P.leading_derivative,Sobolev.tangentD]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,mul_comm]

include s

lemma front_normal (x : Sph) (j : Idx) :
    ∑ i, pt x i * P.front j i (pt x) = 0 := by
  have ht : Tendsto (fun r : ℝ => ∑ i, pt x i * (r * SkyFamily.perturb X j i (r,pt x)))
      atTop (𝓝 (∑ i, pt x i * P.front j i (pt x))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [pow_one] using! ((P.metric j i).atPoint (pt x)).const_mul (pt x i)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop a] with r hr
  have hn : ∑ i, pt x i * sphere j i (pt x) = 0 := by
    have hs : ∑ i, pt x i * pt x i = 1 := pt_dot_self x
    simp only [sphere,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_left_comm _ (pt x j),← Finset.mul_sum,
      hs,sub_self]
  change 0 = ∑ i, pt x i * (r * ((X.g j i).atPoint r x - sphere j i (pt x)))
  simp only [s.symm r hr x j,mul_left_comm _ r,← Finset.mul_sum,mul_sub,
    Finset.sum_sub_distrib,s.normal r hr x j,hn,sub_zero,mul_zero]

lemma contraction (x : Sph) (j : Idx) :
    2 * P.W j (0,pt x) = (∑ i, Sobolev.tangentD i (P.front j i) (pt x)) +
      pt x j * (∑ i, P.front i i (pt x)) := by
  have he := P.defect_zero s j x
  simp only [defect, ← Finset.sum_div, Finset.sum_neg_distrib, Ambient.deriv,
    Finset.sum_add_distrib,P.front_normal s x,← Finset.mul_sum] at he
  linarith only [he]

lemma mixed (x : Sph) (u : V3) (hu : u ⬝ᵥ pt x = 0) :
    2 * (P.form (0,pt x) ⬝ᵥ u) = tensorDiv P.leading (pt x) u := by
  rw [P.tensor_div]
  unfold form dotProduct
  rw [Finset.mul_sum]
  simp only [← mul_assoc,P.contraction s x,add_mul,Finset.sum_add_distrib]
  have hz : ∑ j, pt x j * (∑ i, P.front i i (pt x)) * u j = 0 := by
    simp only [mul_comm _ (u _),← mul_assoc,← Finset.sum_mul]
    exact (congrArg (fun t => t * (∑ i, P.front i i (pt x))) hu).trans (zero_mul _)
  rw [hz,add_zero]

def orders (s : X.Solves p a) : Smooth.Orders X where
  H := P.leading
  W := fun x => P.form (0,x)
  m := P.mass
  smooth := fun _ => P.deviation.leading_smooth.differentiable (by simp) _
  metric := fun x => by simpa only [pow_one] using! P.deviation.atPoint (pt x)
  angular := fun x u _ => by simpa only [pow_one] using! P.deviation.angular (pt x) u
  radial := fun x => by
    simpa only [Nat.cast_one,neg_smul,one_smul] using! P.deviation.derivative_limit (pt x)
  connection_order := fun x => by simpa only [pow_one] using! P.tor.atPoint (pt x)
  mixed := P.mixed s
  pressure := P.renormalized
  matter_out := fun x => P.outgoing.uniform.along (pt x)
  matter_in := fun x => P.incoming.uniform.along (pt x)

end Profiles

end Compact

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
