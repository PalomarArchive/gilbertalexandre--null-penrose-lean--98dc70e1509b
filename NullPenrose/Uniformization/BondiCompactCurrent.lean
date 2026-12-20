module

public import NullPenrose.Uniformization.BondiCompactShear

/-!
# The leading mixed equation from null energy domination

After scaling the connection equation by the area weight, the mixed
source has a limit without an asymptotic expansion of its own. Its
inverse-metric norm is controlled by the product of the two fluxes.
The limiting Euclidean square is zero component by component.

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

include P in
lemma kappa_gradient (i : Idx) (x : V3) :
    Tendsto (fun r : ℝ => r^2 * Sobolev.tangentD i (X.kappa r) x) atTop (𝓝 0) := by
  let u := project x (basis i)
  have hd := P.differentiated.toOrders.kappa
  have he (r : ℝ) : Sobolev.tangentD i (X.kappa r) x =
      fderiv ℝ (Function.uncurry X.kappa) (r,x) (0,u) := by
    have hf := ((hd.diff (r,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const r x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x))).fderiv
    exact congrArg (fun L : V3 →L[ℝ] ℝ => L u) hf
  have ht : Decays (2+1) (fun r => fderiv ℝ (Function.uncurry X.kappa) (r,x) (0,u)) :=
    (hd.ambient.linear (ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),u))).value.along x
  simp only [he]
  exact ht.lower

def defect (i : Idx) (x : V3) :=
  P.W i (0,x) + ∑ k, -Ambient.deriv P.front k i k x / 2

include s

lemma current (i : Idx) (x : Sph) : Tendsto
    (fun r : ℝ => r^2 * (X.J i).atPoint r x) atTop (𝓝 (P.defect i (pt x))) := by
  have hw : Tendsto (fun r : ℝ => r * (X.w i).atPoint r x) atTop
      (𝓝 (P.W i (0,pt x))) := by simpa only [pow_one] using! (P.connection i).atPoint (pt x)
  have hd : Tendsto (fun r : ℝ => r^2 * (X.w.dot i).atPoint r x) atTop
      (𝓝 (- P.W i (0,pt x))) := by
    simpa only [Nat.cast_one,neg_smul,one_smul] using! (P.connection i).derivative_limit (pt x)
  have ht := ((((hw.const_mul 2).add hd).add (P.divergence_limit i (pt x))).sub
    (P.kappa_gradient i (pt x)))
  rw [sub_zero,show (2:ℝ)*P.W i (0,pt x) + -P.W i (0,pt x) = P.W i (0,pt x) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop a] with r hr
  linarith only [s.connection r hr x i]

lemma raised_current (i : Idx) (x : Sph) :
    Tendsto (fun r : ℝ => r^2 * Ambient.up (X.g.atRadius r) (X.J.atRadius r) i (pt x))
      atTop (𝓝 (P.defect i (pt x))) := by
  have ht : Tendsto (fun r => ∑ j, Ambient.inverse (X.g.atRadius r - sphere) i j (pt x) *
      (r^2 * (X.J j).atPoint r x)) atTop
      (𝓝 (∑ j, (if i = j then 1 else 0) * P.defect j (pt x))) :=
    tendsto_finsetSum _ fun j _ => (P.dual_limit i j _).mul (P.current s j x)
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at ht
  refine ht.congr fun r => ?_
  rw [Ambient.up,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma current_square (x : Sph) :
    Tendsto (fun r : ℝ => r^4 * X.square X.J r x) atTop
      (𝓝 (∑ i, P.defect i (pt x)^2)) := by
  simp only [Fields.square,Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [sq]
  exact ((P.current s i x).mul (P.raised_current s i x)).congr fun r => by ring

theorem defect_zero (i : Idx) (x : Sph) : P.defect i (pt x) = 0 := by
  have hj : Decays (3+1) (fun r => X.j.atPoint r x) := P.outgoing.uniform.along (pt x)
  have he : Decays (3+1) (fun r => X.e.atPoint r x) := P.incoming.uniform.along (pt x)
  have hm := ((hj.lower.mul he.lower).const_mul 4)
  simp only [mul_zero] at hm
  have hs : (∑ k, P.defect k (pt x)^2) ≤ 0 := by
    refine le_of_tendsto_of_tendsto (P.current_square s x) hm ?_
    filter_upwards [eventually_gt_atTop a] with r hr
    have hu := mul_le_mul_of_nonneg_left (s.cone r hr x) (by positivity : 0 ≤ r^4)
    exact hu.trans_eq (by ring)
  have hle := Finset.single_le_sum (f := fun k => P.defect k (pt x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hle.trans hs) (sq_nonneg _))

include P in
lemma current_zero (i : Idx) (x : Sph) :
    Tendsto (fun r : ℝ => r^2 * (X.J i).atPoint r x) atTop (𝓝 0) := by
  rw [← P.defect_zero s i x]
  exact P.current s i x

end Profiles

end Compact

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
