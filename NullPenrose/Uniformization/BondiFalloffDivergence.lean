module

public import NullPenrose.Uniformization.BondiFalloffConnection
public import NullPenrose.Uniformization.BondiAngularInterpolation
public import NullPenrose.Uniformization.BondiQuarterDecay

/-!
# Leading divergence of the connection

Raising the connection changes its first coefficient only by a
lower-order term. Interpolation on the sphere controls the derivative
of this approximation. The luminosity determinant then identifies the
divergence with the round divergence of the raised connection.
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

open Real

variable {X : Fields} (P : Falloff X)

def raised (X : Fields) (i : Idx) (z : Base3) :=
  Ambient.up (X.g.atRadius z.1) (X.w.atRadius z.1) i z.2

def raisingError (X : Fields) (i : Idx) (z : Base3) :=
  ∑ j, Ambient.adj (metricPart X z.1) i j z.2 * (z.1 * (X.w j).val z)

def residual (i : Idx) (z : Base3) := z.1 * raised X i z - P.W z.2 i

lemma raised_eq (X : Fields) (i : Idx) (z : Base3) :
    z.1 * raised X i z = z.1 * (X.w i).val z + raisingError X i z := by
  simp only [raised,Ambient.up,Ambient.inverse,add_mul,ite_mul,one_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_add,
    raisingError,Finset.mul_sum]
  change _ + ∑ j, z.1 * (_ * (X.w j).val z) = _ + _
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

include P

lemma raised_order (i : Idx) : ScaledOrder 1 2 (raised X i) := by
  have hi (j : Idx) := (P.inv i j).scaled.lower.lower.lower
  simp only [pow_zero,one_mul] at hi
  exact ScaledOrder.sum Finset.univ fun j => (hi j).mul (P.connection j)

lemma raising_order (i : Idx) : ScaledOrder 1 2 (raisingError X i) :=
  ScaledOrder.sum Finset.univ fun j =>
    ((Leading.adj (H := metricPart X) (A := P.front) P.perturbation i j).order.lower.lower.lower).mul
      (P.connection j).radius

lemma residual_order (i : Idx) : ScaledOrder 0 2 (P.residual i) :=
  (P.raised_order i).radius.sub (ScaledOrder.fixed ((P.W_smooth i).of_le (by norm_num)))

lemma square_order : ScaledOrder 2 2
    (fun z => ∑ i, (X.w i).val z * raised X i z) :=
  ScaledOrder.sum Finset.univ fun i => (P.connection i).mul (P.raised_order i)

lemma residual_derivative (r : ℝ) (x : V3) (i j : Idx) :
    fderiv ℝ (P.residual i) (r,x) (0,project x (basis j)) =
      r * Sobolev.tangentD j (Ambient.up (X.g.atRadius r) (X.w.atRadius r) i) x -
        Sobolev.tangentD j (fun y => P.W y i) x := by
  let y := project x (basis j)
  have hw := (P.W_smooth i).differentiable (by norm_num)
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (r,x))).mul
    ((P.raised_order i).diff _).hasFDerivAt).sub
      ((hw x).hasFDerivAt.comp (r,x) (hasFDerivAt_snd (𝕜 := ℝ)))
  unfold residual
  erw [hd.fderiv]
  change _ = r * fderiv ℝ (fun y => raised X i (r,y)) x y - _
  rw [Leading.slice (P.raised_order i).diff]
  simp [y,Sobolev.tangentD]

variable {p : Ex} {a : ℝ} (s : X.Solves p a)
include s

lemma residual_bound (i : Idx) : ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, ∀ x : Sph,
    √r * |P.residual i (r,pt x)| ≤ C := by
  obtain ⟨B,_,hb⟩ := P.uniform_connection s i
  obtain ⟨C,_,hc⟩ := (P.raising_order i).value.sky
  refine ⟨B+C,?_⟩
  filter_upwards [hb,hc,eventually_ge_atTop 1] with r hr ht hp
  intro x
  have hm : √r * |raisingError X i (r,pt x)| ≤ C := by
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (.inr hp))
      (abs_nonneg _)).trans ?_
    simpa only [pow_one,smul_eq_mul,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (zero_le_one.trans hp)] using ht x
  rw [residual,raised_eq,add_sub_right_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (hr x) hm

lemma derivative_limit (x : Sph) (i j : Idx) : Quarter (fun r =>
    r * Sobolev.tangentD j (Ambient.up (X.g.atRadius r) (X.w.atRadius r) i) (pt x) -
      Sobolev.tangentD j (fun y => P.W y i) (pt x)) := by
  obtain ⟨_,hb⟩ := P.residual_bound s i
  obtain ⟨B,ht⟩ := AngularEstimate.interpolate (P.residual_order i) hb x
    (project_tan x (basis j))
  simp only [P.residual_derivative] at ht
  exact Quarter.of_bound ht

lemma div_limit (x : Sph) : Quarter (fun r =>
    r * X.div r x - Sobolev.roundDiv (fun i y => P.W y i) x) := by
  let _ := Sobolev.scale p
  refine (Quarter.sum Finset.univ fun i => P.derivative_limit s x i i).congr ?_
  filter_upwards [eventually_gt_atTop a] with r hr
  rw [Fields.div,Ambient.divergence_eq (classical_sobolev p) (X.g.sky_extends p r)
    (s.covariant hr) (s.unit_area hr) (s.w_tangent hr)]
  simp only [Sobolev.roundDiv,Finset.mul_sum,Finset.sum_sub_distrib]

end Falloff

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
