module

public import NullPenrose.Uniformization.SobolevDistribution
public import NullPenrose.Uniformization.CKKernel

/-!
# A polynomial primitive for the spherical Laplacian

Consecutive normalized cap kernels differ by the Laplacian of
a single polynomial. The identity uses only the three rotation
generators, so it holds at the poles as well.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Sobolev.Mollifier

/-- The order `k+1` contribution to the spherical logarithmic kernel. -/
def term (k : ℕ) (u v : V3) : ℝ := -(base u v ^ (k + 1) / (k + 1 : ℝ))

lemma term_smooth (k : ℕ) (u : V3) : ContDiff ℝ ∞ (term k u) := by
  change ContDiff ℝ ∞ (fun v => -(((1 + dotLV u v)/2)^(k+1)/(k+1:ℝ)))
  fun_prop

lemma rot_term (k : ℕ) (i : Fin 3) (u v : V3) :
    rotD i (term k u) v = -(base u v ^ k * ((u ⬝ᵥ axis i v)/2)) := by
  have hd := ((((dotLV u).hasFDerivAt (x := v)).const_add (1:ℝ)).mul_const ((2:ℝ)⁻¹))
  have hp := ((hd.pow (k+1)).mul_const (k+1:ℝ)⁻¹).neg
  unfold rotD term base
  change fderiv ℝ (fun y => -(((1 + dotLV u y) / 2) ^ (k+1) / (k+1:ℝ))) v _ = _
  simp only [div_eq_mul_inv]
  erw [hp.fderiv]
  simp only [neg_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, Nat.add_sub_cancel]
  change -((k+1:ℝ)⁻¹ * ((k+1:ℝ) * ((1+u ⬝ᵥ v)*2⁻¹)^k *
    (2⁻¹ * (u ⬝ᵥ axis i v)))) = _
  field_simp


lemma rot_rot_term (k : ℕ) (i : Fin 3) (u v : V3) :
    rotD i (rotD i (term k u)) v =
      -(k * base u v ^ (k-1) * ((u ⬝ᵥ axis i v)^2/4) +
        base u v ^ k * (u ⬝ᵥ axis i (axis i v)/2)) := by
  have hd := ((((dotLV u).hasFDerivAt (x := v)).const_add (1:ℝ)).mul_const ((2:ℝ)⁻¹))
  have hq := (((dotLV u).comp (axis i)).hasFDerivAt (x := v)).mul_const ((2:ℝ)⁻¹)
  have hp := ((hd.pow k).mul hq).neg
  rw [show rotD i (term k u) =
      (fun y => -(((1+dotLV u y)*2⁻¹)^k * ((dotLV u).comp (axis i) y * 2⁻¹)))
      from funext fun y => by rw [rot_term, base, div_eq_mul_inv, div_eq_mul_inv]; rfl]
  unfold rotD
  erw [hp.fderiv]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
    ContinuousLinearMap.comp_apply]
  simp only [base, show ∀ z, dotLV u z = u ⬝ᵥ z from fun _ => rfl]
  ring

lemma axis_gradient (u v : V3) : ∑ i, (u ⬝ᵥ axis i v) ^ 2 =
    (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v)^2 := by
  rw [Fin.sum_univ_three]
  change (u ⬝ᵥ ![0, -v 2, v 1])^2 + (u ⬝ᵥ ![v 2, 0, -v 0])^2 +
    (u ⬝ᵥ ![-v 1, v 0, 0])^2 = _
  simp only [dot3]
  simp
  ring

lemma axis_laplacian (u v : V3) : ∑ i, u ⬝ᵥ axis i (axis i v) = -2*(u ⬝ᵥ v) := by
  rw [Fin.sum_univ_three]
  change u ⬝ᵥ ![0, -v 1, -v 2] + u ⬝ᵥ ![-v 0, 0, -v 2] +
    u ⬝ᵥ ![-v 0, -v 1, 0] = _
  simp only [dot3]
  simp
  ring

lemma lap_term (k : ℕ) (x y : Sph) :
    (∑ i, rotD i (rotD i (term k (pt x))) (pt y)) =
      kernel (k+1) (pt x) (pt y) - kernel k (pt x) (pt y) := by
  simp only [rot_rot_term, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, axis_gradient, axis_laplacian,
    show pt x ⬝ᵥ pt x = 1 from ofLp_dot_self x, show pt y ⬝ᵥ pt y = 1 from ofLp_dot_self y]
  cases k with
  | zero => simp [Mollifier.kernel, base]; ring
  | succ k =>
    simp only [Mollifier.kernel, base, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    ring

end

end NullPenrose.Uniformization.Global
