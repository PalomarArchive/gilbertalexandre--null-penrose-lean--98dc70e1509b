module

public import NullPenrose.Uniformization.SachsDivergentAxis

/-!
# Products of polar tensors and their determinant

The eigenvalues of a polar tensor are a and a + b·width. The
determinant identity uses contractions only and covers both poles.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Divergent

open scoped ContDiff
open Sobolev.ContinuousGradient (coordinate_dot)

variable (x : Sph)
local notation "v" => pt x

lemma rank_project (a b : ℝ) (i j : Idx) :
    ∑ l, rank v a b i l * sphere j l v = rank v a b i j := by
  have h : ∑ l, rank v a b i l * v l = 0 := by
    simpa only [fun l => rank_symmetric v a b l i,mul_comm] using rank_normal x a b i
  have he (l : Idx) :
      rank v a b i l * (v j * v l) = v j * (rank v a b i l * v l) := by ring
  simp only [sphere,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,he,← Finset.mul_sum,h,mul_zero,sub_zero]

lemma rank_mul (a b c d : ℝ) (i j : Idx) :
    ∑ l, rank v a b i l * rank v c d j l =
      rank v (a*c) (a*d + b*c + b*d*width v) i j := by
  have he (l : Idx) : rank v a b i l * rank v c d j l =
      c * (rank v a b i l * sphere j l v) +
      d * axis v j * (rank v a b i l * axis v l) := by
    unfold rank
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,rank_project,rank_action]
  unfold rank
  ring

lemma rank_pair (a b c d : ℝ) :
    ∑ i, ∑ j, rank v a b i j * rank v c d i j =
      a*c + (a+b*width v)*(c+d*width v) := by
  simp only [rank_mul,rank_trace]
  ring

lemma rank_det {G : Two} (a b : ℝ) (h : ∀ i j, G i j v = rank v a b i j) :
    det2 G v = 2*a*(a+b*width v) := by
  simp only [det2,h,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    rank_trace,rank_pair]
  ring

lemma shape_square :
    ∑ i, ∑ j, shape i j v * shape j i v = 2 * width v^2 := by
  have hs (i j : Idx) : shape j i v = shape i j v := rank_symmetric v _ _ _ _
  have h (i j : Idx) : shape i j v * shape j i v = shape i j v * shape i j v :=
    congrArg (_ * ·) (hs i j)
  simp only [h]
  simp only [shape,rank_pair]
  ring

lemma shape_action (i : Idx) : ∑ j, shape i j v * axis v j = width v * axis v i := by
  unfold shape
  rw [rank_action]
  ring

end Divergent

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
