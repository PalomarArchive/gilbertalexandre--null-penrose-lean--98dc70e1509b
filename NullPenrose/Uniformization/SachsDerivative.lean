module

public import NullPenrose.Uniformization.SachsMetric

/-!
# Differentiation of the Bondi–Sachs metric

The direction vectors in the lower Christoffel symbol are held
constant while the base point is differentiated. In particular,
differentiating a horizontal component against a frozen null normal
at the base point leaves precisely the derivative of the shift.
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


def line (z a : Event) (t : ℝ) := z + t • a

lemma line_zero (z a : Event) : line z a 0 = z := by simp [line]

lemma line_deriv (z a : Event) : HasDerivAt (line z a) a 0 :=
  (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add z).congr_deriv (one_smul ℝ _)

lemma line_fst (z a : Event) : HasDerivAt (fun t => (line z a t).1) a.1 0 :=
  (line_deriv z a).fst

lemma Field.line_deriv (f : Field) (z a : Event) :
    HasDerivAt (fun t => f.val (line z a t)) (f.d z a) 0 :=
  (f.smooth.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (Sachs.line_deriv z a) (line_zero z a).symm

namespace Metric

variable (M : Metric) {z : Event} (hr : z.1 ≠ 0)

include hr

lemma dg_deriv (a b c : Event) :
    HasDerivAt (fun t => M.g (line z a t) b c) (M.dg z a b c) 0 :=
  ((M.g_smooth z b c hr).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_deriv z a) (line_zero z a).symm

lemma dg_ell (a b : Event) : M.dg z a ell b = -(M.Q.d z a) * b.2.1 := by
  apply (M.dg_deriv hr a ell b).unique
  simp only [g_ell]
  exact (M.Q.line_deriv z a).neg.mul_const _

lemma dg_ell' (a b : Event) : M.dg z a b ell = -(M.Q.d z a) * b.2.1 := by
  apply (M.dg_deriv hr a b ell).unique
  simp only [g_ell']
  exact (M.Q.line_deriv z a).neg.mul_const _

lemma dg_angular (a : Event) (i j : Idx) :
    M.dg z a (angular (basis i)) (angular (basis j)) =
      2 * z.1 * a.1 * (M.h i j).val z + z.1 ^ 2 * (M.h i j).d z a := by
  apply (M.dg_deriv hr a _ _).unique
  simp only [g_angular,hForm_unit]
  refine ((((line_fst z a).pow 2)).mul ((M.h i j).line_deriv z a)).congr_deriv ?_
  simp [line_zero]

lemma dg_angular_N (a : Event) (v : V3) :
    M.dg z a (angular v) (M.N z) =
      -(z.1 ^ 2) * ∑ i, ∑ j, (M.h i j).val z * v i * (M.U j).d z a := by
  have h (y : Event) : M.g y (angular v) (M.N z) = y.1 ^ 2 *
      ∑ i, ∑ j, (M.h i j).val y * v i * ((M.U j).val z - (M.U j).val y) := by
    simp [g,angular,N,hForm,screenPart,shift]
  apply (M.dg_deriv hr a _ _).unique
  simp only [h]
  have hd (i j : Idx) : HasDerivAt (fun t => (M.h i j).val (line z a t) * v i *
      ((M.U j).val z - (M.U j).val (line z a t)))
      (-((M.h i j).val z * v i * (M.U j).d z a)) 0 := by
    refine ((((M.h i j).line_deriv z a).mul_const (v i)).mul
      (((M.U j).line_deriv z a).const_sub ((M.U j).val z))).congr_deriv ?_
    simp [line_zero]
  refine (((line_fst z a).pow 2).mul
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd i j)).congr_deriv ?_
  simp [line_zero,Finset.sum_neg_distrib]

lemma dg_N_angular (a : Event) (v : V3) :
    M.dg z a (M.N z) (angular v) =
      -(z.1 ^ 2) * ∑ i, ∑ j, (M.h i j).val z * (M.U i).d z a * v j := by
  have h (y : Event) : M.g y (M.N z) (angular v) = y.1 ^ 2 *
      ∑ i, ∑ j, (M.h i j).val y * ((M.U i).val z - (M.U i).val y) * v j := by
    simp [g,angular,N,hForm,screenPart,shift]
  apply (M.dg_deriv hr a _ _).unique
  simp only [h]
  have hd (i j : Idx) : HasDerivAt (fun t => (M.h i j).val (line z a t) *
      ((M.U i).val z - (M.U i).val (line z a t)) * v j)
      (-((M.h i j).val z * (M.U i).d z a * v j)) 0 := by
    refine ((((M.h i j).line_deriv z a).mul
      (((M.U i).line_deriv z a).const_sub ((M.U i).val z))).mul_const (v j)).congr_deriv ?_
    simp [line_zero]
  refine (((line_fst z a).pow 2).mul
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd i j)).congr_deriv ?_
  simp [line_zero,Finset.sum_neg_distrib]

lemma dg_add (a b c d : Event) :
    M.dg z a (b+c) d = M.dg z a b d + M.dg z a c d := by
  apply (M.dg_deriv hr a _ _).unique
  simp only [g_add]
  exact (M.dg_deriv hr a b d).add (M.dg_deriv hr a c d)

lemma dg_add' (a b c d : Event) :
    M.dg z a b (c+d) = M.dg z a b c + M.dg z a b d := by
  apply (M.dg_deriv hr a _ _).unique
  simp only [g_add']
  exact (M.dg_deriv hr a b c).add (M.dg_deriv hr a b d)

lemma dg_smul (a b c : Event) (d : ℝ) :
    M.dg z a (d • b) c = d * M.dg z a b c := by
  apply (M.dg_deriv hr a _ _).unique
  simp only [g_smul]
  exact (M.dg_deriv hr a b c).const_mul _

lemma dg_smul' (a b c : Event) (d : ℝ) :
    M.dg z a b (d • c) = d * M.dg z a b c := by
  apply (M.dg_deriv hr a _ _).unique
  simp only [g_smul']
  exact (M.dg_deriv hr a b c).const_mul _

lemma K_add_left (a b c d : Event) :
    M.K z (a+b) c d = M.K z a c d + M.K z b c d := by
  simp only [K,M.dg_add hr]
  simp only [dg,map_add]
  ring

lemma K_add_middle (a b c d : Event) :
    M.K z a (b+c) d = M.K z a b d + M.K z a c d := by
  simp only [K,M.dg_add hr,M.dg_add' hr]
  simp only [dg,map_add]
  ring

lemma K_add_right (a b c d : Event) :
    M.K z a b (c+d) = M.K z a b c + M.K z a b d := by
  simp only [K,M.dg_add' hr]
  simp only [dg,map_add]
  ring

lemma K_smul_left (a b c : Event) (d : ℝ) :
    M.K z (d • a) b c = d * M.K z a b c := by
  simp only [K,M.dg_smul hr]
  simp only [dg,map_smul,smul_eq_mul]
  ring

lemma K_smul_middle (a b c : Event) (d : ℝ) :
    M.K z a (d • b) c = d * M.K z a b c := by
  simp only [K,M.dg_smul hr,M.dg_smul' hr]
  simp only [dg,map_smul,smul_eq_mul]
  ring

lemma K_smul_right (a b c : Event) (d : ℝ) :
    M.K z a b (d • c) = d * M.K z a b c := by
  simp only [K,M.dg_smul' hr]
  simp only [dg,map_smul,smul_eq_mul]
  ring

lemma K_ellell (b : Event) : M.K z ell ell b = -(M.Q.d z ell) * b.2.1 := by
  rw [K,M.dg_ell hr,M.dg_ell hr]
  simp [ell]

lemma K_w (v : V3) : M.K z (angular v) ell (M.N z) =
    (-M.Q.d z (angular v) -
      z.1 ^ 2 * ∑ i, ∑ j, (M.h i j).val z * v i * (M.U j).d z ell) / 2 := by
  rw [K,M.dg_ell hr,M.dg_angular_N hr,M.dg_ell' hr]
  simp [N,angular,sub_eq_add_neg]

lemma K_horizontal (i j : Idx) :
    M.K z (angular (basis i)) (angular (basis j)) (M.N z) =
      -(z.1 ^ 2)/2 * ((∑ l, (M.h j l).val z * (M.U l).d z (angular (basis i))) +
        (∑ l, (M.h i l).val z * (M.U l).d z (angular (basis j))) +
        (M.h i j).d z (M.N z)) - z.1 * (M.N z).1 * (M.h i j).val z := by
  rw [K,M.dg_angular_N hr,M.dg_angular_N hr,M.dg_angular hr]
  have hf (i : Idx) (a : Event) :
      (∑ k, ∑ l, (M.h k l).val z * basis i k * (M.U l).d z a) =
        ∑ l, (M.h i l).val z * (M.U l).d z a := by
    rw [Finset.sum_comm]
    simp [basis,Pi.single_apply,mul_ite,ite_mul]
  rw [hf,hf]
  ring

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
