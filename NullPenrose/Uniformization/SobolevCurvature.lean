module

public import NullPenrose.Uniformization.SobolevDrift

/-!
# The weak curvature functional from a classical metric

We contract the round Ricci tensor and the three terms in the Ricci
difference, convert the differentiated connection to a divergence
and test it against a Sobolev function. This gives the integrated
identity used for the full dual norm and the translation moments.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Ambient

noncomputable section

open MeasureTheory Filter Topology
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Sobolev

variable {α : Exponent} [S : FunctionScale α]
variable {D : Gradient} {A T : M} {H : Two}

/-- Quadratic contraction after the derivative falls on the inverse. -/
def quadratic (H : Two) (x : Sph) : ℝ :=
  ∑ l, ∑ i, ∑ j,
    (inverse H i j (pt x) * ricciSquare (gamma H) l i j (pt x) -
      deriv (adj H) l i j (pt x) * gamma H l i j (pt x) +
      deriv (adj H) j i j (pt x) * gamma H l i l (pt x))

lemma quadratic_eq (hD : ClassicalGradient D) (h : Extends 2 T H) :
    ∀ᵐ x ∂skyMeasure, D.quadratic T x = quadratic H x := by
  filter_upwards [h.at_one.gamma_eq hD, h.adjugate.at_one.deriv_eq hD] with x hc hd
  simp only [Gradient.quadratic, Gradient.ricciProduct, quadratic, ricciSquare,
    h.inverse_eq, hc, hd]

lemma inverse_round (h : Extends 2 T H) (ht : Covariant T) (x : Sph) :
    ∑ i, ∑ j, inverse H i j (pt x) * sphere i j (pt x) = 2 + Sky.tr (cofactor T) x := by
  have he (i : Idx) :
      ∑ j, inverse H i j (pt x) * sphere i j (pt x) =
        1 + cofactor T (i,i) x - pt x i * pt x i := by
    have hi : ∑ j, pt x j * inverse H i j (pt x) = pt x i := by
      simp_rw [inverse_symmetric ht h x i]
      exact h.inverse_normal ht x i
    have h₁ (j : Idx) : inverse H i j (pt x) * (pt x i * pt x j) =
        pt x i * (pt x j * inverse H i j (pt x)) := by ring
    simp only [sphere, mul_sub, h₁, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, hi]
    rw [h.inverse_eq, inverseEntry, ite_eq_left rfl]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show ∑ i, pt x i * pt x i = 1 from pt_dot_self x]
  simp only [Sky.tr, Fin.sum_univ_three, Scalar.add_apply]
  ring

lemma cyclic_sum (f : Idx → Idx → Idx → ℝ) :
    (∑ i, ∑ j, ∑ l, f l i j) = ∑ l, ∑ i, ∑ j, f l i j := by
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma gauss_eq (hD : ClassicalGradient D) (h : Extends 2 T H) (ht : Covariant T) (x : Sph) :
    2 * (gauss H x - 1) = Sky.tr (cofactor T) x + quadratic H x + roundDiv (drift H) x := by
  let B (l i j : Idx) := inverse H i j (pt x) *
    (deriv3 (gamma H) l l i j (pt x) - deriv3 (gamma H) j l i l (pt x) +
      ricciSquare (gamma H) l i j (pt x))
  have he : ∑ i, ∑ j, inverse H i j (pt x) * ricci H i j (pt x) =
      (2 + Sky.tr (cofactor T) x) + ∑ l, ∑ i, ∑ j, B l i j := by
    have h₁ (i j : Idx) : inverse H i j (pt x) * ricci H i j (pt x) =
        inverse H i j (pt x) * sphere i j (pt x) + ∑ l, B l i j := by
      rw [ricci, mul_add, Finset.mul_sum]
    simp only [h₁, Finset.sum_add_distrib, inverse_round h ht, cyclic_sum B]
  have hq : quadratic H x + roundDiv (drift H) x = ∑ l, ∑ i, ∑ j, B l i j := by
    rw [quadratic, drift_covariant hD h ht, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold coupled B
    ring
  rw [gauss, he]
  linarith

lemma quadratic_cont (h : Extends 2 T H) : Continuous (quadratic H) := by
  have hc (l i j : Idx) : Continuous (fun x => gamma H l i j (pt x)) :=
    (h.gamma_cont l i j).continuous.comp continuous_pt
  have hd (l i j : Idx) : Continuous (fun x => deriv (adj H) l i j (pt x)) :=
    (h.adjugate.deriv_cont l i j).continuous.comp continuous_pt
  have hp (l i j : Idx) : Continuous (fun x => ricciSquare (gamma H) l i j (pt x)) :=
    continuous_finsetSum _ fun m _ => ((hc l l m).mul (hc m i j)).sub ((hc l j m).mul (hc m i l))
  refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_
  exact ((((h.inverse_cont i j).continuous.comp continuous_pt).mul (hp l i j)).sub
    ((hd l i j).mul (hc l i j))).add ((hd j i j).mul (hc l i l))

lemma gauss_cont (hD : ClassicalGradient D) (h : Extends 2 T H) (ht : Covariant T) :
    Continuous (gauss H) := by
  have he : gauss H = fun x => 1 + (Sky.tr (cofactor T) x +
      quadratic H x + roundDiv (drift H) x) / 2 := by
    funext x
    linarith [gauss_eq hD h ht x]
  rw [he]
  exact continuous_const.add ((((Sky.tr (cofactor T)).sf.continuous.add (quadratic_cont h)).add
    (roundDiv_cont h.drift_cont)).div_const _)

lemma gauss_defect_integrable (hD : ClassicalGradient D) (h : Extends 2 T H) (ht : Covariant T) :
    Integrable (fun x => gauss H x - 1) skyMeasure :=
  integrable_of_cont ((gauss_cont hD h ht).sub continuous_const)

/-- Integration by parts in the cofactor formula. The separate
inverse identity uses the unit-area condition. -/
theorem weak_curvature_formula (hD : ClassicalGradient D) (ha : Covariant A)
    (h : Extends 2 (A-round) H) :
    WeakCurvature D A (density (gauss_defect_integrable hD h (perturbation ha))) := by
  intro f
  let T := A-round
  let b (x : Sph) := f x * (Sky.tr (cofactor T) x + quadratic H x)
  have hb : Integrable b skyMeasure := integrable_of_cont
    (f.sf.continuous.mul ((Sky.tr (cofactor T)).sf.continuous.add (quadratic_cont h)))
  have hd := tested_divergence hD f h.drift_cont (drift_normal hD h (perturbation ha))
  have he : (fun x => b x - ∑ k, D.op f x k * drift H k (pt x)) =ᵐ[skyMeasure]
      D.curvatureTest T f := by
    filter_upwards [quadratic_eq hD h, h.drift_eq hD] with x hq hx
    simp only [Gradient.curvatureTest, b, T, hq, hx]
  have hi : Integrable (fun x => f x * roundDiv (drift H) x) skyMeasure :=
    integrable_of_cont (f.sf.continuous.mul (roundDiv_cont h.drift_cont))
  refine ⟨(hb.sub hd.int).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_sub hb hd.int, hd.eq, sub_neg_eq_add,
    ← integral_add hb hi, density_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change b x + f x * roundDiv (drift H) x = 2 * (f x * (gauss H x - 1))
  unfold b T
  rw [mul_left_comm (2:ℝ), gauss_eq hD h (perturbation ha)]
  ring

end

end NullPenrose.Uniformization.Bondi.Ambient