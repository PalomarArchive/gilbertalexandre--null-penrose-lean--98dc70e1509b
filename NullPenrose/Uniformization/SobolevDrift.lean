module

public import NullPenrose.Uniformization.SobolevLeviCivita

/-!
# Differentiating the contracted angular connection

We use the curvature of the round sphere and the connection difference.
The first derivatives of that difference contribute a divergence and
a contraction with the differentiated inverse. The projection terms
in this product rule cancel by tangency in each tensor slot. The resulting
identity supplies the divergence term in the weak curvature formula.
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

lemma tangentD_sum (k : Idx) (F : Idx → V3 → ℝ) (hf : ∀ i, ContDiff ℝ 1 (F i)) (v : V3) :
    tangentD k (fun z => ∑ i, F i z) v = ∑ i, tangentD k (F i) v := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((hf i).differentiable one_ne_zero v).hasFDerivAt)
  rw [tangentD, h.fderiv, sum_apply]
  rfl

lemma tangentD_sub (k : Idx) {F G : V3 → ℝ}
    (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 G) (v : V3) :
    tangentD k (F - G) v = tangentD k F v - tangentD k G v := by
  unfold tangentD
  rw [fderiv_sub ((hf.differentiable one_ne_zero) v) ((hg.differentiable one_ne_zero) v)]
  rfl

/-- The round derivative of a three-tensor. -/
def deriv3 (C : Three) (k l i j : Idx) (v : V3) : ℝ :=
  tangentD k (C l i j) v + v l * C k i j v + v i * C l k j v + v j * C l i k v

def ricciSquare (C : Three) (l i j : Idx) (v : V3) : ℝ :=
  ∑ m, (C l l m v * C m i j v - C l j m v * C m i l v)

/-- Ricci tensor with both indices lowered in the projected round frame. -/
def ricci (H : Two) (i j : Idx) (v : V3) : ℝ :=
  sphere i j v + ∑ l, (deriv3 (gamma H) l l i j v -
    deriv3 (gamma H) j l i l v + ricciSquare (gamma H) l i j v)

/-- Half the trace of the Ricci tensor against the inverse metric. -/
def gauss (H : Two) (x : Sph) : ℝ :=
  (∑ i, ∑ j, inverse H i j (pt x) * ricci H i j (pt x)) / 2

def drift (H : Two) (l : Idx) (v : V3) : ℝ :=
  ∑ i, ∑ j, (inverse H i j v * gamma H l i j v - inverse H i l v * gamma H j i j v)

lemma inverse_deriv (H : Two) (k i j : Idx) (v : V3) :
    tangentD k (inverse H i j) v = tangentD k (adj H i j) v := by
  have h : inverse H i j = (fun v => (if i = j then (1:ℝ) else 0) + adj H i j v) := rfl
  rw [h, tangentD, fderiv_const_add]
  rfl

lemma Extends.drift_cont (h : Extends 2 T H) (l : Idx) :
    ContDiff ℝ 1 (drift H l) := by
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact ((h.at_one.inverse_cont i j).mul (h.gamma_cont l i j)).sub
    ((h.at_one.inverse_cont i l).mul (h.gamma_cont j i j))

lemma Extends.drift_eq (h : Extends 2 T H) (hD : ClassicalGradient D) :
    ∀ᵐ x ∂skyMeasure, ∀ l, D.drift T x l = drift H l (pt x) := by
  filter_upwards [h.at_one.gamma_eq hD] with x hx
  intro l
  simp only [Gradient.drift, drift, hx, h.inverse_eq]

lemma drift_normal (hD : ClassicalGradient D) (h : Extends 2 T H) (ht : Covariant T)
    (x : Sph) : ∑ l, pt x l * drift H l (pt x) = 0 := by
  have hi (i : Idx) : ∑ l, pt x l * inverse H i l (pt x) = pt x i := by
    simp_rw [inverse_symmetric ht h x i]
    exact h.inverse_normal ht x i
  have he (i j l : Idx) :
      pt x l * (inverse H i j (pt x) * gamma H l i j (pt x) -
        inverse H i l (pt x) * gamma H j i j (pt x)) =
      inverse H i j (pt x) * (pt x l * gamma H l i j (pt x)) -
        pt x l * inverse H i l (pt x) * gamma H j i j (pt x) := by ring
  simp only [drift, Finset.mul_sum, he]
  rw [Finset.sum_comm]
  have h₁ (i : Idx) : ∑ l, ∑ j,
      (inverse H i j (pt x) * (pt x l * gamma H l i j (pt x)) -
        pt x l * inverse H i l (pt x) * gamma H j i j (pt x)) =
      ∑ j, -(pt x i * gamma H j i j (pt x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, gamma_normal_first hD h ht, mul_zero,
      ← Finset.sum_mul, hi, zero_sub]
  simp only [h₁]
  rw [Finset.sum_comm]
  simp only [Finset.sum_neg_distrib, gamma_normal_second hD h ht, neg_zero, Finset.sum_const_zero]

def driftTerm (H : Two) (l i j : Idx) :=
  inverse H i j * gamma H l i j - inverse H i l * gamma H j i j

lemma Extends.term_cont (h : Extends 2 T H) (l i j : Idx) :
    ContDiff ℝ 1 (driftTerm H l i j) :=
  ((h.at_one.inverse_cont i j).mul (h.gamma_cont l i j)).sub
    ((h.at_one.inverse_cont i l).mul (h.gamma_cont j i j))

lemma term_deriv (h : Extends 2 T H) (x : Sph) (l i j : Idx) :
    tangentD l (driftTerm H l i j) (pt x) =
      tangentD l (adj H i j) (pt x) * gamma H l i j (pt x) +
        inverse H i j (pt x) * tangentD l (gamma H l i j) (pt x) -
        (tangentD l (adj H i l) (pt x) * gamma H j i j (pt x) +
          inverse H i l (pt x) * tangentD l (gamma H j i j) (pt x)) := by
  rw [driftTerm, tangentD_sub l (F := inverse H i j * gamma H l i j)
      (G := inverse H i l * gamma H j i j) ((h.at_one.inverse_cont i j).mul (h.gamma_cont l i j))
      ((h.at_one.inverse_cont i l).mul (h.gamma_cont j i j)),
    tangentD_mul l (h.at_one.inverse_cont i j) (h.gamma_cont l i j),
    tangentD_mul l (h.at_one.inverse_cont i l) (h.gamma_cont j i j),
    inverse_deriv, inverse_deriv]

lemma drift_deriv (h : Extends 2 T H) (x : Sph) (l : Idx) :
    tangentD l (drift H l) (pt x) =
      ∑ i, ∑ j, tangentD l (driftTerm H l i j) (pt x) := by
  have he : drift H l = (fun v => ∑ i, ∑ j, driftTerm H l i j v) := rfl
  rw [he, tangentD_sum l (fun i v => ∑ j, driftTerm H l i j v)
    (fun i => ContDiff.sum fun j _ => h.term_cont l i j)]
  exact Finset.sum_congr rfl fun i _ => tangentD_sum l (driftTerm H l i) (h.term_cont l i) _

lemma swap_outside (f : Idx → Idx → Idx → ℝ) :
    (∑ l, ∑ i, ∑ j, f l i j) = ∑ l, ∑ i, ∑ j, f j i l := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Divergence prior to inserting the projection corrections. -/
def rawTerm (H : Two) (x : Sph) (l i j : Idx) :=
  tangentD l (adj H i j) (pt x) * gamma H l i j (pt x) +
    inverse H i j (pt x) * tangentD l (gamma H l i j) (pt x) -
    (tangentD j (adj H i j) (pt x) * gamma H l i l (pt x) +
      inverse H i j (pt x) * tangentD j (gamma H l i l) (pt x))

lemma drift_raw (h : Extends 2 T H) (x : Sph) :
    roundDiv (drift H) x = ∑ l, ∑ i, ∑ j, rawTerm H x l i j := by
  simp only [roundDiv, drift_deriv h, term_deriv h, rawTerm, Finset.sum_sub_distrib]
  congr 1
  exact swap_outside (fun l i j =>
    tangentD l (adj H i l) (pt x) * gamma H j i j (pt x) +
      inverse H i l (pt x) * tangentD l (gamma H j i j) (pt x))

/-- The same product with all three indices covariantly differentiated. -/
def coupled (H : Two) (x : Sph) (l i j : Idx) :=
  deriv (adj H) l i j (pt x) * gamma H l i j (pt x) +
    inverse H i j (pt x) * deriv3 (gamma H) l l i j (pt x) -
    (deriv (adj H) j i j (pt x) * gamma H l i l (pt x) +
      inverse H i j (pt x) * deriv3 (gamma H) j l i l (pt x))

def projectionError (H : Two) (x : Sph) (l i j : Idx) :=
  pt x i * gamma H l i j (pt x) * adj H l j (pt x) -
    pt x i * gamma H l i l (pt x) * adj H j j (pt x) +
    pt x j * gamma H l i j (pt x) * adj H i l (pt x) +
    (if i = j then pt x j * gamma H l i l (pt x) else 0) -
    pt x l * gamma H j i l (pt x) * inverse H i j (pt x)

lemma coupled_eq (hD : ClassicalGradient D) (h : Extends 2 T H) (ht : Covariant T)
    (x : Sph) (l i j : Idx) :
    coupled H x l i j = rawTerm H x l i j + projectionError H x l i j := by
  unfold coupled rawTerm projectionError deriv deriv3
  rw [gamma_symm hD h ht x l j l]
  unfold inverse
  split <;> ring

lemma projection_sum (hD : ClassicalGradient D) (h : Extends 2 T H) (ht : Covariant T)
    (x : Sph) : ∑ l, ∑ i, ∑ j, projectionError H x l i j = 0 := by
  have h₁ (l : Idx) :
      ∑ i, ∑ j, pt x i * gamma H l i j (pt x) * adj H l j (pt x) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, gamma_normal_second hD h ht, zero_mul, Finset.sum_const_zero]
  have h₂ (l : Idx) :
      ∑ i, ∑ j, pt x i * gamma H l i l (pt x) * adj H j j (pt x) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, gamma_normal_second hD h ht, zero_mul, Finset.sum_const_zero]
  have h₃ (l i : Idx) :
      ∑ j, pt x j * gamma H l i j (pt x) * adj H i l (pt x) = 0 := by
    rw [← Finset.sum_mul, gamma_normal_last hD h ht, zero_mul]
  have h₄ (l : Idx) : ∑ i, ∑ j, (if i = j then pt x j * gamma H l i l (pt x) else 0) = 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, gamma_normal_second hD h ht]
  have h₅ :
      ∑ l, ∑ i, ∑ j, pt x l * gamma H j i l (pt x) * inverse H i j (pt x) = 0 := by
    rw [swap_outside]
    simp only [← Finset.sum_mul, gamma_normal_last hD h ht, zero_mul, Finset.sum_const_zero]
  simp only [projectionError, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₂, h₃, h₄, h₅,
    Finset.sum_const_zero, add_zero, sub_zero]

theorem drift_covariant (hD : ClassicalGradient D) (h : Extends 2 T H) (ht : Covariant T)
    (x : Sph) : roundDiv (drift H) x = ∑ l, ∑ i, ∑ j, coupled H x l i j := by
  rw [drift_raw h]
  simp only [coupled_eq hD h ht, Finset.sum_add_distrib, projection_sum hD h ht, add_zero]

end

end NullPenrose.Uniformization.Bondi.Ambient