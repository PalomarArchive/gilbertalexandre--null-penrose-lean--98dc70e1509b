module

public import NullPenrose.Uniformization.SobolevDrift

/-!
# Trace of the angular connection difference

The derivative of the area determinant is evaluated on the sphere.
Tangency removes the ambient normal contributions. The trace of the
Christoffel correction therefore vanishes, so divergence of a raised
connection one-form is the round divergence.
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
variable {D : Gradient} {A : M} {G : Two}

lemma tangentD_const_on_sphere {F : V3 → ℝ} {c : ℝ}
    (hF : ContDiff ℝ 1 F) (hc : ∀ x, F (pt x) = c) (x : Sph) (k : Idx) :
    tangentD k F (pt x) = 0 := by
  have he : F ∘ radial = fun _ => c := funext fun v => hc (pole v)
  have hr := (radial_smooth (v := pt x) (sph_ne_zero x)).differentiableAt one_ne_zero
  have hd := (hF.differentiable one_ne_zero _).hasFDerivAt.comp (pt x) hr.hasFDerivAt
  rw [he, fderiv_radial_pt, radial_pt] at hd
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_const c (pt x) (𝕜 := ℝ))) (basis k)

def det2 (G : Two) (v : V3) :=
  ∑ i, ∑ j, (G i i v * G j j v - G i j v * G i j v)

lemma det2_eq (h : Extends 2 A G) (ha : Covariant A) (hu : UnitArea A) (x : Sph) :
    det2 G (pt x) = 2 := by
  obtain ⟨u,v,hF⟩ := frame_at (pt_dot_self x)
  have hr : mixedDet A A x = 2 := by
    rw [mixedDet_frame ha ha hF]
    linarith only [hu x u v hF]
  have he (i j : Idx) : G i j (pt x) * G i j (pt x) = A (j,i) x * A (i,j) x := by
    rw [h.eq, entry_symm ha i j]
  simp only [det2, he]
  simp only [Finset.sum_sub_distrib, h.eq, ← Finset.mul_sum, ← Finset.sum_mul]
  simpa only [mixedDet, tensorComp, Sky.tr, Fin.sum_univ_three, Scalar.sub_apply,
    Scalar.mul_apply, Scalar.add_apply] using hr

def detTerm (G : Two) (i j : Idx) := G i i * G j j - G i j * G i j

lemma Extends.detTerm_cont (h : Extends 2 A G) (i j : Idx) :
    ContDiff ℝ 1 (detTerm G i j) :=
  ((h.at_one.smooth i i).mul (h.at_one.smooth j j)).sub
    ((h.at_one.smooth i j).mul (h.at_one.smooth i j))

lemma Extends.det_cont (h : Extends 2 A G) : ContDiff ℝ 1 (det2 G) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ => h.detTerm_cont i j

lemma detTerm_derivative (h : Extends 2 A G) (x : Sph) (k i j : Idx) :
    tangentD k (detTerm G i j) (pt x) =
      tangentD k (G i i) (pt x) * G j j (pt x) + G i i (pt x) * tangentD k (G j j) (pt x) -
        2 * (G i j (pt x) * tangentD k (G i j) (pt x)) := by
  rw [detTerm, tangentD_sub k (F := G i i * G j j) (G := G i j * G i j)
    ((h.at_one.smooth i i).mul (h.at_one.smooth j j))
    ((h.at_one.smooth i j).mul (h.at_one.smooth i j)),
    tangentD_mul k (h.at_one.smooth i i) (h.at_one.smooth j j),
    tangentD_mul k (h.at_one.smooth i j) (h.at_one.smooth i j)]
  ring

lemma area_derivative (h : Extends 2 A G) (ha : Covariant A) (hu : UnitArea A)
    (x : Sph) (k : Idx) :
    (∑ j, G j j (pt x)) * (∑ i, tangentD k (G i i) (pt x)) =
      ∑ i, ∑ j, G i j (pt x) * tangentD k (G i j) (pt x) := by
  have h₁ := tangentD_const_on_sphere h.det_cont (det2_eq h ha hu) x k
  have h₂ : tangentD k (det2 G) (pt x) =
      ∑ i, ∑ j, tangentD k (detTerm G i j) (pt x) := by
    change tangentD k (fun v => ∑ i, ∑ j, detTerm G i j v) (pt x) = _
    rw [tangentD_sum k (fun i v => ∑ j, detTerm G i j v)
      (fun i => ContDiff.sum fun j _ => h.detTerm_cont i j)]
    exact Finset.sum_congr rfl fun i _ => tangentD_sum k (detTerm G i) (h.detTerm_cont i) _
  rw [h₂] at h₁
  simp only [detTerm_derivative h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at h₁
  linarith

lemma Extends.normal (h : Extends 2 A G) (ha : Covariant A) (x : Sph) (j : Idx) :
    ∑ i, pt x i * G i j (pt x) = 0 := by
  simp only [h.eq]
  exact entry_tangent ha x j

lemma Extends.normal_last (h : Extends 2 A G) (ha : Covariant A) (x : Sph) (i : Idx) :
    ∑ j, pt x j * G i j (pt x) = 0 := by
  simp only [h.eq, entry_symm ha i]
  exact entry_tangent ha x i

lemma trace_deriv (h : Extends 2 A G) (ha : Covariant A) (x : Sph) (k : Idx) :
    ∑ i, deriv G k i i (pt x) = ∑ i, tangentD k (G i i) (pt x) := by
  simp only [deriv, Finset.sum_add_distrib, h.normal ha, h.normal_last ha, add_zero]

lemma contracted_deriv (h : Extends 2 A G) (ha : Covariant A) (x : Sph) (k : Idx) :
    ∑ i, ∑ j, G i j (pt x) * deriv G k i j (pt x) =
      ∑ i, ∑ j, G i j (pt x) * tangentD k (G i j) (pt x) := by
  have he (i j : Idx) : G i j (pt x) * deriv G k i j (pt x) =
      G i j (pt x) * tangentD k (G i j) (pt x) +
        pt x i * G i j (pt x) * G k j (pt x) +
        pt x j * G i j (pt x) * G i k (pt x) := by unfold deriv; ring
  have h₁ : ∑ i, ∑ j, pt x i * G i j (pt x) * G k j (pt x) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h.normal ha, zero_mul, Finset.sum_const_zero]
  have h₂ : ∑ i, ∑ j, pt x j * G i j (pt x) * G i k (pt x) = 0 := by
    simp only [← Finset.sum_mul, h.normal_last ha, zero_mul, Finset.sum_const_zero]
  simp only [he, Finset.sum_add_distrib, h₁, h₂, add_zero]

lemma inverse_formula (h : Extends 2 A G) (x : Sph) (i j : Idx) :
    inverse (G-sphere) i j (pt x) =
      (∑ k, G k k (pt x)) * sphere i j (pt x) - G i j (pt x) + pt x i * pt x j := by
  rw [(h.sub extends_sphere).inverse_eq, inverseEntry_eq]
  simp only [cofactor, Scalar.sub_apply, Scalar.mul_apply, h.eq, round_entry, sphere, Sky.tr,
    Fin.sum_univ_three, Scalar.add_apply]

lemma contract_round (hD : ClassicalGradient D) (h : Extends 2 A G) (ha : Covariant A)
    (x : Sph) (k i : Idx) :
    ∑ j, sphere i j (pt x) * deriv G k i j (pt x) = deriv G k i i (pt x) := by
  simp only [sphere, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum,
    deriv_normal_last hD h ha, mul_zero, sub_zero]

lemma inverse_trace_deriv (hD : ClassicalGradient D) (h : Extends 2 A G) (ha : Covariant A)
    (hu : UnitArea A) (x : Sph) (k : Idx) :
    ∑ i, ∑ j, inverse (G-sphere) i j (pt x) * deriv G k i j (pt x) = 0 := by
  simp only [inverse_formula h, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, deriv_normal_last hD h ha, mul_zero,
    add_zero, contract_round hD h ha, trace_deriv h ha,
    contracted_deriv h ha, area_derivative h ha hu, sub_self]

theorem gamma_trace (hD : ClassicalGradient D) (h : Extends 2 A G) (ha : Covariant A)
    (hu : UnitArea A) (x : Sph) (i : Idx) :
    ∑ l, gamma (G-sphere) l i l (pt x) = 0 := by
  have hsym := inverse_symmetric (perturbation ha) (h.sub extends_sphere) x
  have he (l b : Idx) : inverse (G-sphere) l b (pt x) * lower (G-sphere) b i l (pt x) =
      (inverse (G-sphere) l b (pt x) * deriv G i l b (pt x) +
        inverse (G-sphere) l b (pt x) * deriv G l i b (pt x) -
        inverse (G-sphere) b l (pt x) * deriv G b i l (pt x)) / 2 := by
    rw [lower, deriv_sub_sphere h, deriv_sub_sphere h, deriv_sub_sphere h, hsym b l]
    ring
  simp only [gamma, he, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    inverse_trace_deriv hD h ha hu, zero_add]
  rw [Finset.sum_comm (f := fun l b => inverse (G-sphere) l b (pt x) * deriv G l i b (pt x)),
    sub_self, zero_div]

end

end NullPenrose.Uniformization.Bondi.Ambient