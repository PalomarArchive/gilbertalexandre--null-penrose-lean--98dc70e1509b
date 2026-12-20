module

public import NullPenrose.Uniformization.SobolevGradient

/-!
# Strong and weak angular derivatives

The pointwise operator differentiates an ordinary ambient function
along one projected coordinate vector. Its three components agree
almost everywhere with the Sobolev gradient of any classical trace.
The integration by parts formula below allows first-order ambient
tests, even when only the other factor is given by a graph element.
-/

@[expose] public section

set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon Bondi
open CK GeometricPullback

variable {p : Index} {F G : V3 → ℝ}

/-- Ambient derivative along the projection of a coordinate vector. -/
def tangentD (k : Fin 3) (F : V3 → ℝ) (v : V3) : ℝ :=
  fderiv ℝ F v (project v (basis k))

lemma tangentD_cont {n : WithTop ℕ∞} (i : Fin 3) (hF : ContDiff ℝ (n+1) F) :
    ContDiff ℝ n (tangentD i F) := by
  have h : ContDiff ℝ n (fun v => project v (basis i)) := by
    simp only [project_apply, basis, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    fun_prop
  exact (hF.fderiv_right le_rfl).clm_apply h

lemma tangentD_mul (k : Fin 3) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (v : V3) :
    tangentD k (F * G) v = tangentD k F v * G v + F v * tangentD k G v := by
  unfold tangentD
  rw [((hF.differentiable one_ne_zero v).hasFDerivAt.mul
    (hG.differentiable one_ne_zero v).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma resolve_axis (x : Sph) (k : Fin 3) :
    ∑ j, entry k j (pt x) • axis j (pt x) = project (pt x) (basis k) := by
  have hid := congrArg ofLpL (sum_inner_Om x (EuclideanSpace.single k (1:ℝ)))
  simp only [norm_sph, one_pow, one_smul, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
    map_sum, map_sub, map_smul] at hid
  rw [project_apply, show pt x ⬝ᵥ basis k = pt x k by simp [basis, dotProduct, Pi.single_apply, mul_ite]]
  exact hid

lemma tangentD_eq (k : Fin 3) (F : V3 → ℝ) (x : Sph) :
    tangentD k F (pt x) = ∑ j, entry k j (pt x) * rotD j F (pt x) := by
  rw [tangentD, ← resolve_axis, map_sum]
  simp only [map_smul, smul_eq_mul, rotD]

lemma grad_coord (f : W1 p) (k : Fin 3) :
    ∀ᵐ x ∂skyMeasure, grad p f x k = ∑ j, entry k j (pt x) * f.D j x := by
  filter_upwards [grad_ae f] with x hx
  rw [hx]
  change (EuclideanSpace.proj k : Fit.E3 →L[ℝ] ℝ) (∑ i, f.D i x • Om i x) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

lemma grad_strong (f : W1 p) (k : Fin 3) (hF : ContDiff ℝ 1 F)
    (hf : ∀ x, f x = F (pt x)) :
    ∀ᵐ x ∂skyMeasure, grad p f x k = tangentD k F (pt x) := by
  have he : f.sf = trace F hF.continuous := ContinuousMap.ext hf
  have h := f.graph
  rw [he] at h
  have hd := h.classical hF
  filter_upwards [grad_coord f k, ae_all_iff.mpr (fun j =>
    includeC_ae p (angular hF j))] with x hx h'
  rw [hx, hd, tangentD_eq]
  simp only [gradient, h', angular_apply]

lemma pair_apply (u : Space p ℝ) (v : SF) :
    pair p u v = ∫ x, v x * u x ∂skyMeasure := by
  rw [pair, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) skyMeasure v] with x h
  rw [h, Real.inner_apply]
  rfl

lemma derivative_weight (k : Fin 3) (hF : ContDiff ℝ 1 F) (x : Sph) :
    ∑ j, rotD j (entry k j * F) (pt x) =
      tangentD k F (pt x) - 2 * pt x k * F (pt x) := by
  have h (j : Fin 3) := rotD_mul j ((entry k j).contDiff (n := 1)) hF (pt x)
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, ← tangentD_eq]
  have he : ∑ j, rotD j (entry k j) (pt x) = -2 * pt x k := axis_laplacian x k
  rw [he]
  ring

lemma grad_weight_integrable (f : W1 p) (k : Fin 3) (hF : Continuous F) :
    Integrable (fun x => F (pt x) * grad p f x k) skyMeasure := by
  have h : Integrable (fun x => grad p f x k) skyMeasure :=
    (EuclideanSpace.proj k : Fit.E3 →L[ℝ] ℝ).integrable_comp (form_integrable _)
  exact h.bdd_mul (hF.comp continuous_pt).aestronglyMeasurable
    (.of_forall fun x => (trace F hF).norm_coe_le_norm x)

theorem grad_weight (f : W1 p) (k : Fin 3) (hF : ContDiff ℝ 1 F) :
    (∫ x, F (pt x) * grad p f x k ∂skyMeasure) =
      -(∫ x, f x * (tangentD k F (pt x) - 2 * pt x k * F (pt x)) ∂skyMeasure) := by
  let H (j : Fin 3) := (⇑(entry k j)) * F
  have hH (j : Fin 3) : ContDiff ℝ 1 (H j) := (entry k j).contDiff.mul hF
  have hs (j : Fin 3) : Integrable (fun x => H j (pt x) * f.D j x) skyMeasure := by
    have h : Integrable (fun x => f.D j x) skyMeasure :=
      (Lp.memLp (toTwo p (f.D j))).integrable (by norm_num)
    exact h.bdd_mul ((hH j).continuous.comp continuous_pt).aestronglyMeasurable
      (.of_forall fun x => (trace (H j) (hH j).continuous).norm_coe_le_norm x)
  have ht (j : Fin 3) :
      Integrable (fun x => f x * rotD j (H j) (pt x)) skyMeasure :=
    integrable_of_cont (f.sf.continuous.mul (angular (hH j) j).continuous)
  have he (j : Fin 3) : (∫ x, H j (pt x) * f.D j x ∂skyMeasure) =
      -(∫ x, f x * rotD j (H j) (pt x) ∂skyMeasure) := by
    have h := f.graph.weak j (hH j)
    rw [pair_apply, pair_includeC] at h
    exact h
  have hv : (fun x => F (pt x) * grad p f x k) =ᵐ[skyMeasure]
      fun x => ∑ j, H j (pt x) * f.D j x := by
    filter_upwards [grad_coord f k] with x hx
    rw [hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [H, Pi.mul_apply]; ring
  rw [integral_congr_ae hv, integral_finsetSum _ (fun j _ => hs j)]
  simp only [he, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun j _ => ht j)]
  congr 1
  exact integral_congr_ae (.of_forall fun x => by
    simp only [← Finset.mul_sum, H, derivative_weight k hF])

/-- Round divergence in ambient coordinates. -/
def roundDiv (X : Fin 3 → V3 → ℝ) (x : Sph) : ℝ :=
  ∑ k, tangentD k (X k) (pt x)

lemma roundDiv_cont {X : Fin 3 → V3 → ℝ} (hX : ∀ k, ContDiff ℝ 1 (X k)) :
    Continuous (roundDiv X) := by
  exact continuous_finsetSum _ fun k _ =>
    ((tangentD_cont (n := 0) k (by simpa using hX k)).continuous).comp continuous_pt

theorem grad_divergence (f : W1 p) {X : Fin 3 → V3 → ℝ} (hX : ∀ k, ContDiff ℝ 1 (X k))
    (ht : ∀ x : Sph, ∑ k, pt x k * X k (pt x) = 0) :
    (∫ x, f x * roundDiv X x ∂skyMeasure) =
      -(∫ x, ∑ k, grad p f x k * X k (pt x) ∂skyMeasure) := by
  have hi (k : Fin 3) :
      Integrable (fun x => f x * (tangentD k (X k) (pt x) - 2 * pt x k * X k (pt x)))
        skyMeasure := by
    have h : Continuous (tangentD k (X k)) :=
      (tangentD_cont (n := 0) k (by simpa using hX k)).continuous
    exact integrable_of_cont (f.sf.continuous.mul ((h.comp continuous_pt).sub
      ((continuous_const.mul (continuous_apply k |>.comp continuous_pt)).mul
        ((hX k).continuous.comp continuous_pt))))
  have hh (k : Fin 3) :
      (∫ x, X k (pt x) * grad p f x k ∂skyMeasure) =
        -(∫ x, f x * (tangentD k (X k) (pt x) - 2 * pt x k * X k (pt x)) ∂skyMeasure) :=
    grad_weight f k (hX k)
  simp_rw [mul_comm (grad p f _ _) (X _ _)]
  rw [integral_finsetSum _ (fun k _ => grad_weight_integrable f k (hX k).continuous)]
  simp only [hh, Finset.sum_neg_distrib, neg_neg]
  rw [← integral_finsetSum _ (fun k _ => hi k)]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc (2:ℝ), ht, mul_zero, sub_zero,
      roundDiv])

/-- The same calculus on the underlying scalar algebra used by the
angular metric. -/
abbrev ScalarAt (p : Index) := @Scalar (alpha p) (scale p)

def asGraph (f : ScalarAt p) : W1 p := @Scalar.toBase (alpha p) (scale p) f

abbrev values (f : ScalarAt p) : SF := @Scalar.sf (alpha p) (scale p) f

lemma asGraph_sf (f : ScalarAt p) : (asGraph f).sf = values f := by
  let s := scale p
  exact Scalar.embed_base f

abbrev weakGrad (p : Index) : ScalarAt p →L[ℝ] OneForm :=
  @Bondi.Gradient.op (alpha p) (scale p) (bondiGradient p)

lemma gradient_ae (f : ScalarAt p) (k : Fin 3) (hF : ContDiff ℝ 1 F)
    (hf : ∀ x, values f x = F (pt x)) :
    ∀ᵐ x ∂skyMeasure, weakGrad p f x k = tangentD k F (pt x) := by
  have h : ∀ x, asGraph f x = F (pt x) := fun x => by rw [asGraph_sf, hf]
  exact grad_strong (asGraph f) k hF h

theorem divergence_parts (f : ScalarAt p) {X : Fin 3 → V3 → ℝ}
    (hX : ∀ k, ContDiff ℝ 1 (X k)) (ht : ∀ x : Sph, ∑ k, pt x k * X k (pt x) = 0) :
    (∫ x, values f x * roundDiv X x ∂skyMeasure) =
      -(∫ x, ∑ k, weakGrad p f x k * X k (pt x) ∂skyMeasure) := by
  have h := grad_divergence (asGraph f) hX ht
  rw [asGraph_sf] at h
  exact h

end

end NullPenrose.Uniformization.Sobolev
