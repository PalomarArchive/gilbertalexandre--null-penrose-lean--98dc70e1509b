module

public import NullPenrose.Uniformization.SobolevScale
public import NullPenrose.Uniformization.BondiGradient

/-!
# The weak gradient for the Bondi angular tests

Combine the three weak rotational derivatives with their generating
vector fields. This gives a tangential vector in the sky Hilbert
space. Projecting its average onto one axis and integrating each
rotation by parts gives the degree-one eigenvalue two.
-/

@[expose] public section

set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon Bondi
open scoped ENNReal

def omegaField (i : Fin 3) : Fld := ⟨fun x => Om i x,
  (Om i).continuous.comp continuous_subtype_val⟩

def combine (i : Fin 3) : Hilbert →L[ℝ] OneForm :=
  ((ContinuousLinearMap.lsmul ℝ ℝ (E := Fit.E3)).flip.holderL skyMeasure ∞ 2 2)
    (ContinuousMap.toLp ∞ skyMeasure ℝ (omegaField i))

lemma combine_ae (i : Fin 3) (u : Hilbert) :
    (combine i u : Sph → Fit.E3) =ᵐ[skyMeasure] fun x => u x • Om i x := by
  have h : (ContinuousMap.toLp ∞ skyMeasure ℝ (omegaField i) : Sph → Fit.E3)
      =ᵐ[skyMeasure] omegaField i := ContinuousMap.coeFn_toLp skyMeasure _
  unfold combine
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ (E := Fit.E3)).flip.coeFn_holder (r := 2)
    (ContinuousMap.toLp ∞ skyMeasure ℝ (omegaField i)) u, h] with x hx h'
  rw [hx, h']
  rfl

variable {p : Index}

/-- Reconstruction by the rotation generators. -/
def grad (p : Index) : W1 p →L[ℝ] OneForm :=
  ∑ i : Fin 3, (combine i).comp ((toTwo p).comp
    ((ContinuousLinearMap.proj i).comp W1.derivative))

lemma grad_apply (f : W1 p) : grad p f = ∑ i, combine i (toTwo p (f.D i)) := by
  simp only [grad, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

lemma grad_ae (f : W1 p) :
    ∀ᵐ x ∂skyMeasure, grad p f x = ∑ i, f.D i x • Om i x := by
  rw [grad_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => combine i (toTwo p (f.D i))),
    ae_all_iff.mpr (fun i => combine_ae i (toTwo p (f.D i)))] with x hx h
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i

lemma grad_tangent (f : W1 p) : Tangent (grad p f) := by
  filter_upwards [grad_ae f] with x hx
  rw [hx, inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : inner ℝ (Om i x) (x:Fit.E3) = 0 := by
    rw [← dotE_eq_inner]
    exact axis_perp i (pt x)
  rw [real_inner_smul_right, real_inner_comm, h, mul_zero]

lemma grad_one (p : Index) : grad p 1 = 0 := by
  simp [grad_apply]

lemma product_ae (f g : W1 p) (i : Fin 3) :
    ∀ᵐ x ∂skyMeasure, (f*g).D i x = f x * g.D i x + g x * f.D i x := by
  rw [W1.D_mul, productD]
  filter_upwards [Lp.coeFn_add (left p f.sf (g.D i)) (left p g.sf (f.D i)),
    left_ae p f.sf (g.D i), left_ae p g.sf (f.D i)] with x hx hf hg
  rw [hx, Pi.add_apply, hf, hg]

lemma grad_product (f g : W1 p) :
    ∀ᵐ x ∂skyMeasure, grad p (f*g) x = f x • grad p g x + g x • grad p f x := by
  filter_upwards [grad_ae (f*g), grad_ae f, grad_ae g, ae_all_iff.mpr (product_ae f g)]
    with x h hf hg hx
  simp only [h, hf, hg, hx, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

lemma grad_direction (f : W1 p) (i : Fin 3) (hf : ∀ x, f x = pt x i) :
    ∀ᵐ x ∂skyMeasure, grad p f x = coordGradient x i := by
  have he : f.sf = trace (CK.coord i) (CK.coord i).continuous := ContinuousMap.ext hf
  have h := f.graph
  rw [he] at h
  have hd := h.classical (CK.coord i).contDiff
  filter_upwards [grad_ae f, ae_all_iff.mpr (fun j =>
    includeC_ae p (angular ((CK.coord i).contDiff (n := 1)) j))] with x hx h'
  rw [hx, hd]
  simp only [gradient]
  have hid := sum_inner_Om x (EuclideanSpace.single i (1:ℝ))
  simp only [norm_sph, one_pow, one_smul, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul] at hid
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hid
  rw [h' j, angular_apply, rotD, (CK.coord i).fderiv]
  rfl

def entry (i j : Fin 3) : V3 →L[ℝ] ℝ := (CK.coord i).comp (axis j)

lemma mean_combine (u : Space p ℝ) (i j : Fin 3) :
    Bondi.P (combine j (toTwo p u)) i = pair p u (trace (entry i j) (entry i j).continuous) := by
  rw [P_coord, pair, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [combine_ae j (toTwo p u), ContinuousMap.coeFn_toLp
    (p := 2) (𝕜 := ℝ) skyMeasure (trace (entry i j) (entry i j).continuous)] with x hx h
  rw [hx, h, Real.inner_apply, mul_comm]
  rfl

lemma axis_laplacian (x : Sph) (i : Fin 3) :
    ∑ j, angular ((entry i j).contDiff (n := 1)) j x = -2 * (x:Fit.E3) i := by
  simp only [angular_apply, rotD, ContinuousLinearMap.fderiv]
  change (∑ j, WithLp.ofLp (Om j (Om j x)) i) = -2 * WithLp.ofLp (x:Fit.E3) i
  simp only [Fin.sum_univ_three, ofLp_Om0, ofLp_Om1, ofLp_Om2]
  fin_cases i <;> simp <;> ring

lemma grad_parts (f : W1 p) (i : Fin 3) :
    (∫ x, grad p f x i ∂skyMeasure) = ∫ x : Sph, 2 * (x:Fit.E3) i * f x ∂skyMeasure := by
  let u (j : Fin 3) := angular ((entry i j).contDiff (n := 1)) j
  have hu (j : Fin 3) : Integrable (fun x => f x * u j x) skyMeasure :=
    integrable_of_cont (f.sf.continuous.mul (u j).continuous)
  have he (j : Fin 3) : Bondi.P (combine j (toTwo p (f.D j))) i =
      -(∫ x, f x * u j x ∂skyMeasure) := by
    rw [mean_combine, f.graph.weak j ((entry i j).contDiff (n := 1)), pair_includeC]
  rw [← P_coord, grad_apply, map_sum]
  change (EuclideanSpace.proj i : Fit.E3 →L[ℝ] ℝ) (∑ j, Bondi.P (combine j (toTwo p (f.D j)))) = _
  rw [map_sum]
  change (∑ j, Bondi.P (combine j (toTwo p (f.D j))) i) = _
  simp only [he, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun j _ => hu j), ← integral_neg]
  apply integral_congr_ae
  exact .of_forall fun x => by
    change -(∑ j, f x * u j x) = 2 * (x:Fit.E3) i * f x
    rw [← Finset.mul_sum, show ∑ j, u j x = _ from axis_laplacian x i]
    ring

/-- The Sobolev scale supplies the weak-gradient structure without
any additional differential assumptions on its elements. -/
def bondiGradient (p : Index) : @Bondi.Gradient (alpha p) (scale p) := by
  let s := scale p
  let L : Scalar →L[ℝ] W1 p := Scalar.iso.toContinuousLinearEquiv.toContinuousLinearMap
  have he (f : Scalar) : (L f).sf = f.sf := Scalar.embed_base f
  refine ⟨(grad p).comp L, fun f => grad_tangent (L f), ?_, ?_, ?_, ?_⟩
  · have h : L 1 = 1 := map_one Scalar.toBase
    rw [ContinuousLinearMap.comp_apply, h, grad_one]
  · intro i
    exact grad_direction (L (Sky.direction i)) i fun x => by rw [he]; rfl
  · intro f g
    have h : L (f*g) = L f * L g := map_mul Scalar.toBase f g
    simp only [ContinuousLinearMap.comp_apply, h]
    simpa only [he] using grad_product (L f) (L g)
  · intro f i
    rw [ContinuousLinearMap.comp_apply]
    simpa only [he] using grad_parts (L f) i

end

end NullPenrose.Uniformization.Sobolev