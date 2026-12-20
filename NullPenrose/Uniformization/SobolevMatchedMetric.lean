module

public import NullPenrose.Uniformization.SobolevMatchedChart

/-!
# Weak first variation of the matched metric

The metric coefficients and the tangency of the image frame are
differentiated in the Sobolev algebra. In particular the derivative
of the radial factor is calculated from the matching radius, even
when no smoothness of the normalized conformal exponent is assumed.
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


open Sobolev

abbrev SkyVector (p : Ex) := Idx → ScalarAt p

namespace SkyVector

variable {p : Ex}

def atSky (v : SkyVector p) (x : Sph) : V3 := fun i => values (v i) x

def diff (v : SkyVector p) (j : Idx) (x : Sph) : V3 :=
  fun i => weakGrad p (v i) x j

def product (v w : SkyVector p) : ScalarAt p := by
  let s := Sobolev.scale p
  exact ∑ k, v k * w k

lemma product_eq (v w : SkyVector p) (x : Sph) :
    values (product v w) x = v.atSky x ⬝ᵥ w.atSky x := by
  let s := Sobolev.scale p
  change Scalar.atSky x (∑ k, v k * w k) = _
  rw [map_sum]
  simp only [map_mul]
  rfl

lemma product_deriv (v w : SkyVector p) :
    ∀ᵐ x ∂skyMeasure, ∀ i, weakGrad p (product v w) x i =
      v.atSky x ⬝ᵥ w.diff i x + v.diff i x ⬝ᵥ w.atSky x := by
  let s := Sobolev.scale p
  rw [product, map_sum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun k => weakGrad p (v k * w k)), ae_all_iff.mpr fun k =>
      (bondiGradient p).product (v k) (w k)] with x hx h
  intro i
  rw [hx, Finset.sum_apply]
  change (EuclideanSpace.proj i : Fit.E3 →L[ℝ] ℝ) (∑ k, weakGrad p (v k * w k) x) = _
  rw [map_sum, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (w k x)]
  rfl

end SkyVector

namespace SkyChart

variable {p : Ex} (C : SkyChart p)

def weight : ScalarAt p := @radius (Sobolev.alpha p) (Sobolev.scale p) C.e

lemma weight_eq (x : Sph) : values C.weight x = C.scale x := by
  let s := Sobolev.scale p
  exact radius_apply C.e x

lemma weight_grad :
    ∀ᵐ x ∂skyMeasure, ∀ i,
      weakGrad p C.weight x i = C.scale x * (C.H x ⬝ᵥ C.U i x) := by
  let W (v : V3) := C.r⁻¹ * C.M.R (C.F v)
  have hR := C.M.cR.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hW : ContDiff ℝ 1 W := contDiff_const.mul (hR.comp C.F_smooth)
  have he (x : Sph) : values C.weight x = W (pt x) := by
    unfold W
    rw [weight_eq, C.F_eq, R_eq, inv_mul_cancel_left₀ C.positive.ne']
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [gradient_ae C.weight i hW he] with x hx
  have hd := (hR.differentiable one_ne_zero _).hasFDerivAt.comp (pt x)
    (C.F_smooth.differentiable one_ne_zero _).hasFDerivAt
  rw [hx, tangentD]
  erw [(hd.const_mul C.r⁻¹).fderiv]
  rw [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, C.F_eq, ← C.U_eq,
    show fderiv ℝ C.M.R (C.y x) (C.U i x) =
      C.M.R (C.y x) * (C.H x ⬝ᵥ C.U i x) from C.M.derivative _ _ (C.U_tangent i x),
    C.R_eq, ← mul_assoc, inv_mul_cancel_left₀ C.positive.ne']

lemma grad_tangency :
    ∀ᵐ x ∂skyMeasure, ∀ i j, C.y x ⬝ᵥ C.dU i j x = -(C.U i x ⬝ᵥ C.U j x) := by
  let s := Sobolev.scale p
  have hy (x : Sph) : SkyVector.atSky C.coordF x = C.y x := funext fun k => C.coordF_eq k x
  have hz (j : Idx) : SkyVector.product C.coordF (C.coordU j) = 0 := by
    ext x
    change values _ x = (0:ℝ)
    rw [SkyVector.product_eq,hy]
    exact C.U_tangent j x
  filter_upwards [ae_all_iff.mpr (fun j => SkyVector.product_deriv C.coordF (C.coordU j)),
    C.grad_F, Lp.coeFn_zero (E := Fit.E3) (p := 2) (μ := skyMeasure)] with x hx hf h0
  intro i j
  have h := hx j i
  rw [hz, map_zero, h0, Pi.zero_apply, WithLp.ofLp_zero, Pi.zero_apply, hy] at h
  have hd : SkyVector.diff C.coordF i x = C.U i x := funext (hf i)
  rw [hd] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma grad_metric :
    ∀ᵐ x ∂skyMeasure, ∀ i j k,
      tangentD i (C.G j k) (pt x) = C.scale x ^ 2 *
        (C.dU i j x ⬝ᵥ C.U k x + C.U j x ⬝ᵥ C.dU i k x +
          2 * (C.H x ⬝ᵥ C.U i x) * (C.U j x ⬝ᵥ C.U k x)) := by
  let s := Sobolev.scale p
  let B (j k : Idx) := SkyVector.product (C.coordU j) (C.coordU k)
  have hb (x : Sph) (j k : Idx) : B j k x = C.U j x ⬝ᵥ C.U k x :=
    SkyVector.product_eq _ _ _
  have hA (j k : Idx) : C.A (j,k) = C.weight * C.weight * B j k := by
    ext x
    simp only [Scalar.mul_apply, hb, ← C.extendsMetric.eq, C.U_metric]
    rw [sq]
    exact congrArg (fun t => t * t * (C.U j x ⬝ᵥ C.U k x)) (C.weight_eq x).symm
  have ha (i j k : Idx) : ∀ᵐ x ∂skyMeasure, weakGrad p (C.A (j,k)) x i =
      tangentD i (C.G j k) (pt x) :=
    gradient_ae _ _ (C.extendsMetric.at_one.smooth j k) fun x => (C.extendsMetric.eq j k x).symm
  have hd (j k : Idx) : ∀ᵐ x ∂skyMeasure, ∀ i, weakGrad p (B j k) x i =
      C.U j x ⬝ᵥ C.dU i k x + C.dU i j x ⬝ᵥ C.U k x :=
    SkyVector.product_deriv _ _
  let D := bondiGradient p
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (ha i j),
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hd j),
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => D.product (C.weight * C.weight) (B j k),
    D.product C.weight C.weight, C.weight_grad] with x hx hd' h₁ h₂ h₃
  intro i j k
  have hw : C.weight x = C.scale x := C.weight_eq x
  rw [← hx i j k,hA]
  change D.op _ x i = _
  rw [h₁, h₂, Scalar.mul_apply, hw, hb]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change C.scale x * C.scale x * weakGrad p (B j k) x i + (C.U j x ⬝ᵥ C.U k x) *
    (C.scale x * weakGrad p C.weight x i + C.scale x * weakGrad p C.weight x i) = _
  rw [hd',h₃]
  ring

end SkyChart

end

end NullPenrose.Uniformization.Bondi.Luminosity
