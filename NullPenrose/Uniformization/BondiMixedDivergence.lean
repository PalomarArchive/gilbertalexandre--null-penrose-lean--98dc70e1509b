module

public import NullPenrose.Uniformization.BondiMixedConnection

/-!
# The original shear divergence from the luminosity fields

The trace in the ambient coordinates can be taken in a round tangent
basis because the derivative has zero normal component in its first
slot. The projection of the shape equation therefore agrees with the
Codazzi term in the transported mixed equation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian

namespace Mixed

open Luminosity Ambient NullPenrose.Potential.Schauder

def array (H : Two) (x : V3) := Smooth.matrix (fun j i => H i j x)

lemma array_apply (H : Two) (x v : V3) (i : Idx) :
    array H x v i = ∑ j, H i j x * v j := rfl

lemma Entries.array_eq {H : Two} {M : V3 → End3} (he : Entries H M) (p : Sph) :
    array H (pt p) = M (pt p) := by
  ext v i
  unfold Entries at he
  simp only [array_apply,he,matrix_apply]

lemma along_basis (T : Three) (x d : V3) (i j : Idx) :
    along T x d (basis j) i = ∑ k, d k * T k i j x := by
  simp [along_apply,basis,Pi.single_apply,mul_ite]

lemma array_basis (T : Two) (x : V3) (i j : Idx) :
    array T x (basis j) i = T i j x := by
  simp [array_apply,basis,Pi.single_apply,mul_ite]

lemma ext_basis {M N : End3} (he : ∀ i j, M (basis j) i = N (basis j) i) : M = N := by
  ext v i
  rw [← matrix_apply M v i,← matrix_apply N v i]
  simp only [he]

lemma along_product (G L : Two) (x d : V3) :
    let R := Ambient.raise (G - sphere) L
    let C := along (symbols (G - sphere)) x d
    along (shapeDerivative G L) x d =
      (1/2:ℝ) • (along (Ambient.deriv R) x d +
        C.comp (array R x) - (array R x).comp C) := by
  let R := Ambient.raise (G - sphere) L
  let C := symbols (G - sphere)
  have he (i j : Idx) :
      ∑ k, d k * shapeDerivative G L k i j x =
      (1/2:ℝ) * ((∑ k, d k * Ambient.deriv R k i j x) +
        ∑ b, ((∑ k, d k * C k i b x) * R b j x -
              R i b x * (∑ k, d k * C k b j x))) := by
    change (∑ k, d k * ((Ambient.deriv R k i j x +
      ∑ b, (C k i b x * R b j x - C k b j x * R i b x)) / 2)) = _
    conv_lhs => simp only [← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib,Finset.mul_sum]
    rw [Finset.sum_comm (f := fun k b => d k * (C k i b x * R b j x - C k b j x * R i b x))]
    rw [show ∀ a : ℝ, (1/2:ℝ)*a = a/2 from fun _ => by ring]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  apply ext_basis
  intro i j
  rw [along_basis,he]
  change _ = ((1/2:ℝ) • (along (Ambient.deriv R) x d +
      (along C x d).comp (array R x) - (array R x).comp (along C x d))) (basis j) i
  simp only [smul_apply,sub_apply,add_apply,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,
    smul_eq_mul,ContinuousLinearMap.comp_apply]
  rw [along_basis,along_apply,array_apply]
  simp only [array_basis,along_basis,Finset.sum_sub_distrib]
  ring

def contraction (T : Three) (x v : V3) :=
  Smooth.matrix (fun k i => ∑ j, T k i j x * v j)

lemma contraction_apply (T : Three) (x d v : V3) :
    contraction T x v d = along T x d v := by
  ext i
  change (∑ k, (∑ j, T k i j x * v j) * d k) = _
  simp only [along_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma shear_div_trace (G L : Two) (x v : V3) :
    (fun j => shearDiv G L j x) ⬝ᵥ v = trace3 (contraction (shapeDerivative G L) x v) := by
  rw [trace3_apply]
  change (∑ j, (∑ i, shapeDerivative G L i i j x) * v j) =
    ∑ i, ∑ k, (∑ j, shapeDerivative G L k i j x * v j) * (basis i k)
  simp only [basis,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_mul]
  rw [Finset.sum_comm]

variable {p : Sph} {U : Fin 2 → V3} {H : Two}

lemma normal_deriv (hn : array H (pt p) (pt p) = 0)
    (ht : ∀ v, array H (pt p) v ⬝ᵥ pt p = 0) :
    along (Ambient.deriv H) (pt p) (pt p) = 0 := by
  apply ext_basis
  intro i j
  have hx := congrFun hn i
  rw [array_apply,Pi.zero_apply] at hx
  have hy := ht (basis j)
  simp only [dotProduct,array_basis] at hy
  have hp : CK.project (pt p) (pt p) = 0 := by rw [project_apply,pt_dot_self,one_smul,sub_self]
  rw [along_basis]
  simp only [Ambient.deriv,mul_add,Finset.sum_add_distrib,tangent_sum,hp,map_zero,zero_add,
    zero_apply,Pi.zero_apply]
  have hr (k : Idx) : pt p k * (pt p i * H k j (pt p)) = pt p i * (H k j (pt p) * pt p k) :=
    by ring
  have hs (k : Idx) : pt p k * (pt p j * H i k (pt p)) = pt p j * (H i k (pt p) * pt p k) :=
    by ring
  simp only [hr,hs,← Finset.mul_sum,hx,hy,mul_zero,zero_add]

variable {X : Luminosity.Fields} {e : Ex} {a t : ℝ} (Y : Smooth.Orders X)
    (h : X.Solves e a)

include h in
lemma normal_symbols (ht : a < t) (p : Sph) :
    along (symbols (X.g.atRadius t - sphere)) (pt p) (pt p) = 0 := by
  let s := Sobolev.scale e
  apply ext_basis
  intro i j
  rw [along_basis]
  exact Ambient.gamma_normal_second (classical_sobolev e)
    ((X.g.sky_extends e t).sub extends_sphere) (perturbation (h.covariant ht)) p i j

lemma normal_shape (ha : ScaledOrder 1 5 (Y.expansion h).A) (ht : a < t) (p : Sph) :
    along (shapeDerivative (X.g.atRadius t) (X.g.dot.atRadius t)) (pt p) (pt p) = 0 := by
  let R := Ambient.raise (X.g.atRadius t - sphere) (X.g.dot.atRadius t)
  have hm := geometry Y h ht p
  have he : array R (pt p) = (2:ℝ) • (Y.expansion h).σ t (pt p) :=
    (shear_entries Y h ht).array_eq p
  have hn : array R (pt p) (pt p) = 0 := by rw [he,smul_apply,shear_normal ha hm,smul_zero]
  have hs : ∀ v, array R (pt p) v ⬝ᵥ pt p = 0 := by
    intro v
    rw [he,smul_apply,smul_dotProduct,shear_tangent ha hm,smul_zero]
  unfold R at hn hs
  rw [along_product]
  simp only [normal_deriv hn hs,normal_symbols h ht p,ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero,add_zero,sub_zero,smul_zero]

lemma projected_raise (F : Frame (U 0) (U 1) (pt p))
    (ha : ScaledOrder 1 5 (Y.expansion h).A) (ht : a < t) (i : Fin 2) :
    block U (along (Ambient.deriv (Ambient.raise (X.g.atRadius t - sphere)
      (X.g.dot.atRadius t))) (pt p) (U i)) =
      (2:ℝ) • rawJet U ((Y.expansion h).σ t) (pt p) i := by
  let s := Sobolev.scale e
  have hv := shear_diff ha t (pt p)
  have hR := Ambient.raise_cont ((X.g.sky_extends e t).sub extends_sphere)
    (X.g.dot.sky_extends e t).at_one
  ext j k
  have he := triple_deriv (shear_entries Y h ht) hR (hv.const_smul (2:ℝ))
    (axis_tangent F i) (axis_tangent F j) (axis_tangent F k)
  rw [fderiv_fun_const_smul hv,smul_apply,smul_apply,smul_dotProduct] at he
  exact he

theorem projected_shape (F : Frame (U 0) (U 1) (pt p))
    (ha : ScaledOrder 1 5 (Y.expansion h).A) (ht : a < t) (i : Fin 2) :
    block U (along (shapeDerivative (X.g.atRadius t) (X.g.dot.atRadius t)) (pt p) (U i)) =
      covariantShape (block U ((Y.expansion h).σ t (pt p)))
        (rawJet U ((Y.expansion h).σ t) (pt p))
        (christoffel U (Y.expansion h) t (pt p)) i := by
  have hm := geometry Y h ht p
  have he := (shear_entries Y h ht).array_eq p
  rw [along_product]
  rw [he,ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp,
    block_smul,block_sub,block_add,block_smul,block_smul,
    block_comp F _ _ (fun j => shear_tangent ha hm (U j)),
    block_comp_left F _ _ (shear_normal ha hm),projected_raise Y h F ha ht,
    connection_fields Y h F ha ht,covariantShape]
  module

theorem divergence_fields (F : Frame (U 0) (U 1) (pt p))
    (ha : ScaledOrder 1 5 (Y.expansion h).A) (ht : a < t) (j : Fin 2) :
    (fun i => X.divShear t i (pt p)) ⬝ᵥ U j =
      sourceCodazzi U (Y.expansion h) t (pt p) j := by
  have hn := normal_shape Y h ha ht p
  have he : contraction (shapeDerivative (X.g.atRadius t) (X.g.dot.atRadius t))
      (pt p) (U j) (pt p) = 0 := by rw [contraction_apply,hn,zero_apply]
  rw [Luminosity.Fields.divShear,shear_div_trace,trace3_frame F he,
    codazzi_shear F ha (h.positive.trans ht) (geometry Y h ht)]
  simp_rw [contraction_apply,← projected_shape Y h F ha ht,Fin.sum_univ_two]
  rfl

lemma connection_rate (X : Luminosity.Fields) (p : Sph) (t : ℝ) (i : Fin 3) :
    rate (Smooth.connection X) (t,pt p) i = (X.w.dot i).atPoint t p := by
  have hc : ContDiff ℝ 1 (Smooth.connection X) :=
    contDiff_pi.mpr fun k => (X.w k).smooth.of_le (by simp)
  have hd := radial_deriv (hc.differentiable one_ne_zero (t,pt p))
  exact ((CK.coord i).hasFDerivAt.comp_hasDerivAt t hd).unique ((X.w i).point_deriv t p)

def SourceBalance (S : Expansion) (T : Radiation) (t : ℝ) (p : Sph)
    (U : Fin 2 → V3) (j : Fin 2) :=
  rate S.w (t,pt p) ⬝ᵥ U j + 2/t * (S.w (t,pt p) ⬝ᵥ U j) =
    -sourceCodazzi U S t (pt p) j + fderiv ℝ (fun v => S.κ (t,v)) (pt p) (U j) +
      T.J (t,pt p) ⬝ᵥ U j

theorem source_balance (F : Frame (U 0) (U 1) (pt p))
    (ha : ScaledOrder 1 5 (Y.expansion h).A) (ht : a < t) (j : Fin 2) :
    SourceBalance (Y.expansion h) (Radiation.fromFields X) t p U j := by
  have ht' := h.positive.trans ht
  have he : fderiv ℝ (fun v => (Y.expansion h).κ (t,v)) (pt p) (U j) =
      (fun i => Sobolev.tangentD i (X.kappa t) (pt p)) ⬝ᵥ U j := by
    rw [dotProduct_comm,dotProduct,tangent_sum,
      project_eq ((dotProduct_comm _ _).trans (axis_tangent F j))]
    rfl
  rw [SourceBalance,← divergence_fields Y h F ha ht,he]
  change rate (Smooth.connection X) (t,pt p) ⬝ᵥ U j +
    2/t * (Smooth.connection X (t,pt p) ⬝ᵥ U j) = _
  simp only [dotProduct,connection_rate,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (X.w.dot i).atPoint t p * U j i + 2 / t * ((X.w i).atPoint t p * U j i) =
    -(X.divShear t i (pt p) * U j i) + Sobolev.tangentD i (X.kappa t) (pt p) * U j i +
      (X.J i).atPoint t p * U j i
  apply (mul_left_cancel₀ (pow_ne_zero 2 ht'.ne'))
  field_simp
  apply (mul_left_cancel₀ ht'.ne')
  linear_combination U j i * h.connection t ht p i

end Mixed

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
