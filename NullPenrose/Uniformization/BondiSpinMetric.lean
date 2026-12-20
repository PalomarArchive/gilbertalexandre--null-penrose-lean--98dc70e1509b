module

public import NullPenrose.ShearedComplete.MetricParallel

public import NullPenrose.Uniformization.BondiSpinLimit

/-!
# The Gram identity on a generator

The normalized coframe has determinant one and its Gram matrix is the
luminosity metric in every oriented orthonormal frame. The calculation
uses the Cayley–Hamilton identity on the two-dimensional screen.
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
open scoped ContDiff

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian

variable {U : Fin 2 → V3} {x : Sph} {A : Base3 → End3} {r : ℝ}

lemma axis_tangent (F : Frame (U 0) (U 1) (pt x)) (i : Fin 2) :
    U i ⬝ᵥ pt x = 0 := by
  fin_cases i
  · exact F.hux
  · exact F.hvx

lemma cross_matrix (F : Frame (U 0) (U 1) (pt x)) :
    block U (crossBL (pt x)) = Matrix2x2.J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix2x2.J, block, crossBL_apply, turn_u F, turn_v F, F.hu, F.hv, F.huv,
      dotProduct_comm (U 1) (U 0)]

lemma turn_matrix (F : Frame (U 0) (U 1) (pt x)) (a : ℝ) :
    block U (orientedTurn (pt x) a) = Rot a := by
  rw [orientedTurn,block_add,block_smul,block_smul,block_identity F,cross_matrix F]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rot,Matrix2x2.J]

lemma angular_matrix (F : Frame (U 0) (U 1) (pt x)) (B : End3) :
    block U (angular (pt x) B) = 1 + block U B := by
  rw [angular,block_add]
  suffices block U (CK.project (pt x)) = block U (ContinuousLinearMap.id ℝ V3) by
    rw [this,block_identity F]
  ext i j
  simp [block,project_eq ((dotProduct_comm _ _).trans (axis_tangent F j))]

lemma root_matrix (F : Frame (U 0) (U 1) (pt x)) :
    block U (root A (r,pt x)) =
      rootMatrix (block U (angular (pt x) (A (r,pt x)))) 1 (scale (A (r,pt x))) := by
  rw [root,small,Function.comp_apply,deviation,add_sub_cancel,block_smul,block_add,
    block_smul,block_identity F,rootMatrix,angular_matrix F,one_smul,one_div]
  module

lemma scale_square (F : Frame (U 0) (U 1) (pt x)) {B : End3} (h : Riemannian x B) :
    scale B ^ 2 = (block U (angular (pt x) B)).trace + 2 * 1 := by
  have hd : (block U (angular (pt x) B)).trace = 2 + trace3 B := by
    rw [angular_matrix F,Matrix.trace_add,Matrix.trace_one,trace3_frame F h.normal,
      Matrix.trace_fin_two]
    simp [block]
  have ht := h.block_trace F
  rw [hd] at ht
  rw [scale,sq_sqrt (Fid_pos _).le,Fid_eq (by linarith),hd]
  ring

lemma root_volume (F : Frame (U 0) (U 1) (pt x)) (h : Riemannian x (A (r,pt x))) :
    (block U (root A (r,pt x))).det = 1 := by
  rw [root_matrix F]
  exact root_det (by rw [h.block_det F,one_pow]) (scale_square F h) (scale_pos _)

lemma root_gram (F : Frame (U 0) (U 1) (pt x)) (h : Riemannian x (A (r,pt x))) :
    (block U (root A (r,pt x)))ᵀ * block U (root A (r,pt x)) =
      block U (angular (pt x) (A (r,pt x))) := by
  rw [root_matrix F]
  exact root_square (h.block_symm U) (by rw [h.block_det F,one_pow]) (scale_square F h)
    (scale_pos _)

lemma root_tan (h : Riemannian x (A (r,pt x))) {v : V3} (hv : v ⬝ᵥ pt x = 0) :
    root A (r,pt x) v ⬝ᵥ pt x = 0 := by
  simp only [root,small,Function.comp_apply,deviation,add_apply,sub_apply,
    ContinuousLinearMap.id_apply,_root_.smul_apply,add_dotProduct,sub_dotProduct,
    smul_dotProduct,h.symm v (pt x),h.normal,zero_dotProduct,hv,smul_zero,add_zero,sub_zero]

lemma root_symm (F : Frame (U 0) (U 1) (pt x)) (h : Riemannian x (A (r,pt x))) :
    (block U (root A (r,pt x)))ᵀ = block U (root A (r,pt x)) := by
  simp [root_matrix F,rootMatrix,h.block_symm U]

lemma normalized_matrix (F : Frame (U 0) (U 1) (pt x)) (h : Riemannian x (A (r,pt x))) :
    block U (normalized A (r,pt x)) = Rot (angle A (r,pt x)) * block U (root A (r,pt x)) := by
  rw [normalized_eq,block_comp F _ _ (fun i => root_tan h (axis_tangent F i)),turn_matrix F]

lemma normalized_volume (F : Frame (U 0) (U 1) (pt x)) (h : Riemannian x (A (r,pt x))) :
    (block U (normalized A (r,pt x))).det = 1 := by
  rw [normalized_matrix F h,Matrix.det_mul,Parallel.determinant,one_mul,root_volume F h]

lemma normalized_gram (F : Frame (U 0) (U 1) (pt x)) (h : Riemannian x (A (r,pt x))) :
    (block U (normalized A (r,pt x)))ᵀ * block U (normalized A (r,pt x)) =
      block U (angular (pt x) (A (r,pt x))) := by
  rw [normalized_matrix F h,Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Rot _)ᵀ, Parallel.orthogonal, Matrix.one_mul, root_gram F h]

lemma normalized_tan (h : Riemannian x (A (r,pt x))) {v : V3} (hv : v ⬝ᵥ pt x = 0) :
    normalized A (r,pt x) v ⬝ᵥ pt x = 0 := by
  rw [normalized_eq,ContinuousLinearMap.comp_apply,orientedTurn,add_apply,_root_.smul_apply,
    _root_.smul_apply,ContinuousLinearMap.id_apply,add_dotProduct,smul_dotProduct,
    smul_dotProduct,root_tan h hv,crossBL_apply,turn_tan,smul_zero,smul_zero,add_zero]

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
