module

public import NullPenrose.Uniformization.BondiSpinMetric

/-!
# Parallel propagation

The angular velocity can be computed from the quadratic part alone
because the square-root velocity is symmetric. This proves that the
coframe normalized at infinity is twist-free everywhere on the ray.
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

lemma spin_trace (F : Frame (U 0) (U 1) (pt x)) (V B : End3)
    (hB : ∀ i, B (U i) ⬝ᵥ pt x = 0) :
    trace3 ((crossBL (pt x)).comp (V.comp B)) =
      (block U V * block U B) 0 1 - (block U V * block U B) 1 0 := by
  rw [trace3_apply,F.trace_eq]
  simp only [ContinuousLinearMap.comp_apply,crossBL_apply,turn_tan,turn_left F,
    turn_right F,add_zero]
  conv => lhs; lhs; arg 1; lhs; rhs; rw [decompose F (hB 0)]
  conv => lhs; rhs; lhs; rhs; rw [decompose F (hB 1)]
  simp only [map_add,map_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,Matrix.mul_apply,
    Fin.sum_univ_two,block,Matrix.of_apply]
  ring

lemma angular_velocity {N V : M2} (hd : N.det = 1) (hv : Vᵀ = V) :
    -((V * (N - 1)) 0 1 - (V * (N - 1)) 1 0) / 2 =
      ((V * inverse N) 0 1 - (V * inverse N) 1 0) / 2 := by
  have hv' : V 1 0 = V 0 1 := congrArg (fun M : M2 => M 0 1) hv
  simp [inverse,adj,hd,Matrix.mul_apply,Fin.sum_univ_two,hv']
  ring

lemma small_tan (h : Riemannian x (A (r,pt x))) {v : V3} (hv : v ⬝ᵥ pt x = 0) :
    small A (r,pt x) v ⬝ᵥ pt x = 0 := by
  simpa [root,add_dotProduct,hv] using root_tan h hv

lemma root_derivative (ha : ScaledOrder 1 5 A) (z : Base3) :
    rate (root A) z = rate (small A) z := by
  have hd := (small_order ha).order.smooth.differentiable (by simp) z
  unfold rate root
  simp [fderiv_fun_add (differentiableAt_const _) hd]

lemma root_C1 (ha : ScaledOrder 1 5 A) : ContDiff ℝ 1 (root A) :=
  (root_order ha).order.smooth.of_le (by norm_num)

lemma derivative_symm (F : Frame (U 0) (U 1) (pt x)) (ha : ScaledOrder 1 5 A)
    (h : ∀ᶠ t in 𝓝 r, Riemannian x (A (t,pt x))) :
    (block U (rate (root A) (r,pt x)))ᵀ = block U (rate (root A) (r,pt x)) := by
  ext i j
  apply (block_radial (root_C1 ha) U (x := pt x) (s := r) j i).unique
  apply (block_radial (root_C1 ha) U i j).congr_of_eventuallyEq
  filter_upwards [h] with t ht
  exact congrArg (fun M : M2 => M i j) (root_symm F ht)

lemma speed_matrix (F : Frame (U 0) (U 1) (pt x)) (ha : ScaledOrder 1 5 A)
    (h : ∀ᶠ t in 𝓝 r, Riemannian x (A (t,pt x))) :
    let H := block U (rate (root A) (r,pt x)) * inverse (block U (root A (r,pt x)))
    speed A (r,pt x) = (H 0 1 - H 1 0) / 2 := by
  have he : block U (root A (r,pt x)) - 1 = block U (small A (r,pt x)) := by
    rw [root,block_add,block_identity F,add_sub_cancel_left]
  dsimp only
  rw [← angular_velocity (root_volume F h.self_of_nhds) (derivative_symm F ha h),
    he,root_derivative ha,speed,spin_trace F _ _ (fun i =>
      small_tan h.self_of_nhds (axis_tangent F i))]

lemma velocity (F : Frame (U 0) (U 1) (pt x)) (ha : ScaledOrder 1 5 A)
    (h : ∀ᶠ t in 𝓝 r, Riemannian x (A (t,pt x))) :
    let a := angle A (r,pt x)
    let v := speed A (r,pt x)
    block U (rate (normalized A) (r,pt x)) =
      Rot a * (v • Matrix2x2.J) * block U (root A (r,pt x)) +
        Rot a * block U (rate (root A) (r,pt x)) := by
  have hd : HasDerivAt (fun t => angle A (t,pt x)) (speed A (r,pt x)) r := by
    rw [← angle_derivative ha]
    exact radial_deriv ((angle_order ha).order.smooth.differentiable (by simp) _)
  have hg : HasMatrixDerivAt (fun t => block U (root A (t,pt x)))
      (block U (rate (root A) (r,pt x))) r := block_radial (root_C1 ha) U
  have hv := (HasMatrixDerivAt.rotation hd).mul hg
  ext i j
  apply (block_radial ((normalized_smooth ha).of_le (by norm_num))
    U (x := pt x) (s := r) i j).unique
  apply (hv i j).congr_of_eventuallyEq
  filter_upwards [h] with t ht
  exact congrArg (fun M : M2 => M i j) (normalized_matrix F ht)

theorem parallel (F : Frame (U 0) (U 1) (pt x)) (ha : ScaledOrder 1 5 A)
    (h : ∀ᶠ t in 𝓝 r, Riemannian x (A (t,pt x))) :
    let B := block U (rate (normalized A) (r,pt x)) * inverse (block U (normalized A (r,pt x)))
    Bᵀ = B := by
  dsimp only
  rw [velocity F ha h,normalized_matrix F h.self_of_nhds]
  exact Parallel.symmetric ((root_volume F h.self_of_nhds).trans_ne one_ne_zero)
    (speed_matrix F ha h)

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
