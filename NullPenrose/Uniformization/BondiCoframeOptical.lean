module

public import NullPenrose.Uniformization.BondiCoframeVelocity

/-!
# Optical shear from the Gram matrix

Differentiating the determinant-one identity eliminates the expansion
of the normalized coframe. The determinant of its velocity is minus
one half of the angular shear square, independently of the frame.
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
open Tensor Horizon Horizon.Gaussian RN

variable {x : Sph} {U : Fin 2 → V3} {A : Base3 → End3} {r : ℝ}

lemma reciprocal_matrix (F : Frame (U 0) (U 1) (pt x)) {B : End3}
    (h : Riemannian x B) :
    block U (reciprocal B) = inverse (block U (angular (pt x) B)) := by
  have hm : block U (angular (pt x) B) * block U (reciprocal B) = 1 := by
    rw [← block_comp F _ _ (fun i => h.dual_tangent (axis_tangent F i)),← block_identity F]
    ext i j
    simp only [block,Matrix.of_apply,ContinuousLinearMap.comp_apply,h.inverse (axis_tangent F j),
      ContinuousLinearMap.id_apply]
  have hd := (h.block_det F).trans_ne one_ne_zero
  rw [← Matrix.one_mul (block U (reciprocal B)),← inverse_left _ hd,Matrix.mul_assoc,
    hm,Matrix.mul_one]

lemma rate_normal (ha : ScaledOrder 1 5 A) (h : ∀ᶠ t in 𝓝 r, Riemannian x (A (t,pt x))) :
    rate A (r,pt x) (pt x) = 0 := by
  have hd := (radial_deriv (ha.diff (r,pt x))).clm_apply (hasDerivAt_const r (pt x))
  have he : (fun t => A (t,pt x) (pt x)) =ᶠ[𝓝 r] (fun _ => (0:V3)) := by
    filter_upwards [h] with t ht
    exact ht.normal
  simpa [rate,ShearedFit.radial] using hd.unique ((hasDerivAt_const r (0:V3)).congr_of_eventuallyEq he)

lemma rate_tangent (ha : ScaledOrder 1 5 A) (h : ∀ᶠ t in 𝓝 r, Riemannian x (A (t,pt x)))
    (u : V3) : rate A (r,pt x) u ⬝ᵥ pt x = 0 := by
  have hd := (radial_deriv (ha.diff (r,pt x))).clm_apply (hasDerivAt_const r u)
  have he : (fun t => A (t,pt x) u ⬝ᵥ pt x) =ᶠ[𝓝 r] (fun _ => (0:ℝ)) := by
    filter_upwards [h] with t ht
    rw [ht.symm,ht.normal,zero_dotProduct]
  have hi := hasDerivAt_dot hd (hasDerivAt_const r (pt x))
  simpa [rate,ShearedFit.radial] using hi.unique ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq he)

lemma optical_matrix (F : Frame (U 0) (U 1) (pt x)) (ha : ScaledOrder 1 5 A)
    (h : ∀ᶠ t in 𝓝 r, Riemannian x (A (t,pt x))) :
    block U (optical (A (r,pt x)) (rate A (r,pt x))) =
      metricShape (block U (angular (pt x) (A (r,pt x)))) (block U (rate A (r,pt x))) := by
  rw [optical,block_smul,block_comp F _ _ (fun i => rate_tangent ha h _),
    reciprocal_matrix F h.self_of_nhds]
  rfl

lemma optical_square (F : Frame (U 0) (U 1) (pt x)) (ha : ScaledOrder 1 5 A)
    (h : ∀ᶠ t in 𝓝 r, Riemannian x (A (t,pt x))) :
    let Y := optical (A (r,pt x)) (rate A (r,pt x))
    quadratic Y = (block U Y * block U Y).trace := by
  let Y := optical (A (r,pt x)) (rate A (r,pt x))
  have hn : Y (pt x) = 0 := by
    simp [Y,optical,rate_normal ha h]
  have ht (i : Fin 2) : Y (U i) ⬝ᵥ pt x = 0 := by
    simp [Y,optical,smul_dotProduct,h.self_of_nhds.dual_tangent (rate_tangent ha h (U i))]
  change trace3 (Y.comp Y) = _
  rw [trace3_frame F (by rw [ContinuousLinearMap.comp_apply,hn,map_zero]),
    ← block_comp F _ _ ht,Matrix.trace_fin_two]
  rfl

lemma angular_derivative (ha : ScaledOrder 1 5 A) :
    HasMatrixDerivAt (fun t => block U (angular (pt x) (A (t,pt x))))
      (block U (rate A (r,pt x))) r := by
  intro i j
  have hd := block_radial (ha.order.smooth.of_le (by norm_num)) U (x := pt x) (s := r) i j
  simp only [angular,block_add,Matrix.add_apply]
  exact hd.const_add _

lemma frob_trace (M V : M2) : frob (cof M) V = (V * adj M).trace := by
  simp [frob,cof,adj,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

lemma frob_zero (M V : M2) (hm : M.det = 1) (hv : frob (cof M) V = 0) :
    (inverse M * V).trace = 0 := by
  rw [Matrix.trace_mul_comm,inverse,hm,inv_one,one_smul,← frob_trace,hv]

lemma det_tracefree {L : M2} (ht : L.trace = 0) :
    L.det = -(L * L).trace / 2 := by
  rw [Matrix.trace_fin_two] at ht
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
  linear_combination (L 0 0 + L 1 1) / 2 * ht

variable (O : Observer) (D : Gauge) (ω : RN.Angle) (ha : ScaledOrder 1 5 A)
include ha

lemma unit_gram_rate
    (h : ∀ᶠ t in 𝓝 r, Riemannian (sourceAt O ω) (A (t,pt (sourceAt O ω)))) :
    metricRate (unitMatrix O A ω r) (unitVelocity O A ω r) =
      block (frameAt O ω) (rate A (r,pt (sourceAt O ω))) := by
  have hd := unit_derivative O ω ha r
  have hg := hd.transpose.mul hd
  ext i j
  apply (hg i j).unique
  apply (angular_derivative (U := frameAt O ω) (x := sourceAt O ω) ha i j).congr_of_eventuallyEq
  filter_upwards [h] with t ht
  exact congrArg (fun M : M2 => M i j) (normalized_gram (frameAt_frame O ω) ht)

lemma unit_optical
    (h : ∀ᶠ t in 𝓝 r, Riemannian (sourceAt O ω) (A (t,pt (sourceAt O ω)))) :
    block (frameAt O ω) (optical (A (r,pt (sourceAt O ω))) (rate A (r,pt (sourceAt O ω)))) =
      inverse (unitMatrix O A ω r) * unitVelocity O A ω r := by
  have hd := (unitVolume O A ω h.self_of_nhds).trans_ne one_ne_zero
  rw [optical_matrix (frameAt_frame O ω) ha h,← unit_gram_rate O ω ha h,
    ← normalized_gram (frameAt_frame O ω) h.self_of_nhds]
  exact Parallel.mixed_shape hd (unit_parallel O ω ha h)

lemma unit_frob
    (h : ∀ᶠ t in 𝓝 r, Riemannian (sourceAt O ω) (A (t,pt (sourceAt O ω)))) :
    frob (cof (unitMatrix O A ω r)) (unitVelocity O A ω r) = 0 := by
  have hd := Matrix2x2.hasDerivAt_det (E := unitMatrix O A ω) (E' := unitVelocity O A ω)
    (unit_derivative O ω ha r)
  apply hd.unique
  refine (hasDerivAt_const r (1:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [h] with t ht
  exact unitVolume O A ω ht

lemma unit_velocity_det
    (h : ∀ᶠ t in 𝓝 r, Riemannian (sourceAt O ω) (A (t,pt (sourceAt O ω)))) :
    (unitVelocity O A ω r).det =
      -quadratic (optical (A (r,pt (sourceAt O ω))) (rate A (r,pt (sourceAt O ω)))) / 2 := by
  have hd := unitVolume O A ω h.self_of_nhds
  have ht := frob_zero _ _ hd (unit_frob O ω ha h)
  have hi : (inverse (unitMatrix O A ω r)).det = 1 := by
    have hm := congrArg Matrix.det (inverse_left _ (hd.trans_ne one_ne_zero))
    rwa [Matrix.det_mul,hd,mul_one,Matrix.det_one] at hm
  rw [optical_square (frameAt_frame O ω) ha h,unit_optical O ω ha h,
    ← det_tracefree ht,Matrix.det_mul,hi,one_mul]

omit ha in
lemma det_linear (a b : ℝ) (M V : M2) :
    (a • M + b • V).det = a^2 * M.det + a*b*frob (cof M) V + b^2 * V.det := by
  simp [Matrix.det_fin_two,frob,cof,Fin.sum_univ_two]
  ring

lemma velocity_det {s : ℝ}
    (h : ∀ᶠ t in 𝓝 (radius O D ω s), Riemannian (sourceAt O ω) (A (t,pt (sourceAt O ω)))) :
    (affineVelocity O D A ω s).det = slope O D ω s ^ 2 -
      (distance O D ω s * advance O D ω s) ^ 2 *
      quadratic (optical (A (position O D ω s)) (rate A (position O D ω s))) / 2 := by
  rw [affineVelocity,det_linear,unitVolume O A ω h.self_of_nhds,unit_frob O ω ha h,
    unit_velocity_det O ω ha h,position]
  ring

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
