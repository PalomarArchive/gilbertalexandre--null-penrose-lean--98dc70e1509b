module

public import NullPenrose.Uniformization.BondiMixedPull

/-!
# The source optical tensor in a round frame

The physical screen metric lowers one index of the expansion plus
shear to half its radial derivative. Differentiation gives the true
mixed shape derivatives on each cut and along a generator. These are
the jets occurring in the affine change of the Codazzi covector.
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

def Geometry (S : Expansion) (t : ℝ) :=
  ∀ p : Sph, ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))

def opticalMap (S : Expansion) (z : Base3) :=
  z.1⁻¹ • ContinuousLinearMap.id ℝ V3 + S.σ z.1 z.2

variable {S : Expansion} {p : Sph} {t : ℝ} {U : Fin 2 → V3}

lemma opticalMap_apply (S : Expansion) (z : Base3) (v : V3) :
    opticalMap S z v = S.shape z.1 z.2 v := rfl

lemma shear_map (ha : ScaledOrder 1 5 S.A) :
    ContDiff ℝ 1 (fun z : Base3 => S.σ z.1 z.2) := by
  have hf := ha.order.smooth.of_le (by norm_num : (2:WithTop ℕ∞) ≤ (5:ℕ))
  exact (contDiff_const (c := (1/2:ℝ))).smul
    ((reciprocal_smooth.comp (hf.of_le (by norm_num))).clm_comp (radial_C1 hf))

lemma opticalMap_diff (ha : ScaledOrder 1 5 S.A) {x : V3} (ht : 0 < t) :
    DifferentiableAt ℝ (opticalMap S) (t,x) :=
  (((differentiableAt_fst.inv ht.ne').smul
    (differentiableAt_const (ContinuousLinearMap.id ℝ V3)))).add
      ((shear_map ha).differentiable one_ne_zero _)

lemma shear_tangent (ha : ScaledOrder 1 5 S.A)
    (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) (v : V3) :
    S.σ t (pt p) v ⬝ᵥ pt p = 0 := by
  simp only [Expansion.σ,optical,smul_apply,ContinuousLinearMap.comp_apply,smul_dotProduct]
  exact smul_eq_zero_of_right _ (hm.self_of_nhds.dual_tangent (rate_tangent ha hm v))

lemma opticalMap_tangent (ha : ScaledOrder 1 5 S.A)
    (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) {v : V3} (hv : v ⬝ᵥ pt p = 0) :
    opticalMap S (t,pt p) v ⬝ᵥ pt p = 0 := by
  rw [opticalMap_apply,Expansion.shape,add_dotProduct,smul_dotProduct,hv,smul_zero,
    shear_tangent ha hm,zero_add]

lemma lower_optical (ha : ScaledOrder 1 5 S.A) (ht : 0 < t)
    (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) :
    (screen S (t,pt p)).comp (opticalMap S (t,pt p)) =
      (1/2:ℝ) • rate (screen S) (t,pt p) := by
  rw [screen_rate ha]
  apply ContinuousLinearMap.ext
  intro v
  have hi := hm.self_of_nhds.inverse (rate_tangent ha hm v)
  simp only [ContinuousLinearMap.comp_apply,screen,smul_apply,add_apply,opticalMap_apply,
    Expansion.shape,Expansion.σ,optical,map_add,map_smul]
  change _ = (1/2 : ℝ) • ((2*t) • angular (pt p) (S.A (t,pt p)) v +
    t^2 • rate S.A (t,pt p) v)
  unfold rate at hi
  rw [hi,smul_add,smul_smul t⁻¹ (t^2),
    show t⁻¹ * t^2 = t by field_simp]
  unfold rate
  module

lemma block_comp_left {x : V3} (F : Frame (U 0) (U 1) x)
    (M N : End3) (hm : M x = 0) :
    block U (M.comp N) = block U M * block U N := by
  ext i j
  change M (N (U j)) ⬝ᵥ U i = _
  conv_lhs => rw [F.decomp (N (U j))]
  simp only [map_add,map_smul,hm,smul_zero,add_zero,add_dotProduct,smul_dotProduct,
    smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two,block,Matrix.of_apply]
  ring

lemma screen_annihilates (hm : Riemannian p (S.A (t,pt p))) :
    screen S (t,pt p) (pt p) = 0 := by
  simp only [screen,smul_apply,angular,add_apply,hm.normal,project_apply,pt_dot_self,
    one_smul,sub_self,add_zero,smul_zero]

lemma source_shape (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A)
    (ht : 0 < t) (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) :
    sourceShape U S t (pt p) = values U (opticalMap S) t (pt p) := by
  have he := congrArg (block U) (lower_optical ha ht hm)
  rw [block_comp_left F _ _ (screen_annihilates hm.self_of_nhds),block_smul] at he
  have hg := screen_det F hm.self_of_nhds ht
  unfold values at hg
  unfold sourceShape metricShape values
  rw [← Matrix.mul_smul,← he,← Matrix.mul_assoc,inverse_left _ hg,Matrix.one_mul]

lemma source_rate (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A)
    (ht : 0 < t) (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) :
    sourceRate U S t (pt p) = values U (rate (opticalMap S)) t (pt p) := by
  have hd := (radial_deriv ((screen_smooth ha).differentiable (by norm_num) (t,pt p))).clm_comp
    (radial_deriv (opticalMap_diff ha (x := pt p) ht))
  have hv := radial_deriv ((radial_C1 (screen_smooth ha)).differentiable one_ne_zero (t,pt p))
  have he := hd.unique ((hv.const_smul (1/2:ℝ)).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds ht,eventually_eventually_nhds.mpr hm] with u hu hmu
    exact lower_optical ha hu hmu))
  have hr := congrArg (block U) he
  rw [block_add,block_comp F _ _ (fun i => opticalMap_tangent ha hm (axis_tangent F i)),
    block_comp_left F _ _ (screen_annihilates hm.self_of_nhds),block_smul] at hr
  have hg := screen_det F hm.self_of_nhds ht
  unfold values at hg
  have hb := source_shape F ha ht hm
  unfold sourceShape at hb
  rw [sourceRate,radialShape,hb]
  unfold values rate
  unfold ShearedFit.radial at hr
  rw [← hr,add_sub_cancel_left,← Matrix.mul_assoc,inverse_left _ hg,Matrix.one_mul]

lemma source_gradient (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A)
    (ht : 0 < t) (hm : Geometry S t) :
    sourceGradient U S t (pt p) = gradient U (opticalMap S) t (pt p) := by
  have hM : DifferentiableAt ℝ (cut (screen S) t) (pt p) :=
    ((screen_smooth ha).differentiable (by norm_num) (t,pt p)).comp (pt p)
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hV : DifferentiableAt ℝ (cut (rate (screen S)) t) (pt p) :=
    ((radial_C1 (screen_smooth ha)).differentiable one_ne_zero (t,pt p)).comp (pt p)
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hB : DifferentiableAt ℝ (cut (opticalMap S) t) (pt p) :=
    (opticalMap_diff ha (x := pt p) ht).comp (pt p)
      ((differentiableAt_const t).prodMk differentiableAt_id)
  funext i
  have he := tangent_congr (fun x => lower_optical ha ht (hm x))
    (hM.clm_comp hB) (hV.const_smul (1/2:ℝ)) (axis_tangent F i)
  rw [fderiv_clm_comp hM hB,fderiv_const_smul hV,add_apply,smul_apply] at he
  change (screen S (t,pt p)).comp (fderiv ℝ (cut (opticalMap S) t) (pt p) (U i)) +
      (fderiv ℝ (cut (screen S) t) (pt p) (U i)).comp (opticalMap S (t,pt p)) =
      (1/2:ℝ) • fderiv ℝ (cut (rate (screen S)) t) (pt p) (U i) at he
  have hr := congrArg (block U) he
  rw [block_add,block_comp_left F _ _ (screen_annihilates (hm p).self_of_nhds),
    block_comp F _ _ (fun j => opticalMap_tangent ha (hm p) (axis_tangent F j)),block_smul] at hr
  have hg := screen_det F (hm p).self_of_nhds ht
  unfold values at hg
  have hb := source_shape F ha ht (hm p)
  unfold sourceShape at hb
  rw [sourceGradient,shapeJet,hb]
  unfold gradient rawJet values
  rw [← hr,add_sub_cancel_right,← Matrix.mul_assoc,inverse_left _ hg,Matrix.one_mul]

lemma shear_trace (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A)
    (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) :
    (block U (S.σ t (pt p))).trace = 0 := by
  have hf : frob (cof (block U (angular (pt p) (S.A (t,pt p)))))
      (block U (rate S.A (t,pt p))) = 0 := by
    apply (Matrix2x2.hasDerivAt_det (E := fun r => block U (angular (pt p) (S.A (r,pt p))))
      (E' := fun r => block U (rate S.A (r,pt p))) (angular_derivative ha)).unique
    refine (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hm] with r hr
    exact hr.block_det F
  change (block U (optical (S.A (t,pt p)) (rate S.A (t,pt p)))).trace = _
  rw [optical_matrix F ha hm,metricShape,Matrix.trace_smul,
    frob_zero _ _ (hm.self_of_nhds.block_det F) hf,smul_zero]

lemma shape_block (F : Frame (U 0) (U 1) (pt p)) (S : Expansion) (t : ℝ) :
    values U (opticalMap S) t (pt p) = t⁻¹ • (1:M2) + block U (S.σ t (pt p)) := by
  rw [values,opticalMap,block_add,block_smul,block_identity F]

lemma optical_trace (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A)
    (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) :
    (values U (opticalMap S) t (pt p)).trace = 2/t := by
  rw [shape_block F,Matrix.trace_add,Matrix.trace_smul,shear_trace F ha hm,Matrix.trace_one,
    smul_eq_mul,Fintype.card_fin,Nat.cast_ofNat,add_zero,div_eq_mul_inv,mul_comm]

lemma source_trace (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A)
    (ht : 0 < t) (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) :
    (sourceShape U S t (pt p)).trace = 2/t := by
  rw [source_shape F ha ht hm,optical_trace F ha hm]

lemma radial_trace (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A)
    (ht : 0 < t) (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) :
    (sourceRate U S t (pt p)).trace = -2 / t^2 := by
  have hd := Angular.deriv_block (radial_deriv (opticalMap_diff ha (x := pt p) ht)) U
  rw [source_rate F ha ht hm,Matrix.trace_fin_two]
  apply ((hd 0 0).add (hd 1 1)).unique
  have he : HasDerivAt (fun r : ℝ => 2/r) (-2 / t^2) t := by
    convert ((hasDerivAt_const t (2:ℝ)).div (hasDerivAt_id' t) ht.ne') using 1
    simp
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [eventually_eventually_nhds.mpr hm] with r hr
  have eq := optical_trace F ha hr
  rw [Matrix.trace_fin_two] at eq
  exact eq

lemma source_square (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A)
    (ht : 0 < t) (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) :
    (sourceShape U S t (pt p) * sourceShape U S t (pt p)).trace =
      2 / t^2 + quadratic (S.σ t (pt p)) := by
  have he : quadratic (S.σ t (pt p)) =
      (block U (S.σ t (pt p)) * block U (S.σ t (pt p))).trace := optical_square F ha hm
  rw [source_shape F ha ht hm,shape_block F,he]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
    Nat.cast_ofNat,shear_trace F ha hm,smul_eq_mul]
  ring

lemma shear_normal (ha : ScaledOrder 1 5 S.A)
    (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) :
    S.σ t (pt p) (pt p) = 0 := by
  change optical _ (rate S.A (t,pt p)) (pt p) = _
  simp [optical,rate_normal ha hm]

lemma shear_trace3 (ha : ScaledOrder 1 5 S.A)
    (hm : ∀ᶠ r in 𝓝 t, Riemannian p (S.A (r,pt p))) :
    trace3 (S.σ t (pt p)) = 0 := by
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self p)
  have he := shear_trace (U := ![u,v]) F ha hm
  rw [Matrix.trace_fin_two] at he
  rw [trace3_frame F (shear_normal ha hm)]
  exact he

lemma shear_diff (ha : ScaledOrder 1 5 S.A) (t : ℝ) (v : V3) :
    DifferentiableAt ℝ (S.σ t) v :=
  ((shear_map ha).differentiable one_ne_zero (t,v)).comp v
    ((differentiableAt_const t).prodMk differentiableAt_id)

lemma shape_gradient (ha : ScaledOrder 1 5 S.A) (U : Fin 2 → V3) (t : ℝ) (v : V3) :
    gradient U (opticalMap S) t v = rawJet U (S.σ t) v := by
  have he : cut (opticalMap S) t =
      fun x => t⁻¹ • ContinuousLinearMap.id ℝ V3 + S.σ t x := rfl
  funext i
  rw [gradient,rawJet,he,((shear_diff ha t v).hasFDerivAt.const_add _).fderiv]
  rfl

lemma gradient_trace (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A)
    (ht : 0 < t) (hm : Geometry S t) (i : Fin 2) :
    (sourceGradient U S t (pt p) i).trace = 0 := by
  have hi := axis_tangent F i
  have hd := shear_diff ha t (pt p)
  have he := tangent_congr (F := trace3 ∘ S.σ t) (G := fun _ => 0)
    (fun y => shear_trace3 ha (hm y))
    (trace3.differentiableAt.comp (pt p) hd) (differentiableAt_const _) hi
  rw [fderiv_comp _ trace3.differentiableAt hd,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply,fderiv_const_apply,zero_apply] at he
  have hn := tangent_congr (F := fun y => S.σ t y (id y)) (G := fun _ => 0)
    (fun y => shear_normal ha (hm y)) (hd.clm_apply differentiableAt_id)
    (differentiableAt_const _) hi
  rw [fderiv_clm_apply hd (differentiableAt_id (x := pt p)),fderiv_id,
    fderiv_const_apply,zero_apply] at hn
  change S.σ t (pt p) (U i) + fderiv ℝ (S.σ t) (pt p) (U i) (pt p) = 0 at hn
  have hn' := congrArg (fun v => v ⬝ᵥ pt p) hn
  rw [add_dotProduct,shear_tangent ha (hm p),zero_add,zero_dotProduct] at hn'
  rw [trace3_apply,F.trace_eq,hn',add_zero] at he
  rw [source_gradient F ha ht hm,shape_gradient ha,Matrix.trace_fin_two]
  exact he

lemma codazzi_shear (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A)
    (ht : 0 < t) (hm : Geometry S t) (j : Fin 2) :
    sourceCodazzi U S t (pt p) j = ∑ i,
      covariantShape (block U (S.σ t (pt p))) (rawJet U (S.σ t) (pt p))
        (christoffel U S t (pt p)) i i j := by
  rw [sourceCodazzi,codazzi,gradient_trace F ha ht hm,sub_zero,
    source_gradient F ha ht hm,shape_gradient ha,source_shape F ha ht (hm p),shape_block F]
  apply Finset.sum_congr rfl
  intro i _
  have he (A B C : M2) :
      A + C * (t⁻¹ • (1:M2) + B) - (t⁻¹ • (1:M2) + B) * C = A + C * B - B * C := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_one]
    abel
  rw [covariantShape,he]
  rfl

end Mixed

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
