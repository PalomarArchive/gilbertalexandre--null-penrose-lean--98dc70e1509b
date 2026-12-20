module

public import NullPenrose.Uniformization.FGLabelMeasure
public import NullPenrose.Uniformization.FGSchwarzschild

/-!
# Area radius from the pulled-back two-metric

The screen metric is measured by the Gram matrix of the physical coframe.
In the two pulled-back axes its determinant multiplies by the square of
the oriented sky Jacobian. Two square roots recover the radial law used
by the comparison of common affine generators.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


open NullPenrose.ShearedFit.Tensor AngularFlow
namespace Geometry

def gramDet (x : Sph) (Q : Endo) : ℝ := Screen.det (pt x) (tangentPart (pt x) Q)

lemma gramDet_aux : ContDiff ℝ 1 (fun z : V3 × Endo => Screen.det z.1 (tangentPart z.1 z.2)) :=
  Screen.det_smooth (x := Prod.fst) (A := fun z => tangentPart z.1 z.2)
    contDiff_fst (smooth_tangentPart (x := Prod.fst) (A := Prod.snd) contDiff_fst contDiff_snd)

lemma gramDet_cont : Continuous (fun p : Sph × Endo => gramDet p.1 p.2) := by
  have hg : Continuous (fun p : Sph × Endo => (pt p.1,p.2)) :=
    (continuous_pt.comp continuous_fst).prodMk continuous_snd
  simpa only [Function.comp_def,gramDet] using gramDet_aux.continuous.comp hg

lemma split {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
    (a : V3) (h : a ⬝ᵥ x = 0) :
    a = (a ⬝ᵥ U 0) • U 0 + (a ⬝ᵥ U 1) • U 1 := by
  simpa only [h,zero_smul,add_zero] using F.decomp a

def components (U A : Fin 2 → V3) : M2 := Matrix.of fun i j => A j ⬝ᵥ U i

lemma block_components {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
    (Q : Endo) (A : Fin 2 → V3) (h : ∀ i, A i ⬝ᵥ x = 0) :
    block A Q = (components U A)ᵀ * block U Q * components U A := by
  ext i j
  change Q (A j) ⬝ᵥ A i = _
  conv_lhs => rw [split F _ (h j),split F _ (h i)]
  simp only [map_add,map_smul,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
    smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two,transpose_apply,components,block,Matrix.of_apply]
  ring

lemma det_components {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
    (A : Fin 2 → V3) (h : ∀ i, A i ⬝ᵥ x = 0) :
    (components U A).det = triple (A 0) (A 1) x := by
  have h₀ : triple (U 0) (U 1) x = 1 := by rw [oriented_triple,F.hx,F.hxx]
  have h₁ : triple (U 1) (U 0) x = -1 := by rw [triple_swap12,h₀]
  have h₂ (a : V3) : triple a a x = 0 := by simp only [triple_apply]; ring
  have hadd (u v w : V3) : triple (u+v) w x = triple u w x + triple v w x :=
    add_dotProduct _ _ _
  conv_rhs =>
    arg 1
    rw [split F _ (h 0)]
  conv_rhs =>
    arg 2
    rw [split F _ (h 1)]
  simp only [Matrix.det_fin_two,components,Matrix.of_apply,hadd,triple_add_mid,
    triple_smul_left,triple_smul_mid,h₀,h₁,h₂]
  ring

lemma det_tangent (x : Sph) (Q : Endo) (A : Fin 2 → V3) (h : ∀ i, A i ⬝ᵥ pt x = 0) :
    (block A Q).det = triple (A 0) (A 1) (pt x) ^ 2 * gramDet x Q := by
  obtain ⟨u,v,hf⟩ := CK.frame_at (pt_dot_self x)
  let U := ![u,v]
  have F : Frame (U 0) (U 1) (pt x) := hf
  rw [block_components F Q A h,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    det_components F A h,gramDet,det_block F]
  ring

def pulledAxes (f : Diffeo) (w : ℝ × ℝ) (i : Fin 2) : V3 :=
  fderiv ℝ f.F (nVec w.1 w.2) (axes w i)

lemma pulledAxes_tangent (f : Diffeo) (w : ℝ × ℝ) (i : Fin 2) :
    pulledAxes f w i ⬝ᵥ pt (f.φ (skyPt w)) = 0 := by
  rw [dotProduct_comm]
  exact f.tangent _ _ ((dotProduct_comm _ _).trans (Screen.tangent (axes_frame w) i))

lemma pulled_det (f : Diffeo) (w : ℝ × ℝ) (Q : Endo) :
    (block (pulledAxes f w) Q).det =
      f.jacobian (pt (skyPt w)) ^ 2 * gramDet (f.φ (skyPt w)) Q := by
  rw [det_tangent _ _ _ (pulledAxes_tangent f w),f.jacobian_apply (skyPt w) (axes_frame w),f.f_eq]
  rfl

def radius (x : Sph) (Q : Endo) : ℝ := Real.sqrt (Real.sqrt (gramDet x Q))

lemma radius_cont : Continuous (fun p : Sph × Endo => radius p.1 p.2) :=
  gramDet_cont.sqrt.sqrt

/-- The pulled-back two-metric determines the transformed optical radius.
This uses only the metric on a tangent plane. -/
theorem ray_of_pullback (S : Physical) {f : Diffeo} (hf : f.Oriented)
    (w : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X w).T) (Q : Endo)
    (he : (E (S.X w) s)ᵀ * E (S.X w) s = block (pulledAxes f w) Q) :
    ray S (skyPt w) s = hf.measure (pt (skyPt w)) * radius (f.φ (skyPt w)) Q := by
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_transpose,← S.q_det w hs,pulled_det] at hd
  have h₁ := Real.sqrt_sq (S.q_pos (s,nVec w.1 w.2)).le
  rw [sq,hd,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hf (skyPt w)).le] at h₁
  rw [ray,pt_skyPt,← h₁,Real.sqrt_mul (hf _).le,← hf.measure_eq]
  rfl

end Geometry
end Rest

end NullPenrose.Uniformization.FG
end
