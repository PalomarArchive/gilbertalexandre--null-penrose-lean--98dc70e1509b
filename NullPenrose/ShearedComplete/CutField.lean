module

public import NullPenrose.ShearedComplete.CutProfile

/-!
# # Intrinsic representative of the limiting Maxwell profile

The radiative covector is divided by the coframe using its actual
adjugate. Pullback through the tensor block recovers the tangential
covector. No choice of polar frame is used in the sky field.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace Radiation.Cut

def vector (A : Radiation) (S : D3Smooth) (s : ℝ) (x : V3) :=
  (1 / area S (s,x)) • tangentPart x (dual (S.B.C S.u s x)) (A.star (s,x))

def pull (S : D3Smooth) (s : ℝ) (x : V3) :=
  dual (Tensor.adjugate x (S.B.C S.u s x))

variable (A : Radiation) (S : D3Smooth) (ω : Angle) {s : ℝ}

lemma vector_tangent (s : ℝ) : vector A S s (sky ω) ⬝ᵥ sky ω = 0 := by
  rw [vector,smul_dotProduct,tangentPart_apply,tproj_tangent (show sky ω ⬝ᵥ sky ω = 1 from nVec_dot_self _ _),smul_zero]

lemma project_vector (hs : 0 ≤ s) :
    project (axes ω) (vector A S s (sky ω)) =
      RN.displacement ((S.X ω).M s) (project (axes ω) (A.star (s,sky ω))) := by
  have F : Frame (axes ω 0) (axes ω 1) (sky ω) := axes_frame ω
  rw [vector,area_eq S ω hs,project_smul,block_projected F,block_dual,
    (S.realize ω s hs).1,RN.displacement,(S.X ω).M_det,P_eq]
  have hc (M : M2) : (adj M)ᵀ = cof M := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hc]

lemma field_re (hs : 0 ≤ s) :
    (field A S ω s).re = vector A S s (sky ω) ⬝ᵥ axes ω 1 := by
  have h := congrFun (project_vector A S ω hs) 1
  simp only [RN.displacement,Pi.smul_apply,smul_eq_mul,project] at h
  rw [field,epsilon,h]
  ring


lemma field_im (hs : 0 ≤ s) :
    (field A S ω s).im = -(vector A S s (sky ω) ⬝ᵥ axes ω 0) := by
  have h := congrFun (project_vector A S ω hs) 0
  simp only [RN.displacement,Pi.smul_apply,smul_eq_mul,project] at h
  rw [field,epsilon,h]
  ring

lemma decomposition (hs : 0 ≤ s) :
    vector A S s (sky ω) = (-(field A S ω s).im) • axes ω 0 +
      (field A S ω s).re • axes ω 1 := by
  rw [field_re A S ω hs,field_im A S ω hs,neg_neg]
  have h := (axes_frame ω).decomp (vector A S s (sky ω))
  change _ = _ + (vector A S s (sky ω) ⬝ᵥ sky ω) • sky ω at h
  rwa [vector_tangent,zero_smul,add_zero] at h

lemma norm_identity (hs : 0 ≤ s) :
    vector A S s (sky ω) ⬝ᵥ vector A S s (sky ω) = Complex.normSq (field A S ω s) := by
  conv_lhs => rhs; rw [decomposition A S ω hs]
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,
    ← field_re A S ω hs,← neg_neg (vector A S s (sky ω) ⬝ᵥ axes ω 0),
    ← field_im A S ω hs,Complex.normSq_apply]
  ring


lemma undo {M : M2} (h : 0 < M.det) (v : Plane) :
    Mᵀ *ᵥ RN.displacement M v = v := by
  ext i
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]
    exact h.ne'
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.transpose_apply]
  fin_cases i <;> simp [RN.displacement,P,Matrix.det_fin_two]
    <;> field_simp <;> ring

lemma project_pull (hs : 0 ≤ s) :
    project (axes ω) (pull S s (sky ω) (vector A S s (sky ω))) =
      project (axes ω) (A.star (s,sky ω)) := by
  have F : Frame (axes ω 0) (axes ω 1) (sky ω) := axes_frame ω
  have hd : 0 < ((S.X ω).M s).det := by rw [(S.X ω).M_det]; exact (S.X ω).ρ_pos hs
  rw [pull,block_apply F _ (vector_tangent A S ω s),block_dual,block_adjugate F,
    (S.realize ω s hs).1,adj_adj,project_vector A S ω hs,undo hd]


lemma area_pos {x : V3} (hx : x ∈ S2) (hs : 0 ≤ s) : 0 < area S (s,x) := by
  obtain ⟨φ,ψ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [show nVec φ ψ = sky (φ,ψ) from rfl,area_eq S (φ,ψ) hs]
  exact (S.X (φ,ψ)).ρ_pos hs

lemma vector_smooth {x : V3} (hx : x ∈ S2) (hs : 0 ≤ s) (h : ContDiff ℝ 2 A.star) :
    ContDiffAt ℝ 2 (vector A S s) x := by
  have hf : ContDiff ℝ 2 (S.B.C S.u s) :=
    (S.B.C_smooth S.delay).comp (contDiff_const.prodMk contDiff_id)
  have hw : ContDiff ℝ 2 (fun y => A.star (s,y)) :=
    h.comp (contDiff_const.prodMk contDiff_id)
  have hd : ContDiff ℝ 2 (fun y => area S (s,y)) := Screen.det_smooth contDiff_id hf
  exact (contDiffAt_const.div hd.contDiffAt (area_pos S hx hs).ne').smul
    (((smooth_tangentPart contDiff_id (smooth_dual hf)).clm_apply hw).contDiffAt)


lemma field_norm_tends {w : ℕ → Angle} (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω)))
    (h : ContDiff ℝ 2 A.star) (hs : 0 ≤ s) :
    Tendsto (fun n => ‖field A S (w n) s‖) atTop (𝓝 ‖field A S ω s‖) := by
  have hv := (vector_smooth A S (show sky ω ∈ S2 from nVec_dot_self _ _) hs h).continuousAt.tendsto.comp hw
  have hu : Continuous (fun v : V3 => v ⬝ᵥ v) := continuous_id.dotProduct continuous_id
  have ht := ((hu.tendsto _).comp hv).sqrt
  simpa only [Function.comp_def,norm_identity A S _ hs,← Complex.norm_def] using ht

lemma trial_tends {w : ℕ → Angle} (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω)))
    (h : ContDiff ℝ 2 A.star) (θ : Voltage) (a : ℝ) :
    Tendsto (fun n => trial A S θ a (w n)) atTop (𝓝 (trial A S θ a ω)) := by
  have hv := (field_norm_tends A S ω hw h le_rfl).pow 2
  simp only [trial,impactValue,Complex.normSq_eq_norm_sq]
  split
  · exact tendsto_const_nhds
  exact (hv.const_mul _).div_const _

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
