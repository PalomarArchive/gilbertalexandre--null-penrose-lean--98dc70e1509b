module

public import NullPenrose.ShearedComplete.ExteriorDelay

/-!
# First-order equation for the fitted field without an angular frame singularity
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


namespace Exterior

def jetMap (x p : V3) (F : Endo) (u : ℝ) : Endo :=
  u • ContinuousLinearMap.id ℝ V3 - (tangentMap x).comp F - (dotCLM p).smulRight x

lemma jetMap_apply (x p : V3) (F : Endo) (u : ℝ) (v : V3) :
    jetMap x p F u v = u • v - tproj x (F v) - (v ⬝ᵥ p) • x := by
  simp [jetMap,tangentMap_apply,dotCLM]

lemma jetMap_smooth {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : V3 × V3 × Endo × ℝ => jetMap z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  simp only [jetMap_apply]
  exact ((contDiff_snd.snd.snd.smul contDiff_const).sub
    (contDiff_tproj contDiff_fst (contDiff_snd.snd.fst.clm_apply contDiff_const))).sub
      ((contDiff_dot contDiff_const contDiff_snd.fst).smul contDiff_fst)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {F : V3 → Endo}

lemma Realized.jet_block (h : Realized S Z)
    (hf : ∀ ω, block (axes ω) (F (sky ω)) = (S.X ω).intercept) (ω : Angle) :
    block (Z.basis ω) (fderiv ℝ Z.b (sky ω)) =
      c θ Z.a (Z.y (sky ω)) • (1:M2) - block (Z.basis ω) (F (sky ω)) := by
  have he : block (Z.basis ω) (F (sky ω)) = ((S.X ω).rotated (Z.angle ω)).intercept := by
    rw [show Z.basis ω = Turn.basis (Z.angle ω) (axes ω) from rfl,
      Turn.block_basis,hf,D3Ray.intercept,Turn.matrix_ofPM]
    rfl
  rw [he,intercept h,Z.d_sq,sub_sub_cancel]
  ext i j
  exact (Hadapt_apply Z.b ω.1 ω.2 i j).symm


lemma jet_basis {x : V3} {U : Fin 2 → V3} (h : Frame (U 0) (U 1) x)
    {b : V3 → V3} (ht : ∀ x ∈ S2, b x ⬝ᵥ x = 0) (hd : DifferentiableAt ℝ b x)
    {A : Endo} {u : ℝ}
    (he : block U (fderiv ℝ b x) = u • (1:M2) - block U A) (j : Fin 2) :
    fderiv ℝ b x (U j) = jetMap x (b x) A u (U j) := by
  have hu (i) : U i ⬝ᵥ x = 0 := by fin_cases i; exact h.hux; exact h.hvx
  have hj : U j ⬝ᵥ U j = 1 := by fin_cases j; exact h.hu; exact h.hv
  have hc (i) :
      fderiv ℝ b x (U j) ⬝ᵥ U i = jetMap x (b x) A u (U j) ⬝ᵥ U i := by
    rw [jetMap_apply,sub_dotProduct,sub_dotProduct,smul_dotProduct,
      tproj_dot_tan (hu i),smul_dotProduct,dotProduct_comm x,hu i,smul_eq_mul,
      smul_eq_mul,mul_zero,sub_zero]
    rw [← block_identity h] at he
    exact congrFun (congrFun he i) j
  have hn := tangent_deriv ht hd h.hxx hj ((dotProduct_comm _ _).trans (hu j))
  have hn' : fderiv ℝ b x (U j) ⬝ᵥ x = jetMap x (b x) A u (U j) ⬝ᵥ x := by
    rw [jetMap_apply,hn,sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,
      hu j,tproj_tangent h.hxx,h.hxx,dotProduct_comm]
    simp
  exact (h.decomp _).trans (by rw [hc 0,hc 1,hn']; exact (h.decomp _).symm)


lemma Realized.jet_tangent (h : Realized S Z)
    (hf : ∀ ω, block (axes ω) (F (sky ω)) = (S.X ω).intercept)
    {x : V3} (hx : x ∈ S2) {v : V3} (hv : v ⬝ᵥ x = 0) :
    fderiv ℝ Z.b x v = jetMap x (Z.b x) (F x) (c θ Z.a (Z.y x)) v := by
  obtain ⟨φ,ψ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  let ω : Angle := (φ,ψ)
  have hu : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame Z.b φ ψ
  have he := jet_basis hu Z.htan (Z.hb.differentiable (by norm_num) _) (h.jet_block hf ω)
  have hd := hu.decomp v
  rw [show v ⬝ᵥ sky ω = 0 from hv,zero_smul,add_zero] at hd
  change fderiv ℝ Z.b (sky ω) v = jetMap (sky ω) (Z.b (sky ω)) (F (sky ω))
    (c θ Z.a (Z.y (sky ω))) v
  rw [hd,map_add,map_add,map_smul,map_smul,map_smul,map_smul,he,he]

end Exterior

end RN


end

end NullPenrose.ShearedFit
