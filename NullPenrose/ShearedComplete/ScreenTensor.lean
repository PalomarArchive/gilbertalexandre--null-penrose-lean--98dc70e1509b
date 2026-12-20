module

public import NullPenrose.ShearedComplete.PolarComparison
public import NullPenrose.Characteristic.ShearedSeam

/-!
# Ambient representatives of screen tensors

All ambient formulas are evaluated on tangent blocks in the polar and
adapted frames. Sandwiching by the orthogonal projection permits
composition and differentiation without extending a frame off a generator.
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

namespace Tensor

/-- Tangential projection as a linear map. -/
def tangentMap (x : V3) : Endo :=
  ContinuousLinearMap.id ℝ V3 - (dotCLM x).smulRight x

lemma tangentMap_apply (x v : V3) : tangentMap x v = tproj x v := by
  simp [tangentMap, tproj, dotCLM]

def tangentPart (x : V3) (M : Endo) : Endo :=
  (tangentMap x).comp (M.comp (tangentMap x))

lemma tangentPart_apply (x : V3) (M : Endo) (v : V3) :
    tangentPart x M v = tproj x (M (tproj x v)) := by simp [tangentPart, tangentMap_apply]

def dual (M : Endo) : Endo := LinearMap.toContinuousLinearMap {
  toFun := Screen.trans M
  map_add' := fun u v => by ext i; simp [Screen.trans, dotProduct_add]
  map_smul' := fun c v => by ext i; simp [Screen.trans, dotProduct_smul]
}

lemma dual_apply (M : Endo) (v : V3) : dual M v = Screen.trans M v := rfl

lemma dual_dot (M : Endo) (v w : V3) :
    dual M v ⬝ᵥ w = M w ⬝ᵥ v := Screen.trans_dot _ _ _

def adjugate (x : V3) (M : Endo) : Endo :=
  tangentPart x (Screen.tr x M • ContinuousLinearMap.id ℝ V3 - M)

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞}
    {x : X → V3} {A : X → Endo}

lemma smooth_tangentPart (hx : ContDiff ℝ k x) (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (fun z => tangentPart (x z) (A z)) := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  simp only [tangentPart_apply]
  exact contDiff_tproj hx (hA.clm_apply (contDiff_tproj hx contDiff_const))

lemma smooth_dual (hA : ContDiff ℝ k A) : ContDiff ℝ k (fun z => dual (A z)) :=
  contDiff_clm_apply_iff.mpr fun _ => Screen.trans_smooth hA contDiff_const

lemma smooth_adjugate (hx : ContDiff ℝ k x) (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (fun z => adjugate (x z) (A z)) :=
  smooth_tangentPart hx (((Screen.tr_smooth hx hA).smul contDiff_const).sub hA)

end Smooth

section Frame

variable {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
include F

lemma unit (i j : Fin 2) : U j ⬝ᵥ U i = (1 : M2) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [F.hu, F.hv, F.huv, dotProduct_comm (U 1) (U 0)]

lemma block_tangentPart (M : Endo) : block U (tangentPart x M) = block U M := by
  ext i j
  have he : tproj x (U j) = U j := by simp [tproj, Screen.tangent F j]
  exact (congrArg (fun v => v ⬝ᵥ U i) (tangentPart_apply x M (U j))).trans
    (by rw [tproj_dot_tan (Screen.tangent F i), he]; rfl)

lemma block_adjugate (M : Endo) : block U (adjugate x M) = adj (block U M) := by
  rw [adjugate, block_tangentPart F]
  ext i j
  have ht : (Screen.tr x M • ContinuousLinearMap.id ℝ V3 - M) (U j) ⬝ᵥ U i =
      Screen.tr x M * (1 : M2) i j - M (U j) ⬝ᵥ U i := by
    simp [sub_dotProduct, smul_dotProduct, unit F]
  refine ht.trans ?_
  rw [Screen.tr_eq F]
  fin_cases i <;> fin_cases j <;> simp [adj, block]

omit F in
lemma block_dual (U : Fin 2 → V3) (M : Endo) : block U (dual M) = (block U M)ᵀ := by
  ext i j
  exact dual_dot _ _ _

lemma block_apply (M : Endo) {v : V3} (hv : v ⬝ᵥ x = 0) :
    project U (M v) = block U M *ᵥ project U v := by
  ext i
  conv_lhs => rw [F.decomp v]
  conv_rhs => rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [block, project, hv, add_dotProduct, smul_dotProduct]
  ring

lemma block_comp (M N : Endo) (hN : ∀ i, N (U i) ⬝ᵥ x = 0) :
    block U (M.comp N) = block U M * block U N := by
  ext i j
  exact congrFun (block_apply F M (hN j)) i

lemma block_projected (M : Endo) (v : V3) :
    project U (tangentPart x M v) = block U M *ᵥ project U v := by
  have h : ∀ w, project U (tproj x w) = project U w :=
    fun w => funext fun i => tproj_dot_tan (Screen.tangent F i) _
  rw [tangentPart_apply, h, block_apply F _ (tproj_tangent F.hxx v), h]

lemma project_tangent (v : V3) : project U (tproj x v) = project U v :=
  funext fun i => tproj_dot_tan (Screen.tangent F i) _

end Frame

end Tensor


end

end NullPenrose.ShearedFit
