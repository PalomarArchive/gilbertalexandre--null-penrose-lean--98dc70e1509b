module

public import NullPenrose.Uniformization.GlobalCompactification

/-!
# The angular derivative in both charts

Each coordinate derivative spans the actual tangent plane. The
compactified inverse has the expected derivative in the finite chart
and acts by an ordinary complex similarity at the omitted pole.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Complex
open CK.Chart (point point_unit den B C speed)

/-- Euclidean real pairing on the complex coordinate plane. -/
def planeDot (u v : ℂ) := u.re * v.re + u.im * v.im

lemma dot_mul (a u v : ℂ) : planeDot (a*u) (a*v) = ‖a‖^2 * planeDot u v := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,planeDot,mul_re,mul_im]
  ring

lemma dot_dpoint (z u v : ℂ) :
    fderiv ℝ point z u ⬝ᵥ fderiv ℝ point z v = speed z * planeDot u v :=
  dpoint_dot _ _ _

lemma dpoint_onto (z : ℂ) {v : V3} (hv : v ⬝ᵥ point z = 0) :
    ∃ u : ℂ, fderiv ℝ point z u = v := by
  refine ⟨⟨v ⬝ᵥ B z, v ⬝ᵥ C z⟩,?_⟩
  have he := DFunLike.congr_fun (frame_identity z) v
  simp only [add_apply,smul_apply,rankOne_apply,hv,zero_smul,zero_add,
    ContinuousLinearMap.id_apply] at he
  rw [dpoint]
  exact he

def reflection : End3 :=
  LinearMap.toContinuousLinearMap {
    toFun := flip
    map_add' u v := by ext i; fin_cases i <;> simp [flip,add_comm]
    map_smul' c u := by ext i; fin_cases i <;> simp [flip] }

lemma dother (z u : ℂ) :
    fderiv ℝ other z u = flip (fderiv ℝ point z u) := by
  change fderiv ℝ (reflection ∘ point) z u = _
  rw [fderiv_comp _ reflection.differentiableAt (Chart.diff_point _),reflection.fderiv]
  rfl

lemma dot_dother (u v : ℂ) :
    fderiv ℝ other 0 u ⬝ᵥ fderiv ℝ other 0 v = 4 * planeDot u v := by
  rw [dother,dother,flip_dot,dot_dpoint]
  norm_num [speed,den]

lemma dother_onto {v : V3} (hv : v ⬝ᵥ pt north = 0) :
    ∃ u : ℂ, fderiv ℝ other 0 u = v := by
  have hh : flip v ⬝ᵥ point 0 = 0 := by
    rw [← flip_dot,flip_flip]
    rw [← other_zero] at hv
    exact hv
  obtain ⟨u,h⟩ := dpoint_onto 0 hh
  exact ⟨u,by rw [dother,h,flip_flip]⟩


namespace Coordinate

variable {m k : ℕ} {D : Plane m} (P : Coordinate D k) (hk : 1 ≤ k)

lemma relabel_point (z : ℂ) :
    P.relabel hk (point z) = point ((P.homeomorph hk).symm z) := compactify_point _ _

lemma relabel_north : P.relabel hk (pt north) = pt north := compactify_north _

lemma relabel_dpoint (z u : ℂ) :
    fderiv ℝ (P.relabel hk) (point z) (fderiv ℝ point z u) =
      fderiv ℝ point ((P.homeomorph hk).symm z)
        (fderiv ℝ (P.homeomorph hk).symm z u) := by
  have hn : (k:WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have he : P.relabel hk ∘ point = point ∘ (P.homeomorph hk).symm := funext (P.relabel_point hk)
  have hd := congrArg (fun f => fderiv ℝ f z) he
  change fderiv ℝ (P.relabel hk ∘ point) z =
    fderiv ℝ (point ∘ (P.homeomorph hk).symm) z at hd
  rw [fderiv_comp _ ((P.relabel_smooth hk).differentiable hn _) (Chart.diff_point _),
    fderiv_comp _ (Chart.diff_point _) ((P.inverse_smooth hk).differentiable hn _)] at hd
  exact DFunLike.congr_fun hd u

lemma relabel_dother (u : ℂ) :
    fderiv ℝ (P.relabel hk) (pt north) (fderiv ℝ other 0 u) =
      fderiv ℝ other 0 (u * P.a) := by
  let g := (P.homeomorph hk).symm
  have hn : (k:WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hd : fderiv ℝ (P.relabel hk ∘ other) 0 =
      fderiv ℝ (other ∘ reciprocal g) 0 := (at_pole (P.inverse_far hk)).fderiv_eq
  have hi := P.inverse_asymptotic hk
  have hr : DifferentiableAt ℝ (reciprocal g) 0 :=
    (reciprocal_deriv hi (inv_ne_zero P.regular)).differentiableAt.restrictScalars ℝ
  rw [fderiv_comp _ ((P.relabel_smooth hk).differentiable hn _)
    (other_smooth.differentiable (by simp) _),
    fderiv_comp _ (other_smooth.differentiable (by simp) _) hr,reciprocal_zero,
    other_zero] at hd
  have h := DFunLike.congr_fun hd u
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    reciprocal_linear hi (inv_ne_zero P.regular),inv_inv] at h
  exact h

end Coordinate

end

end NullPenrose.Uniformization.Global
