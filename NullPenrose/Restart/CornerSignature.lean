module

public import NullPenrose.Restart.CornerSubsidiary
public import NullPenrose.Restart.PulseLorentzian

/-!
# A Lorentzian coframe for the reconstructed characteristic solution
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Signature

open RadialChart (minkowski)

abbrev Spatial := Matrix Axis Axis ℝ

def completion (a : ℝ) (w : Space) (U : Spatial) : Mat :=
  Matrix.of <| Fin.cases (Fin.cases a w)
    (fun i => Fin.cases 0 (U i))

def congruent (a : ℝ) (w : Space) (U : Spatial) : Mat :=
  (completion a w U)ᵀ * minkowski * completion a w U

theorem component (a : ℝ) (w : Space) (U : Spatial) (i j : Index) :
    congruent a w U i j = -completion a w U 0 i * completion a w U 0 j +
      ∑ k : Axis, completion a w U k.succ i * completion a w U k.succ j := by
  simp only [congruent,Matrix.mul_apply,transpose_apply,Fin.sum_univ_four,
    Fin.sum_univ_three]
  norm_num [minkowski]
  ring

theorem zero_zero (a : ℝ) (w : Space) (U : Spatial) :
    congruent a w U 0 0 = -a^2 := by
  simp [component,completion,pow_two]

theorem zero_succ (a : ℝ) (w : Space) (U : Spatial) (i : Axis) :
    congruent a w U 0 i.succ = -a * w i := by
  simp [component,completion]

theorem succ_zero (a : ℝ) (w : Space) (U : Spatial) (i : Axis) :
    congruent a w U i.succ 0 = -a * w i := by
  simp [component,completion,mul_comm]

theorem succ_succ (a : ℝ) (w : Space) (U : Spatial) (i j : Axis) :
    congruent a w U i.succ j.succ = -w i * w j + (Uᵀ * U) i j := by
  simp [component,completion,Matrix.mul_apply]

open scoped MatrixOrder in
theorem gram {S : Coeff} (hs : Symmetric S) (hp : Positive S) (w : Space) :
    ∃ U : Spatial, ∀ i j, (Uᵀ * U) i j = S i j + w i * w j := by
  let A : Spatial := Matrix.of S
  have ha : A.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
    · ext i j
      simp [A,hs j i]
    intro x
    have h := hp.nonneg x
    convert h using 1
    simp only [dotProduct,mulVec,A,of_apply,Pi.star_apply,star_trivial,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hb := ha.add (Matrix.posSemidef_vecMulVec_self_star w)
  obtain ⟨U,hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  refine ⟨U,fun i j => ?_⟩
  have he : star U = Uᵀ := by ext; simp
  rw [he] at hu
  rw [← hu]
  simp [A,vecMulVec]

theorem root {A : Symbol} (hs : ∀ i j, A i j = A j i) (hc : Robust 1 A) :
    ∃ U : Mat, Uᵀ * minkowski * U = Matrix.of (transform 1 A) := by
  have ha : 0 < lapse 1 A := by linarith [hc.1.1]
  let a := Real.sqrt (lapse 1 A)
  have h₀ : a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  let w : Space := fun i => -(transform 1 A 0 i.succ)/a
  obtain ⟨U,hU⟩ := gram (section_symmetric 1 hs) hc.2 w
  have hw (i : Axis) : -a * w i = transform 1 A 0 i.succ := by
    rw [show w i = -(transform 1 A 0 i.succ)/a from rfl,neg_mul,
      mul_div_cancel₀ _ h₀,neg_neg]
  refine ⟨completion a w U,?_⟩
  change congruent a w U = _
  ext i j
  rw [Matrix.of_apply]
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [zero_zero,Real.sq_sqrt ha.le,lapse,neg_neg]
  · exact (zero_succ a w U _).trans (hw _)
  · rw [succ_zero,hw,transform_symmetric 1 hs]
  rw [succ_succ,hU,sectionMatrix]
  ring

def change : Mat := Matrix.of fun i j => coords (slope 1 i) j

theorem change_eq : change = !![1,1,0,0;1,-1,0,0;0,0,1,0;0,0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [change,coords,slopeV,slopeU,
    show slope 1 2 = step 1 from by simpa using slopeX 1 0,
    show slope 1 3 = step 2 from by simpa using slopeX 1 1,time,step]
  all_goals simp only [Fin.cases_succ,show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,show (3 : Fin 4) = (2 : Fin 3).succ from rfl]; simp

theorem change_unit : IsUnit (change.det) := by
  rw [change_eq,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three,Fin.succAbove,Matrix.submatrix_apply]

theorem transform_congruence (A : Mat) :
    Matrix.of (transform 1 (fun i j => A i j)) = changeᵀ * A * change := by
  ext i j
  simp only [Matrix.mul_apply,transpose_apply,Matrix.of_apply,transform,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [change,Matrix.of_apply]
    ring

theorem invert_minkowski : minkowski⁻¹ = minkowski := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_four,minkowski,Matrix.one_apply]

theorem cancel {A U : Mat} (he : Uᵀ * minkowski * U = changeᵀ * A * change) :
    (U * change⁻¹)ᵀ * minkowski * (U * change⁻¹) = A := by
  have hc := Matrix.mul_nonsing_inv change change_unit
  have ht : change⁻¹ᵀ * changeᵀ = 1 := by rw [← transpose_mul,hc,transpose_one]
  rw [transpose_mul,Matrix.mul_assoc change⁻¹ᵀ,
    Matrix.mul_assoc change⁻¹ᵀ,← Matrix.mul_assoc (Uᵀ * minkowski),he,
    Matrix.mul_assoc (changeᵀ * A),hc,mul_one,← Matrix.mul_assoc,ht,one_mul]

theorem frame {g : Mat} (hu : IsUnit g) (hs : gᵀ = g)
    (h : Robust 1 (fun i j => g⁻¹ i j)) : Lorentzian g := by
  have hi : g⁻¹ᵀ = g⁻¹ := by rw [Matrix.transpose_nonsing_inv,hs]
  have ht : ∀ i j, g⁻¹ i j = g⁻¹ j i := fun i j => congrFun (congrFun hi j) i
  obtain ⟨U,hU⟩ := root ht h
  rw [transform_congruence] at hU
  let Y := U * change⁻¹
  have he : Yᵀ * minkowski * Y = g⁻¹ := cancel hU
  let _ := hu.invertible
  have hy : (Y⁻¹ᵀ)ᵀ * minkowski * Y⁻¹ᵀ = g := by
    have hh := congrArg (fun M : Mat => M⁻¹) he
    simp only [Matrix.mul_inv_rev,Matrix.inv_inv_of_invertible,invert_minkowski,
      ← Matrix.transpose_nonsing_inv,← Matrix.mul_assoc] at hh
    rw [transpose_transpose]
    exact hh
  refine ⟨Y⁻¹ᵀ, ?_, hy⟩
  have hg := ((Matrix.isUnit_iff_isUnit_det g).mp hu).ne_zero
  intro hz
  apply hg
  rw [← hy,det_mul,hz,mul_zero]

end Signature

end Chart

end

end NullPenrose.Characteristic.Goursat
