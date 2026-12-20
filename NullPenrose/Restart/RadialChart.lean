module

public import Mathlib

/-!
# Four-dimensional radial null charts in stereographic coordinates
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.RadialChart

noncomputable section

open Matrix Function Set Filter Topology
open scoped ContDiff


/-- Coordinates in the order affine radius, null label, and two
stereographic coordinates on the angular sphere. -/
abbrev Index := Fin 4
abbrev Point := Index → ℝ
abbrev Mat := Matrix Index Index ℝ

/-- The partial derivative in a coordinate direction. -/
def pd (i : Index) (f : Point → ℝ) (p : Point) := deriv (fun t => f (update p i t)) (p i)

/-- Round stereographic scale. -/
def σ (x z : ℝ) := 2 / (1 + x^2 + z^2)

theorem scale_pos (x z : ℝ) : 0 < σ x z := by unfold σ; positivity

theorem scale_x (x z : ℝ) :
    HasDerivAt (fun t => σ t z) (-x * σ x z ^ 2) x := by
  have hh := (hasDerivAt_const x (2:ℝ)).fun_div
    ((((hasDerivAt_id' x).fun_pow 2).const_add 1).add_const (z^2))
    (by positivity)
  convert hh using 1
  · rfl
  unfold σ
  rw [div_pow]
  ring

theorem scale_z (x z : ℝ) :
    HasDerivAt (fun t => σ x t) (-z * σ x z ^ 2) z := by
  have hh := (hasDerivAt_const z (2:ℝ)).fun_div
    (((hasDerivAt_id' z).fun_pow 2).const_add (1+x^2))
    (by positivity)
  convert hh using 1
  · rfl
  unfold σ
  rw [div_pow]
  ring

def metricTable (a h : ℝ) : Mat :=
  !![0,-1,0,0; -1,-a,0,0; 0,0,h,0; 0,0,0,h]

def dualTable (a h : ℝ) : Mat :=
  !![a,-1,0,0; -1,0,0,0; 0,0,h⁻¹,0; 0,0,0,h⁻¹]

theorem metricTable_inv {a h : ℝ} (hp : h ≠ 0) :
    (metricTable a h)⁻¹ = dualTable a h := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metricTable,dualTable,hp]

theorem metricTable_det (a h : ℝ) : (metricTable a h).det = -h ^ 2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three,metricTable,Fin.succAbove,Matrix.submatrix_apply]
  ring

def minkowski : Mat :=
  !![-1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]

def orthonormal (a b : ℝ) : Mat :=
  !![1,(a+1)/2,0,0; 1,(a-1)/2,0,0; 0,0,b,0; 0,0,0,b]

theorem minkowski_pullback (a b : ℝ) :
    (orthonormal a b)ᵀ * minkowski * orthonormal a b = metricTable a (b ^ 2) := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_four,transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [orthonormal,minkowski,metricTable] <;> ring

theorem orthonormal_det (a b : ℝ) : (orthonormal a b).det = -(b ^ 2) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three,orthonormal,Fin.succAbove,Matrix.submatrix_apply]
  ring


structure Profile where
  r : ℝ → ℝ
  a : ℝ → ℝ
  pos : ∀ s, 0 < r s
  smooth_r : ContDiff ℝ ∞ r
  smooth_a : ContDiff ℝ ∞ a

namespace Profile

variable (P : Profile)

def height (p : Point) := P.r (p 0)^2 * σ (p 2) (p 3)^2

def metric (p : Point) := metricTable (P.a (p 0)) (P.height p)

theorem height_pos (p : Point) : 0 < P.height p :=
  mul_pos (sq_pos_of_pos (P.pos _)) (sq_pos_of_pos (scale_pos _ _))

theorem signature (p : Point) :
    ∃ C : Mat, C.det ≠ 0 ∧ Cᵀ * minkowski * C = P.metric p := by
  let b := P.r (p 0) * σ (p 2) (p 3)
  have hp : 0 < b := mul_pos (P.pos _) (scale_pos _ _)
  refine ⟨orthonormal (P.a (p 0)) b,?_,?_⟩
  · rw [orthonormal_det]
    exact neg_ne_zero.mpr (pow_ne_zero _ hp.ne')
  · rw [minkowski_pullback,metric,height,mul_pow]

theorem dual (p : Point) :
    (P.metric p)⁻¹ = dualTable (P.a (p 0)) (P.height p) :=
  metricTable_inv (P.height_pos p).ne'

theorem determinant (p : Point) : (P.metric p).det = -(P.height p ^ 2) :=
  metricTable_det _ _

theorem volume (p : Point) : Real.sqrt |(P.metric p).det| = P.height p := by
  rw [P.determinant,abs_neg,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq (P.height_pos _).le]

theorem height_smooth : ContDiff ℝ ∞ P.height := by
  have hs : ContDiff ℝ ∞ (fun p : Point => σ (p 2) (p 3)) := by
    unfold σ
    exact contDiff_const.div (by fun_prop) (by intro; positivity)
  exact ((P.smooth_r.comp (contDiff_apply ℝ (fun _ : Index => ℝ) 0)).pow 2).mul (hs.pow 2)

theorem metric_smooth (i j : Index) :
    ContDiff ℝ ∞ (fun p => P.metric p i j) := by
  have ha := P.smooth_a.comp (contDiff_apply ℝ (fun _ : Index => ℝ) 0)
  have hb := P.height_smooth
  fin_cases i <;> fin_cases j <;> simp [metric,metricTable] <;> first
    | exact contDiff_const
    | exact hb
    | exact ha.neg

end Profile

end

end NullPenrose.ShearedFit.RN.RadialChart
