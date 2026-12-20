module

public import NullPenrose.Restart.RadialRicci

/-!
# Source-free Maxwell field and stress tensor in a radial chart
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.RadialChart

noncomputable section

open Matrix Function Set Filter Topology
open scoped ContDiff


/-- The oriented coordinate symbol as an alternating determinant. -/
def alternating (i j k l : Index) := Matrix.det (Matrix.of fun a b : Index =>
  if ![i,j,k,l] a = b then (1:ℝ) else 0)

def raised (g F : Mat) := g⁻¹ * F * (g⁻¹)ᵀ

/-- Hodge dual on two-forms for the orientation ds ∧ dy ∧ dx ∧ dz. -/
def hodge (g F : Mat) : Mat := Matrix.of fun i j => Real.sqrt |g.det| / 2 *
  ∑ k, ∑ l, alternating i j k l * raised g F k l

def Closed (F : Point → Mat) : Prop :=
  ∀ p i j k, pd i (fun q => F q j k) p + pd j (fun q => F q k i) p +
    pd k (fun q => F q i j) p = 0

/-- Twice the standard trace-free quadratic Maxwell tensor, using the
normalization of the null constraints. -/
def stress (g F : Mat) :=
  (2:ℝ) • (F * g⁻¹ * Fᵀ - ((∑ i, ∑ j, F i j * raised g F i j) / 4) • g)

def electricTable (e : ℝ) : Mat :=
  !![0,e,0,0; -e,0,0,0; 0,0,0,0; 0,0,0,0]

def magneticTable (b : ℝ) : Mat :=
  !![0,0,0,0; 0,0,0,0; 0,0,0,b; 0,0,-b,0]

theorem raised_electric (a e : ℝ) {h : ℝ} (hp : h ≠ 0) :
    raised (metricTable a h) (electricTable e) = electricTable (-e) := by
  rw [raised,metricTable_inv hp]
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_four,transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [dualTable,electricTable]
  ring

set_option maxHeartbeats 1800000 in
theorem hodge_electric (a e : ℝ) {h : ℝ} (hp : 0 < h) :
    hodge (metricTable a h) (electricTable e) = magneticTable (-e*h) := by
  ext i j
  simp only [hodge,of_apply,metricTable_det,abs_neg,abs_of_nonneg (sq_nonneg h),Real.sqrt_sq hp.le,
    Fin.sum_univ_four,raised_electric _ _ hp.ne']
  simp [electricTable]
  unfold alternating
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_succ_row_zero (n := 3),
    Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply,of_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.succAbove,magneticTable] <;> ring

theorem stress_electric (a e : ℝ) {h : ℝ} (hp : h ≠ 0) :
    stress (metricTable a h) (electricTable e) =
      !![0,e^2,0,0; e^2,a*e^2,0,0; 0,0,h*e^2,0; 0,0,0,h*e^2] := by
  rw [stress,raised_electric _ _ hp,metricTable_inv hp]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_four,transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [metricTable,dualTable,electricTable] <;> ring


set_option maxHeartbeats 900000 in
theorem closed_electric (e : ℝ → ℝ) :
    Closed (fun q => electricTable (e (q 0))) := by
  intro p i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [electricTable,pd,deriv.fun_neg]

set_option maxHeartbeats 900000 in
theorem closed_magnetic (b : ℝ → ℝ → ℝ) :
    Closed (fun q => magneticTable (b (q 2) (q 3))) := by
  intro p i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [magneticTable,pd,deriv.fun_neg]

namespace Profile

variable (P : Profile) (Q : ℝ)

def field (p : Point) := electricTable (Q / P.r (p 0)^2)

theorem field_skew (p : Point) : (P.field Q p)ᵀ = -P.field Q p := by
  ext i j
  simp only [transpose_apply,Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [field,electricTable]

theorem field_smooth (i j : Index) : ContDiff ℝ ∞ (fun p => P.field Q p i j) := by
  have hr := P.smooth_r.comp (contDiff_apply ℝ (fun _ : Index => ℝ) 0)
  have he : ContDiff ℝ ∞ (fun p : Point => Q / P.r (p 0)^2) :=
    contDiff_const.div (hr.pow 2) fun p => pow_ne_zero _ (P.pos _).ne'
  fin_cases i <;> fin_cases j <;> simp [field,electricTable] <;> first
    | exact contDiff_const
    | exact he
    | exact he.neg

theorem field_dual (p : Point) :
    hodge (P.metric p) (P.field Q p) = magneticTable (-Q * σ (p 2) (p 3)^2) := by
  rw [metric,field,hodge_electric _ _ (P.height_pos p)]
  have hp := P.pos (p 0)
  congr 1
  rw [height]
  field_simp

theorem maxwell : Closed (P.field Q) ∧ Closed (fun p => hodge (P.metric p) (P.field Q p)) := by
  refine ⟨closed_electric (fun s => Q / P.r s ^ 2),?_⟩
  simp only [P.field_dual]
  exact closed_magnetic (fun x z => -Q * σ x z ^ 2)

theorem maxwell_stress (p : Point) :
    stress (P.metric p) (P.field Q p) =
      let e := (Q / P.r (p 0)^2)^2
      !![0,e,0,0; e,P.a (p 0)*e,0,0; 0,0,P.height p*e,0; 0,0,0,P.height p*e] :=
  stress_electric _ _ (P.height_pos p).ne'

end Profile

end

end NullPenrose.ShearedFit.RN.RadialChart
