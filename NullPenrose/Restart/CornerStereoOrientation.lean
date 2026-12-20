module

public import NullPenrose.Restart.CornerStereoAxes

/-!
# Orientation and angular area

Differentiation of the ambient event identity compares the two oriented
spherical frames. The resulting Jacobian determinant is exactly the
ratio of the round stereographic area densities.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix

variable {i j k : Bool} {p : Spacetime}

open Pulse.Development
open RadialChart (Mat Index Event)


open GaugeData.Leg
open Finset

variable {u v : Index} {g g' : Spacetime → Mat} {a a' : Spacetime → Spacetime}

def sphereFrame (i : Bool) (p : Spacetime) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![(RadialChart.chart (pole i) p).2.2,
    (fderiv ℝ (RadialChart.chart (pole i)) p (Pi.single 2 (1:ℝ))).2.2,
    (fderiv ℝ (RadialChart.chart (pole i)) p (Pi.single 3 (1:ℝ))).2.2]

def frameChange (J : Mat) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,0,0;0,J 2 2,J 3 2;0,J 2 3,J 3 3]

theorem applied_angular (h : p ∈ domain i j) {r : Index} (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) :
    fderiv ℝ (Φ i j) p (Pi.single r 1) =
      jacMat (Φ i j) p 2 r • (Pi.single 2 1 : Spacetime) +
      jacMat (Φ i j) p 3 r • (Pi.single 3 1 : Spacetime) := by
  have hx : Axes 0 1 := Or.inr ⟨rfl,rfl⟩
  rw [fderiv_single_eq_sum ((smooth h).differentiableAt (by simp)),
    Fin.sum_univ_four,hx.jac_row,hx.flip.jac_row]
  simp [hr₀,hr₁]

theorem sphereFrame_change (h : p ∈ domain i j) :
    sphereFrame i p = frameChange (jacMat (Φ i j) p) * sphereFrame j (Φ i j p) := by
  have h₂ := d_event h (Pi.single 2 1)
  have h₃ := d_event h (Pi.single 3 1)
  rw [applied_angular h (by decide) (by decide),map_add,map_smul,map_smul] at h₂ h₃
  ext a b
  fin_cases a
  · simp [sphereFrame,frameChange,Matrix.mul_apply,Fin.sum_univ_three,same_event h]
  · simpa [sphereFrame,frameChange,Matrix.mul_apply,Fin.sum_univ_three]
      using congrArg (fun v : Event => v.2.2 b) h₂.symm
  · simpa [sphereFrame,frameChange,Matrix.mul_apply,Fin.sum_univ_three]
      using congrArg (fun v : Event => v.2.2 b) h₃.symm

theorem frameChange_det (i j : Bool) (p : Spacetime) :
    (frameChange (jacMat (Φ i j) p)).det = (jacMat (Φ i j) p).det := by
  have hx : Axes 0 1 := Or.inr ⟨rfl,rfl⟩
  conv_rhs => rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [frameChange,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    hx.jac_row,hx.flip.jac_row]
  ring

theorem orientation_change (h : p ∈ domain i j) :
    RadialChart.orientation (pole i) p =
      (jacMat (Φ i j) p).det * RadialChart.orientation (pole j) (Φ i j p) := by
  change (sphereFrame i p).det = _ * (sphereFrame j (Φ i j p)).det
  rw [sphereFrame_change h,Matrix.det_mul,frameChange_det]

theorem jac_det_formula (h : p ∈ domain i j) :
    (jacMat (Φ i j) p).det = RadialChart.σ (p 2) (p 3)^2 /
      RadialChart.σ (Φ i j p 2) (Φ i j p 3)^2 := by
  have he := orientation_change h
  rw [RadialChart.orientation_eq (pole_sq i),RadialChart.orientation_eq (pole_sq j)] at he
  exact (eq_div_iff (pow_ne_zero _ (RadialChart.scale_pos _ _).ne')).mpr he.symm

theorem jac_det_pos (h : p ∈ domain i j) : 0 < (jacMat (Φ i j) p).det := by
  rw [jac_det_formula h]
  exact div_pos (sq_pos_of_pos (RadialChart.scale_pos _ _))
    (sq_pos_of_pos (RadialChart.scale_pos _ _))

end NullPenrose.Characteristic.Goursat.Chart.Stereo
