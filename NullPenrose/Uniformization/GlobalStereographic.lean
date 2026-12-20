module

public import NullPenrose.Uniformization.GlobalHodge
public import NullPenrose.Uniformization.CKChart
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Two conformal coordinates on the unit sphere

The finite coordinate omits the north pole. Its coordinate reciprocal
omits the south pole and provides a smooth chart at infinity.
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



open Matrix Bornology
open CK.Chart (point point_unit den den_pos sky B C speed)

/-- Stereographic label omitting the north pole. -/
def label (x : V3) : ℂ :=
  ⟨x 0 / (1 - x 2),x 1 / (1 - x 2)⟩

def other (z : ℂ) : V3 := ![point z 0,-point z 1,-point z 2]

def away (x : V3) : Prop := 1 - x 2 ≠ 0

lemma point_away (z : ℂ) : away (point z) := by
  have hd := Chart.den_pos z
  simp [away,point,hd.ne']

lemma label_point (z : ℂ) : label (point z) = z := by
  have hd := Chart.den_pos z
  apply Complex.ext <;> simp [label,point] <;> field_simp

lemma point_label {x : V3} (hx : x ⬝ᵥ x = 1) (ha : away x) : point (label x) = x := by
  let p : Sph := ⟨CK.lift x, mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one hx)⟩
  have hn : p ≠ north := by
    intro he
    apply ha
    change 1 - pt p 2 = 0
    rw [he,show pt north = ![0,0,1] from north_coe]
    norm_num
  obtain ⟨z,hz⟩ := Chart.chart_covers hn
  rw [← show point z = x from hz, label_point]

lemma other_unit (z : ℂ) : other z ⬝ᵥ other z = 1 := by
  simp only [dot3]
  simpa [other] using (show point z 0 * point z 0 + point z 1 * point z 1 +
      point z 2 * point z 2 = 1 by rw [← dot3]; exact point_unit z)

lemma other_inv {z : ℂ} (hz : z ≠ 0) : other z⁻¹ = point z := by
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hd : den z = 1 + Complex.normSq z := by
    rw [den,Complex.normSq_apply]; ring
  have hi : den z⁻¹ = 1 + (Complex.normSq z)⁻¹ := by
    rw [← Complex.normSq_inv,den,Complex.normSq_apply]; ring
  ext i
  fin_cases i <;> simp [other,point,hd,hi,Complex.inv_re,Complex.inv_im] <;>
    field_simp <;> ring

lemma point_smooth : ContDiff ℝ ∞ point := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hd : ContDiff ℝ ∞ den := by unfold den; fun_prop
  have h₁ : ContDiff ℝ ∞ (fun z : ℂ => (2:ℝ) / den z) :=
    contDiff_const.div hd (fun z => (Chart.den_pos z).ne')
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp only [point] <;> simp
  · exact ContDiff.div (by fun_prop) hd (fun z => (Chart.den_pos z).ne')
  · exact ContDiff.div (by fun_prop) hd (fun z => (Chart.den_pos z).ne')
  · exact contDiff_const.sub h₁

lemma other_smooth : ContDiff ℝ ∞ other := by
  refine contDiff_pi.mpr fun i => ?_
  have hs (j) := contDiff_pi.mp point_smooth j
  fin_cases i <;> simp [other] <;> fun_prop


lemma other_zero : other 0 = pt north := by
  rw [show pt north = ![0,0,1] from north_coe]
  ext i
  fin_cases i <;> norm_num [other,point,den]

lemma not_zero : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)]
    with z hz
  exact norm_pos_iff.mp hz

lemma point_limit : Tendsto point (cobounded ℂ) (𝓝 (pt north)) := by
  rw [← other_zero]
  refine ((other_smooth.continuous.tendsto _).comp tendsto_inv₀_cobounded).congr' ?_
  exact not_zero.mono fun _ hz => other_inv hz

lemma label_smooth {x : V3} (hx : away x) : ContDiffAt ℝ ∞ label x := by
  have he : label = fun y : V3 =>
      (y 0 / (1-y 2)) • (1:ℂ) + (y 1 / (1-y 2)) • Complex.I := by
    funext y
    apply Complex.ext <;> simp only [label,Complex.add_re, Complex.add_im,Complex.smul_re,
      Complex.smul_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
      smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
  rw [he]
  have h (i : Fin 3) : ContDiffAt ℝ ∞ (fun y : V3 => y i / (1-y 2)) x :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hx
  exact ((h 0).smul (contDiffAt_const (c := (1:ℂ)))).add
    ((h 1).smul (contDiffAt_const (c := Complex.I)))

lemma away_open : IsOpen {x : V3 | away x} :=
  isOpen_ne_fun (continuous_const.sub (continuous_apply 2)) continuous_const

lemma dpoint (z u : ℂ) : fderiv ℝ point z u = speed z • (u.re • B z + u.im • C z) := by
  have h := ((Chart.diff_point _).hasFDerivAt.comp_hasDerivAt 0 (Chart.deriv_axis z u))
  rw [Chart.axis_zero] at h
  exact h.unique (Chart.deriv_point z u)

lemma dpoint_tangent (z u : ℂ) : fderiv ℝ point z u ⬝ᵥ point z = 0 := by
  rw [dotProduct_comm,dpoint,dotProduct_smul,dotProduct_add,dotProduct_smul,
    dotProduct_smul,Chart.B_tan,Chart.C_tan,smul_zero,smul_zero,add_zero,smul_zero]

lemma speed_pos (z : ℂ) : 0 < speed z := by
  have h := Chart.den_pos z
  unfold speed
  positivity

lemma speed_den (z : ℂ) : speed z * (den z/2)^2 = 1 := by
  have h := Chart.den_pos z
  rw [speed]
  field_simp
  norm_num

lemma dpoint_dot (z u v : ℂ) :
    fderiv ℝ point z u ⬝ᵥ fderiv ℝ point z v =
      speed z * (u.re * v.re + u.im * v.im) := by
  simp only [dpoint, smul_dotProduct,dotProduct_smul,smul_eq_mul,add_dotProduct,
    dotProduct_add,Chart.B_sq,Chart.C_sq,Chart.BC,dotProduct_comm (C z) (B z)]
  linear_combination speed z * (u.re*v.re+u.im*v.im) * speed_den z

end

end NullPenrose.Uniformization.Global
