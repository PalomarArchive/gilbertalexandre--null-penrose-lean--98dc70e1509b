module

public import NullPenrose.Uniformization.GlobalFill

/-!
# The real triangular coframe on the stereographic plane

For the coframe θ = dx + (a + ib)dy with b positive, the inverse
area-normalized metric on covectors is a positive two by two matrix.
We realize it as a smooth ambient linear map acting by the identity
on the sphere normal.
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



open Bornology
open CK.Chart (point point_unit den B C speed)

lemma basis_separate {z : ℂ} {u : V3} (hn : u ⬝ᵥ point z = 0)
    (hr : u ⬝ᵥ B z = 0) (hi : u ⬝ᵥ C z = 0) : u = 0 := by
  refine Chart.coeff_ext (Y := fun _ => u) (Z := fun _ => 0) (z := z)
    (by rw [dotProduct_comm]; exact hn) (by simp) ?_
  apply Complex.ext <;> simp [Chart.coeff,hr,hi]

def rankOne (u : V3) : End3 := (lower u).smulRight u

lemma rankOne_apply (u v : V3) : rankOne u v = (v ⬝ᵥ u) • u := by
  rw [dotProduct_comm]
  rfl

lemma rankOne_dot (u v w : V3) : rankOne u v ⬝ᵥ w = (v ⬝ᵥ u)*(u ⬝ᵥ w) := by
  rw [rankOne_apply,smul_dotProduct,smul_eq_mul]

lemma frame_identity (z : ℂ) : rankOne (point z) + speed z • (rankOne (B z) + rankOne (C z)) =
    ContinuousLinearMap.id ℝ V3 := by
  apply ContinuousLinearMap.ext
  intro u
  apply sub_eq_zero.mp
  apply basis_separate (z := z)
  all_goals
    simp only [sub_dotProduct,add_apply,smul_apply,add_dotProduct,smul_dotProduct,
      smul_eq_mul,rankOne_dot,Chart.B_tan,Chart.C_tan,Chart.BC,Chart.B_sq,Chart.C_sq,
      point_unit,ContinuousLinearMap.id_apply,dotProduct_comm (B z) (point z),
      dotProduct_comm (C z) (point z),dotProduct_comm (C z) (B z),
      mul_zero,zero_add,add_zero,mul_one,mul_zero,sub_self]
  · linear_combination (u ⬝ᵥ B z) * speed_den z
  · linear_combination (u ⬝ᵥ C z) * speed_den z

def triangular (z : ℂ) (a b : ℝ) : End3 :=
  rankOne (point z) + (speed z / b) • (b^2 • rankOne (B z) + rankOne (C z - a • B z))

lemma triangular_id (z : ℂ) : triangular z 0 1 = ContinuousLinearMap.id ℝ V3 := by
  simpa only [triangular,div_one,one_pow,one_smul,zero_smul,sub_zero] using frame_identity z


lemma triangular_sq (z : ℂ) (a b : ℝ) (u : V3) :
    triangular z a b u ⬝ᵥ u = (u ⬝ᵥ point z)^2 +
      speed z / b * (b^2 * (u ⬝ᵥ B z)^2 + (u ⬝ᵥ (C z - a • B z))^2) := by
  simp only [triangular,add_apply,smul_apply,add_dotProduct,smul_dotProduct,
    smul_eq_mul,rankOne_dot,dotProduct_comm (point z) u,dotProduct_comm (B z) u,
    dotProduct_comm (C z - a • B z) u,sq]

lemma triangular_pos (z : ℂ) (a : ℝ) {b : ℝ} (hb : 0 < b) (u : V3) (hu : u ≠ 0) :
    0 < triangular z a b u ⬝ᵥ u := by
  rw [triangular_sq]
  have hs := speed_pos z
  by_cases h₁ : u ⬝ᵥ point z = 0
  · by_cases h₂ : u ⬝ᵥ B z = 0
    · have h₃ : u ⬝ᵥ (C z - a • B z) ≠ 0 := by
        rw [dotProduct_sub,dotProduct_smul,h₂,smul_zero,sub_zero]
        exact fun e => hu (basis_separate h₁ h₂ e)
      positivity
    · positivity
  · positivity

lemma den_smooth : ContDiff ℝ ∞ den := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold den
  fun_prop

lemma speed_smooth : ContDiff ℝ ∞ speed :=
  contDiff_const.div (den_smooth.pow 2) (fun z => pow_ne_zero _ (Chart.den_pos z).ne')

lemma b_smooth : ContDiff ℝ ∞ B := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [B] <;> fun_prop

lemma c_smooth : ContDiff ℝ ∞ C := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [C] <;> fun_prop

lemma triangle_smooth {a b : ℂ → ℝ} {k : ℕ} (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b)
    (hp : ∀ z, 0 < b z) : ContDiff ℝ k (fun z => triangular z (a z) (b z)) := by
  have hr : ContDiff ℝ k rankOne := lower.contDiff.smulRight contDiff_id
  have hc : ContDiff ℝ k C := c_smooth.of_le (by simp)
  have hd : ContDiff ℝ k B := b_smooth.of_le (by simp)
  exact (hr.comp (point_smooth.of_le (by simp))).add
    (((speed_smooth.of_le (by simp)).div hb (fun z => (hp z).ne')).smul
      (((hb.pow 2).smul (hr.comp hd)).add (hr.comp (hc.sub (ha.smul hd)))))

lemma tri_B (z : ℂ) (a b : ℝ) (u : V3) :
    triangular z a b u ⬝ᵥ B z =
      ((a^2+b^2)*(u ⬝ᵥ B z) - a*(u ⬝ᵥ C z))/b := by
  simp only [triangular,add_apply,smul_apply,add_dotProduct,smul_dotProduct,
    rankOne_dot,dotProduct_sub,sub_dotProduct,dotProduct_smul,smul_eq_mul,
    Chart.B_tan,Chart.B_sq,dotProduct_comm (C z) (B z),Chart.BC]
  linear_combination (((a^2+b^2)*(u ⬝ᵥ B z) - a*(u ⬝ᵥ C z))/b) * speed_den z

lemma tri_C (z : ℂ) (a b : ℝ) (u : V3) :
    triangular z a b u ⬝ᵥ C z = ((u ⬝ᵥ C z)-a*(u ⬝ᵥ B z))/b := by
  simp only [triangular,add_apply,smul_apply,add_dotProduct,smul_dotProduct,
    rankOne_dot,dotProduct_sub,sub_dotProduct,dotProduct_smul,smul_eq_mul,
    Chart.C_tan,Chart.C_sq,Chart.BC]
  linear_combination (((u ⬝ᵥ C z)-a*(u ⬝ᵥ B z))/b) * speed_den z

end

end NullPenrose.Uniformization.Global
