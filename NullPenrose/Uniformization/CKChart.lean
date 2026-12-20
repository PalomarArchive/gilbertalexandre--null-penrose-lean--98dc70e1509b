module

public import NullPenrose.Uniformization.CKRightInverse
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Liouville

/-!
# The conformal Killing equation in stereographic coordinates

In the chart omitting the north pole, the two polynomial vectors `B, C`
are dual to the coordinate vectors for the round metric. The complex
coefficient of a conformal Killing field in this frame satisfies the
Cauchy–Riemann equations. The explicit frame is also used to identify the
quadratic polynomials with the six rotation and boost fields.
-/

@[expose] public section

namespace NullPenrose.Uniformization.CK.Chart

noncomputable section

variable {α : Exponent} [S : FunctionScale α]

open MeasureTheory Filter Topology Function Complex Matrix
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder

def den (z : ℂ) := 1 + z.re ^ 2 + z.im ^ 2

lemma den_pos (z : ℂ) : 0 < den z := by unfold den; positivity

def point (z : ℂ) : V3 :=
  ![2 * z.re / den z, 2 * z.im / den z, 1 - 2 / den z]

def B (z : ℂ) : V3 :=
  ![(1 - z.re ^ 2 + z.im ^ 2) / 2, -z.re * z.im, z.re]

def C (z : ℂ) : V3 :=
  ![-z.re * z.im, (1 + z.re ^ 2 - z.im ^ 2) / 2, z.im]

lemma point_unit (z : ℂ) : point z ⬝ᵥ point z = 1 := by
  have h := den_pos z
  simp [point]
  field_simp
  unfold den
  ring

def sky (z : ℂ) : Sph := ⟨lift (point z), by
  rw [mem_sphere_zero_iff_norm]
  have h := dotE_self (lift (point z))
  change point z ⬝ᵥ point z = _ at h
  nlinarith [norm_nonneg (lift (point z)), point_unit z]⟩

@[simp] lemma pt_sky (z : ℂ) : pt (sky z) = point z := rfl

lemma chart_covers {x : Sph} (hx : x ≠ north) : ∃ z, point z = pt x := by
  let p := pt x
  have hp : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 = 1 := by
    rw [← dot3]; exact pt_dot_self x
  have he : 1 - p 2 ≠ 0 := by
    intro h
    have ha : p 2 = 1 := by linarith
    have hb : p 0 = 0 := by nlinarith [sq_nonneg (p 1)]
    have hc : p 1 = 0 := by nlinarith [sq_nonneg (p 0)]
    apply hx
    have hv : p = pt north := by
      rw [pt_north]
      ext i
      fin_cases i <;> simp [e3, ha, hb, hc]
    exact Subtype.ext (congrArg lift hv)
  let z : ℂ := ⟨p 0 / (1 - p 2), p 1 / (1 - p 2)⟩
  have hd : den z = 2 / (1 - p 2) := by
    dsimp [den, z]
    field_simp
    nlinarith
  refine ⟨z, ?_⟩
  change point z = p
  ext i
  fin_cases i <;> simp [point, hd] <;> dsimp [z] <;> field_simp

lemma B_tan (z : ℂ) : point z ⬝ᵥ B z = 0 := by
  have h := den_pos z
  simp [point, B]
  field_simp
  unfold den
  ring

lemma C_tan (z : ℂ) : point z ⬝ᵥ C z = 0 := by
  have h := den_pos z
  simp [point, C]
  field_simp
  unfold den
  ring

lemma B_sq (z : ℂ) : B z ⬝ᵥ B z = (den z / 2) ^ 2 := by
  simp [B, den]
  ring

lemma C_sq (z : ℂ) : C z ⬝ᵥ C z = (den z / 2) ^ 2 := by
  simp [C, den]
  ring

lemma BC (z : ℂ) : B z ⬝ᵥ C z = 0 := by
  simp [B, C]
  ring

lemma cross_B (z : ℂ) : point z ⨯₃ B z = -C z := by
  have h := den_pos z
  ext i
  fin_cases i <;> simp [point, B, C, cross_apply] <;> field_simp <;> unfold den <;> ring

lemma cross_C (z : ℂ) : point z ⨯₃ C z = B z := by
  have h := den_pos z
  ext i
  fin_cases i <;> simp [point, B, C, cross_apply] <;> field_simp <;> unfold den <;> ring

/-- The complex coordinate of a tangent vector in the chart. -/
def coeff (Y : V3 → V3) (z : ℂ) : ℂ :=
  ↑(Y (point z) ⬝ᵥ B z) + ↑(Y (point z) ⬝ᵥ C z) * I

lemma coeff_re (Y : V3 → V3) (z : ℂ) : (coeff Y z).re = Y (point z) ⬝ᵥ B z := by
  simp [coeff]

lemma coeff_im (Y : V3 → V3) (z : ℂ) : (coeff Y z).im = Y (point z) ⬝ᵥ C z := by
  simp [coeff]

/-- Directional derivatives along arbitrary straight lines. -/
def axis (z w : ℂ) (t : ℝ) := z + t • w

@[simp] lemma axis_zero (z w : ℂ) : axis z w 0 = z := by simp [axis]

lemma deriv_axis (z w : ℂ) : HasDerivAt (axis z w) w 0 :=
  (SphericalExp.line_deriv w).const_add z

lemma deriv_re (z w : ℂ) : HasDerivAt (fun t => (axis z w t).re) w.re 0 :=
  reCLM.hasFDerivAt.comp_hasDerivAt 0 (deriv_axis z w)

lemma deriv_im (z w : ℂ) : HasDerivAt (fun t => (axis z w t).im) w.im 0 :=
  imCLM.hasFDerivAt.comp_hasDerivAt 0 (deriv_axis z w)

def speed (z : ℂ) := 4 / den z ^ 2

lemma deriv_point (z w : ℂ) :
    HasDerivAt (fun t => point (axis z w t)) (speed z • (w.re • B z + w.im • C z)) 0 := by
  have hr := deriv_re z w
  have hi := deriv_im z w
  have hd : HasDerivAt (fun t => den (axis z w t)) _ 0 :=
    (((hr.pow 2).const_add 1).add (hi.pow 2))
  have h := den_pos z
  have h₀ := (den_pos (axis z w 0)).ne'
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · refine ((hr.const_mul 2).div hd h₀).congr_deriv ?_
    simp [B, C, speed]
    field_simp
    unfold den
    ring
  · refine ((hi.const_mul 2).div hd h₀).congr_deriv ?_
    simp [B, C, speed]
    field_simp
    unfold den
    ring
  · refine (((hasDerivAt_const (0:ℝ) 2).div hd h₀).const_sub 1).congr_deriv ?_
    simp [B, C, speed]
    ring

def R (z : ℂ) : V3 := ![-z.re, -z.im, 1]
def J (z : ℂ) : V3 := ![z.im, -z.re, 0]

lemma deriv_B (z w : ℂ) : HasDerivAt (fun t => B (axis z w t)) (w.re • R z + w.im • J z) 0 := by
  have hr := deriv_re z w
  have hi := deriv_im z w
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · refine ((((hr.pow 2).const_sub 1).add (hi.pow 2)).div_const 2).congr_deriv ?_
    simp [R, J]
    ring
  · refine (hr.neg.mul hi).congr_deriv ?_
    simp [R, J]
    ring
  · simpa [B, R, J] using hr

lemma deriv_C (z w : ℂ) : HasDerivAt (fun t => C (axis z w t)) (w.im • R z - w.re • J z) 0 := by
  have hr := deriv_re z w
  have hi := deriv_im z w
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · refine (hr.neg.mul hi).congr_deriv ?_
    simp [R, J]
    ring
  · refine ((((hr.pow 2).const_add 1).sub (hi.pow 2)).div_const 2).congr_deriv ?_
    simp [R, J]
    ring
  · simpa [C, R, J] using hi

lemma diff_point : Differentiable ℝ point := by
  apply differentiable_pi.mpr
  intro i
  have hn (z : ℂ) : den z ≠ 0 := (den_pos z).ne'
  have hd : Differentiable ℝ den := by unfold den; fun_prop
  have hi : Differentiable ℝ (fun z => (den z)⁻¹) :=
    fun z => (hasDerivAt_inv (hn z)).differentiableAt.comp z (hd z)
  fin_cases i <;> simp only [point, div_eq_mul_inv] <;> simp <;> fun_prop

lemma diff_B : Differentiable ℝ B := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [B] <;> fun_prop

lemma diff_C : Differentiable ℝ C := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [C] <;> fun_prop

variable {Y : V3 → V3}

lemma diff_coeff (h : Field Y) (z : ℂ) : DifferentiableAt ℝ (coeff Y) z := by
  have hY : DifferentiableAt ℝ (Y ∘ point) z :=
    ((h.c1 (sky z)).differentiableAt one_ne_zero).comp z (diff_point z)
  have hb := diff_B z
  have hc := diff_C z
  have hdot {u : ℂ → V3} (hu : DifferentiableAt ℝ u z) :
      DifferentiableAt ℝ (fun w => (Y ∘ point) w ⬝ᵥ u w) z := by
    have hv (i : Fin 3) := ((coord i).differentiableAt.comp z hY).mul
      ((coord i).differentiableAt.comp z hu)
    simp only [dotProduct, Fin.sum_univ_three]
    exact ((hv 0).add (hv 1)).add (hv 2)
  have hd := hdot hb
  have he := hdot hc
  exact (ofRealCLM.differentiableAt.comp z hd).add
    ((ofRealCLM.differentiableAt.comp z he).mul_const I)

lemma deriv_coeff (h : Field Y) (z w : ℂ) :
    let D := fderiv ℝ Y (point z)
    let p := speed z • (w.re • B z + w.im • C z)
    fderiv ℝ (coeff Y) z w =
      ↑(D p ⬝ᵥ B z + Y (point z) ⬝ᵥ (w.re • R z + w.im • J z)) +
      ↑(D p ⬝ᵥ C z + Y (point z) ⬝ᵥ (w.im • R z - w.re • J z)) * I := by
  have hc := (diff_coeff h (axis z w 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (deriv_axis z w)
  have hd : DifferentiableAt ℝ Y (point (axis z w 0)) := by
    rw [axis_zero]
    exact (h.c1 (sky z)).differentiableAt one_ne_zero
  have hY := hd.hasFDerivAt.comp_hasDerivAt 0 (deriv_point z w)
  have h₁ := hasDerivAt_dot hY (deriv_B z w)
  have h₂ := hasDerivAt_dot hY (deriv_C z w)
  have ht := h₁.ofReal_comp.add (h₂.ofReal_comp.mul_const I)
  simpa only [Function.comp_apply, axis_zero] using hc.unique ht

/-- The conformal Killing system gives the ordinary Cauchy–Riemann
equations on the whole stereographic plane. -/
theorem holomorphic (h : Field Y)
    (hk : ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 → confKilling Y (pt x) u v = 0) :
    Differentiable ℂ (coeff Y) := by
  intro z
  have hbb := hk (sky z) _ _ (B_tan z) (B_tan z)
  have hcc := hk (sky z) _ _ (C_tan z) (C_tan z)
  have hbc := hk (sky z) _ _ (B_tan z) (C_tan z)
  simp only [pt_sky, confKilling, deform, B_sq, C_sq, BC, mul_zero, sub_zero] at hbb hcc hbc
  rw [dotProduct_comm (B z)] at hbb hbc
  rw [dotProduct_comm (C z)] at hcc
  apply ((diff_coeff h z).hasFDerivAt.complexOfReal_hasFDerivAt ?_).differentiableAt
  rw [deriv_coeff h, deriv_coeff h]
  apply Complex.ext <;> simp [map_smul, smul_dotProduct, dotProduct_neg]
  · linear_combination speed z * hbc
  · left
    linear_combination (hcc - hbb) / 2

lemma coeff_ext {Y Z : V3 → V3} {z : ℂ}
    (hY : point z ⬝ᵥ Y (point z) = 0) (hZ : point z ⬝ᵥ Z (point z) = 0)
    (he : coeff Y z = coeff Z z) : Y (point z) = Z (point z) := by
  let v := Y (point z) - Z (point z)
  have hv : v ⬝ᵥ point z = 0 := by rw [dotProduct_comm]; simp [v, dotProduct_sub, hY, hZ]
  have hb : v ⬝ᵥ B z = 0 := by
    unfold v
    rw [sub_dotProduct, ← coeff_re, ← coeff_re, he, sub_self]
  have hc : v ⬝ᵥ C z = 0 := by
    unfold v
    rw [sub_dotProduct, ← coeff_im, ← coeff_im, he, sub_self]
  have h := cramer v (C z) (point z) (B z)
  rw [hc, hv, hb, zero_mul, zero_mul, zero_mul, add_zero, add_zero, triple, cross_B,
    dotProduct_neg, C_sq] at h
  have hp := den_pos z
  have hzero := (mul_eq_zero.mp h).resolve_right (by exact neg_ne_zero.mpr (by positivity))
  exact sub_eq_zero.mp (eq_zero_of_dot_self_le hzero.le)

lemma coeff_six (ω w : V3) (z : ℂ) :
    coeff (sixField ω w) z =
      ↑(w ⬝ᵥ B z - ω ⬝ᵥ C z) + ↑(w ⬝ᵥ C z + ω ⬝ᵥ B z) * I := by
  have hb : (ω ⨯₃ point z) ⬝ᵥ B z = -(ω ⬝ᵥ C z) := by
    rw [dotProduct_comm, triple_product_permutation, cross_B, dotProduct_neg]
  have hc : (ω ⨯₃ point z) ⬝ᵥ C z = ω ⬝ᵥ B z := by
    rw [dotProduct_comm, triple_product_permutation, cross_C]
  simp only [coeff, sixField, rotField, boostField, add_dotProduct, sub_dotProduct,
    smul_dotProduct, hb, hc, B_tan, C_tan, smul_zero, ofReal_add, ofReal_neg, ofReal_sub, ofReal_zero]
  ring

/-- Every complex polynomial of degree at most two is the coefficient
of a sum of a rotation and a boost. -/
theorem six_of_poly (a b c : ℂ) : ∃ ω w : V3,
    ∀ z, coeff (sixField ω w) z = a + b * z + c * z ^ 2 := by
  refine ⟨![a.im - c.im, -a.re - c.re, b.im],
    ![a.re - c.re, a.im + c.im, b.re], fun z => ?_⟩
  rw [coeff_six]
  apply Complex.ext <;> simp [B, C, pow_two] <;> ring

lemma coeff_bound (Y : V3 → V3) (z : ℂ) :
    ‖coeff Y z‖ ≤ ‖lift (Y (point z))‖ * den z := by
  have ht (u : V3) (h : u ⬝ᵥ u = (den z / 2) ^ 2) :
      |Y (point z) ⬝ᵥ u| ≤ ‖lift (Y (point z))‖ * (den z / 2) := by
    have hn : ‖lift u‖ = den z / 2 := by
      have he := dotE_self (lift u)
      change u ⬝ᵥ u = _ at he
      exact (sq_eq_sq₀ (norm_nonneg _) (by have := den_pos z; positivity)).mp (he.symm.trans h)
    have hi := abs_real_inner_le_norm (lift (Y (point z))) (lift u)
    rw [← dotE_eq_inner, hn] at hi
    exact hi
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [coeff_re, coeff_im]
  exact (add_le_add (ht _ (B_sq z)) (ht _ (C_sq z))).trans (le_of_eq (by ring))

open Asymptotics Bornology

lemma coeff_growth (h : Field Y) : coeff Y =O[cobounded ℂ] (fun z => z ^ 2) := by
  have hc : Continuous (fun x => lift (Y (pt x))) := by
    apply lift.continuous.comp
    exact continuous_pi (fun i => (h.val i).continuous)
  obtain ⟨M, hM⟩ := (isCompact_univ (X := Sph)).exists_bound_of_continuousOn hc.continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM north (Set.mem_univ _))
  rw [isBigO_iff]
  refine ⟨2 * M, ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1:ℝ))] with z hz
  simp only [norm_pow]
  have hd : den z ≤ 2 * ‖z‖ ^ 2 := by
    change 1 ≤ ‖z‖ at hz
    unfold den
    nlinarith [Complex.sq_norm_sub_sq_re z]
  refine (coeff_bound Y z).trans ?_
  have he : ‖lift (Y (point z))‖ ≤ M := hM (sky z) (Set.mem_univ _)
  exact (mul_le_mul he hd (den_pos z).le hm).trans (le_of_eq (by ring))

lemma six_tan (ω w x : V3) (hx : x ⬝ᵥ x = 1) : x ⬝ᵥ sixField ω w x = 0 := by
  rw [sixField, rotField, boostField, dotProduct_add, dot_cross_self, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hx, dotProduct_comm x w]
  ring

/-- The conformal Killing kernel on the entire sphere consists precisely of
the six rotation and boost fields. The omitted pole is recovered by
continuity and the full support of normalized area. -/
theorem field_classification (h : Field Y)
    (hk : ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 → confKilling Y (pt x) u v = 0) :
    ∃ ω w, ∀ x, Y (pt x) = sixField ω w (pt x) := by
  obtain ⟨p, hp, he⟩ := (holomorphic h hk).exists_eq_polynomial_eval_of_isBigO_pow (coeff_growth h)
  obtain ⟨ω, w, hω⟩ := six_of_poly (p.coeff 0) (p.coeff 1) (p.coeff 2)
  have hco (z : ℂ) : coeff Y z = coeff (sixField ω w) z := by
    rw [he, hω]
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
    simp [Finset.sum_range_succ]
  have hs : ∀ᵐ x ∂skyMeasure, Y (pt x) = sixField ω w (pt x) := by
    filter_upwards [ae_ne_sky north] with x hx
    obtain ⟨z, hz⟩ := chart_covers hx
    rw [← hz]
    exact coeff_ext (h.tan (sky z)) (six_tan ω w _ (point_unit z)) (hco z)
  have hsix : Continuous (sixField ω w) :=
    (Potential.crossL ω).continuous.add
      (continuous_const.sub ((dotLV w).continuous.smul continuous_id))
  refine ⟨ω, w, ?_⟩
  intro x
  ext i
  have hc : Continuous (fun y => Y (pt y) i - sixField ω w (pt y) i) :=
    (h.val i).continuous.sub ((coord i).continuous.comp (hsix.comp continuous_pt))
  apply sub_eq_zero.mp
  refine eq_zero_of_integral_sq hc ?_ x
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hs] with y hy
  simp [hy]

end

end NullPenrose.Uniformization.CK.Chart
