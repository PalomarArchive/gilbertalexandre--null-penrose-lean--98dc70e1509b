module

public import NullPenrose.Uniformization.AlignedSky

/-!
# Testing the aspect against the uniformized translations

We work in the continuous dual of the scalar scale. An integrable
density defines such a functional. The four charges are the ordinary
normalized integrals against the conformal radius and its product
with the new direction. Keeping the dual norm at the weight
replacement step permits a differentiated angular term in the aspect.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open MeasureTheory Filter Topology
open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.SphereGreenOperator Sky CK

variable {α : Exponent} [S : FunctionScale α]

/-- Continuous dual on one angular cut. -/
abbrev Dual := Scalar →L[ℝ] ℝ

variable {f g : Sph → ℝ} {z q : Dual} {u v : Scalar} {e : E}

lemma integral_test (hf : Integrable f skyMeasure) (u : Scalar) :
    Integrable (fun x => u x * f x) skyMeasure :=
  hf.bdd_mul u.sf.continuous.aestronglyMeasurable (.of_forall u.norm_value)

lemma norm_integral_test (hf : Integrable f skyMeasure) (u : Scalar) :
    ‖∫ x, u x * f x ∂skyMeasure‖ ≤ (∫ x, ‖f x‖ ∂skyMeasure) * ‖u‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.norm.mul_const _) (.of_forall fun x => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (u.norm_value x) (norm_nonneg _)

/-- A density in the dual. Integrability is required at construction. -/
def density (hf : Integrable f skyMeasure) : Dual :=
  LinearMap.mkContinuous
    ({ toFun u := ∫ x, u x * f x ∂skyMeasure
       map_add' u v := by
         simp only [Scalar.add_apply, add_mul]
         exact integral_add (integral_test hf u) (integral_test hf v)
       map_smul' c u := by
         simp only [Scalar.smul_apply, mul_assoc, integral_const_mul, RingHom.id_apply, smul_eq_mul]
    } : Scalar →ₗ[ℝ] ℝ)
    (∫ x, ‖f x‖ ∂skyMeasure) (norm_integral_test hf)

lemma density_apply (hf : Integrable f skyMeasure) (u : Scalar) :
    density hf u = ∫ x, u x * f x ∂skyMeasure := rfl

lemma density_norm (hf : Integrable f skyMeasure) :
    ‖density hf‖ ≤ ∫ x, ‖f x‖ ∂skyMeasure :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _) (norm_integral_test hf)

lemma density_add (hf : Integrable f skyMeasure) (hg : Integrable g skyMeasure) :
    density (hf.add hg) = density hf + density hg := by
  apply ContinuousLinearMap.ext
  intro u
  change (∫ x, u x * (f x + g x) ∂skyMeasure) = _
  simp only [mul_add]
  exact integral_add (integral_test hf u) (integral_test hg u)

lemma density_const_mul (hf : Integrable f skyMeasure) (c : ℝ) :
    density (hf.const_mul c) = c • density hf := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [density_apply, smul_apply, smul_eq_mul, mul_left_comm (u _),
    integral_const_mul]

/-- The four translation moments, with the factor of one half. -/
def charges (e : E) (z : Dual) : ℝ × Fit.E3 :=
  (z (radius e) / 2, (2:ℝ)⁻¹ • CK.lift (fun i => z (spatial e i)))

/-- Both physical charge integrals, with their integrability witnesses. -/
structure IsCharge (a : Sph → ℝ) (F : Sph → Fit.E3) (f : Sph → ℝ) (P : ℝ × Fit.E3) : Prop where
  time : Avg (fun x => a x * f x) (2 * P.1)
  space : Avg (fun x => (a x * f x) • F x) ((2:ℝ) • P.2)

lemma vector_test (hf : Integrable f skyMeasure) (w : V) :
    Avg (fun x => CK.lift (fun i => w i x * f x)) (CK.lift (fun i => density hf (w i))) := by
  have h : Integrable (fun x i => w i x * f x) skyMeasure :=
    integrable_pi_iff.mpr fun i => integral_test hf (w i)
  apply Avg.clm _ CK.lift
  refine ⟨h, ?_⟩
  funext i
  exact ((coord i).integral_comp_comm h).symm

theorem charges_density (e : E) (hf : Integrable f skyMeasure) :
    IsCharge (fun x => Real.exp (e.1 x)) (fun x => CK.lift (changeSky e (pt x))) f
      (charges e (density hf)) := by
  constructor
  · simp only [charges]
    exact (Avg.of_int (integral_test hf (radius e))).congr
      (fun x => by rw [radius_apply]) (by rw [density_apply]; ring)
  · simp only [charges, smul_inv_smul₀ (two_ne_zero' ℝ)]
    refine (vector_test hf (spatial e)).congr (fun x => ?_) rfl
    rw [← map_smul]
    congr 1
    funext i
    rw [spatial_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem charges_round (hf : Integrable f skyMeasure) :
    IsCharge (fun _ => 1) (fun x => (x : Fit.E3)) f (charges 0 (density hf)) := by
  constructor
  · simp only [charges, radius_zero]
    exact (Avg.of_int (integral_test hf 1)).congr
      (fun x => rfl) (by simp only [density_apply, Scalar.one_apply]; ring)
  · simp only [charges, spatial_zero, smul_inv_smul₀ (two_ne_zero' ℝ)]
    refine (vector_test hf direction).congr (fun x => ?_) rfl
    rw [← lift_pt, ← map_smul]
    congr 1
    funext i
    rw [direction_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The low modes against which cancellation is required. -/
def LowModes (q : Dual) (b : ℝ) : Prop :=
  ‖q 1‖ ≤ b ∧ ∀ i, ‖q (direction i)‖ ≤ b

lemma LowModes.add {a b : ℝ} (hz : LowModes z a) (hq : LowModes q b) :
    LowModes (z + q) (a + b) := by
  exact ⟨(norm_add_le _ _).trans (add_le_add hz.1 hq.1),
    fun i => (norm_add_le _ _).trans (add_le_add (hz.2 i) (hq.2 i))⟩

lemma LowModes.smul {b : ℝ} (hq : LowModes q b) (t : ℝ) : LowModes (t • q) (|t| * b) := by
  simp only [LowModes, smul_apply, norm_smul, Real.norm_eq_abs t]
  exact ⟨mul_le_mul_of_nonneg_left hq.1 (abs_nonneg _),
    fun i => mul_le_mul_of_nonneg_left (hq.2 i) (abs_nonneg _)⟩

lemma LowModes.mono {a b : ℝ} (h : LowModes q a) (hab : a ≤ b) : LowModes q b :=
  ⟨h.1.trans hab, fun i => (h.2 i).trans hab⟩

lemma LowModes.nonneg {b : ℝ} (h : LowModes q b) : 0 ≤ b := (norm_nonneg _).trans h.1

lemma weight_bound {r a b : ℝ} (hr : 0 ≤ r) (hu : ‖u - v‖ ≤ a) (hv : ‖q v‖ ≤ b) :
    ‖(z + r • q) u - z v‖ ≤ a * (‖z‖ + r * ‖q‖) + r * b := by
  have hn : ‖z + r • q‖ ≤ ‖z‖ + r * ‖q‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hr])
  have he : (z + r • q) u - z v = (z + r • q) (u - v) + r • q v := by
    rw [map_sub, add_apply _ _ v, smul_apply]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((z + r • q).le_of_opNorm_le hn _).trans ?_
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left hu ((norm_nonneg _).trans hn)
  · rw [norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hv hr

def chargeFactor : ℝ := 1 + ‖CK.lift‖

lemma chargeFactor_pos : 0 < chargeFactor := by unfold chargeFactor; positivity

theorem weight_replacement {r a b : ℝ} (hr : 0 ≤ r) (he : Aligned e a) (hq : LowModes q b)
    (z : Dual) :
    ‖charges e (z + r • q) - charges 0 z‖ ≤
      chargeFactor * (a * (‖z‖ + r * ‖q‖) + r * b) := by
  let B := a * (‖z‖ + r * ‖q‖) + r * b
  have hv : 0 ≤ B := (norm_nonneg _).trans (weight_bound (z := z) hr he.1 hq.1)
  have hx : ‖fun i => (z + r • q) (spatial e i) - z (direction i)‖ ≤ B :=
    (pi_norm_le_iff_of_nonneg hv).mpr fun i =>
      weight_bound hr ((norm_le_pi_norm _ i).trans he.2.2.2) (hq.2 i)
  simp only [charges, radius_zero, spatial_zero, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    max_le_iff, ← sub_div, ← smul_sub, ← map_sub]
  constructor
  · rw [norm_div, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    refine (div_le_self (norm_nonneg _) (by norm_num)).trans ?_
    exact (weight_bound hr he.1 hq.1).trans
      (le_mul_of_one_le_left hv (le_add_of_nonneg_right (norm_nonneg _)))
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ?_
    exact (CK.lift.le_opNorm _).trans (mul_le_mul
      (le_add_of_nonneg_left zero_le_one) hx (norm_nonneg _) chargeFactor_pos.le)

end

end NullPenrose.Uniformization.Bondi
