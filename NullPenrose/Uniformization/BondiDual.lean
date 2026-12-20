module

public import NullPenrose.Uniformization.BondiWeights

/-!
# Translation tests in the aspect equation

The curvature has a negative sign in the evolution law. The full dual
estimate and the low-mode estimate consequently use the same signed
combination of curvature, divergence and square terms. Multiplication
of the dual aspect by the nonaffinity acts on the test function.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

variable {α : Exponent} [S : FunctionScale α]

/-- All four fixed translation moments as a single bounded linear map. -/
def translation : Dual →L[ℝ] ℝ × Fit.E3 :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.apply ℝ ℝ (1 : Scalar)).prod
    (CK.lift.comp (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.apply ℝ ℝ (direction i)))

lemma translation_apply (z : Dual) : translation z = charges 0 z := by
  simp only [charges, radius_zero, spatial_zero, div_eq_inv_mul]
  rfl

theorem LowModes.translation_le {z : Dual} {b : ℝ} (h : LowModes z b) :
    ‖translation z‖ ≤ chargeFactor * b := by
  have hx : ‖fun i => z (direction i)‖ ≤ b :=
    (pi_norm_le_iff_of_nonneg h.nonneg).mpr h.2
  rw [translation_apply]
  simp only [charges, radius_zero, spatial_zero, Prod.norm_def, max_le_iff]
  constructor
  · rw [norm_div, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans
      (h.1.trans (le_mul_of_one_le_left h.nonneg (le_add_of_nonneg_right (norm_nonneg _))))
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ?_
  exact (CK.lift.le_opNorm _).trans (mul_le_mul
    (le_add_of_nonneg_left zero_le_one) hx (norm_nonneg _) chargeFactor_pos.le)

/-- Multiplication of a distribution by a function in the angular
algebra, tested by multiplication on that algebra. -/
def action (κ : Scalar) (z : Dual) : Dual := z.comp (ContinuousLinearMap.mul ℝ Scalar κ)

lemma action_apply (κ u : Scalar) (z : Dual) : action κ z u = z (κ * u) := rfl

theorem action_norm (κ : Scalar) (z : Dual) : ‖action κ z‖ ≤ ‖κ‖ * ‖z‖ := by
  rw [mul_comm]
  exact (z.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    (((ContinuousLinearMap.mul ℝ Scalar).le_opNorm κ).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le _ _)))
    (norm_nonneg _))

lemma action_density (κ : Scalar) {f : Sph → ℝ} (hf : Integrable f skyMeasure) :
    action κ (density hf) = density (integral_test hf κ) := by
  ext u
  simp only [action_apply, density_apply, Scalar.mul_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

lemma scalar_integrable (κ : Scalar) : Integrable (fun x => κ x) skyMeasure := by
  exact κ.sf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma scalar_density_norm (κ : Scalar) : ‖density (scalar_integrable κ)‖ ≤ ‖κ‖ := by
  refine (density_norm _).trans ((integral_mono (scalar_integrable κ).norm (integrable_const ‖κ‖)
    κ.norm_value).trans_eq ?_)
  simp

namespace AngularData

variable (D : AngularData)

/-- The first three angular terms of the luminosity aspect equation. -/
def forcing : Dual := (-1 : ℝ) • density D.hk + density D.hd + density D.hs

/-- The terms involving matter and nonaffinity. -/
def remainder (r : ℝ) (κ : Scalar) {e : Sph → ℝ} (he : Integrable e skyMeasure) : Dual :=
  (r • density (scalar_integrable κ) + r ^ 2 • density he) - action κ (density D.hz)

lemma remainder_norm {r : ℝ} (hr : 0 ≤ r) (κ : Scalar)
    {e : Sph → ℝ} (he : Integrable e skyMeasure) :
    ‖D.remainder r κ he‖ ≤ r * ‖κ‖ + r ^ 2 * (∫ x, ‖e x‖ ∂skyMeasure) +
      ‖κ‖ * ‖density D.hz‖ := by
  unfold remainder
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (action_norm _ _))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg (sq_nonneg r)]
  exact add_le_add (mul_le_mul_of_nonneg_left (scalar_density_norm _) hr)
    (mul_le_mul_of_nonneg_left (density_norm _) (sq_nonneg _))

variable {D} {C H W Z v : ℝ}

lemma Estimates.forcing_norm (h : D.Estimates C H W Z v) :
    ‖D.forcing‖ ≤ C * (H + W) + C * W ^ 2 := by
  unfold forcing
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
    (D.square_bound h.square).1)
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul, mul_add]
  exact add_le_add h.curvature h.divergence

lemma Estimates.forcing_projected (h : D.Estimates C H W Z v) :
    ‖translation D.forcing‖ ≤ chargeFactor * (C * (H ^ 2 + (|v| + H * W) + W ^ 2)) := by
  refine LowModes.translation_le (((h.k_low.smul (-1)).add h.d_low).add
    (D.square_bound h.square).2 |>.mono ?_)
  simp only [abs_neg, abs_one, one_mul, mul_add]
  exact le_rfl



/-- Pointwise expression for the derivative of the luminosity aspect. -/
def rhs (D : AngularData) (r : ℝ) (κ : Scalar) (e : Sph → ℝ) (x : Sph) :=
  (-1 * D.k x + D.div x + D.sq x) +
    ((r * κ x + r ^ 2 * e x) + -1 * (κ x * D.z x))

lemma rhs_integrable (D : AngularData) (r : ℝ) (κ : Scalar)
    {e : Sph → ℝ} (he : Integrable e skyMeasure) :
    Integrable (D.rhs r κ e) skyMeasure :=
  (((D.hk.const_mul (-1)).add D.hd).add D.hs).add
    ((((scalar_integrable κ).const_mul r).add (he.const_mul (r ^ 2))).add
      ((integral_test D.hz κ).const_mul (-1)))

theorem density_rhs (D : AngularData) (r : ℝ) (κ : Scalar)
    {e : Sph → ℝ} (he : Integrable e skyMeasure) :
    density (D.rhs_integrable r κ he) = D.forcing + D.remainder r κ he := by
  unfold forcing remainder
  have hx := (D.hk.const_mul (-1)).add D.hd
  have hy := ((scalar_integrable κ).const_mul r).add (he.const_mul (r ^ 2))
  have ht := integral_test D.hz κ
  change density ((hx.add D.hs).add (hy.add (ht.const_mul (-1)))) = _
  rw [density_add (hx.add D.hs) (hy.add (ht.const_mul (-1))), density_add hx D.hs,
    density_add hy (ht.const_mul (-1)), density_const_mul ht,
    density_add (D.hk.const_mul (-1)) D.hd, density_const_mul D.hk,
    density_add ((scalar_integrable κ).const_mul r) (he.const_mul (r ^ 2)),
    density_const_mul (scalar_integrable κ), density_const_mul he, action_density κ D.hz,
    sub_eq_add_neg]
  congr 2
  ext u
  simp only [smul_apply, smul_eq_mul, neg_one_mul,
    neg_apply]

end AngularData

end NullPenrose.Uniformization.Bondi
