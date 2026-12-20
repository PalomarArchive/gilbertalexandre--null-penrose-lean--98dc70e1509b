module

public import NullPenrose.Uniformization.BondiSources
public import NullPenrose.Uniformization.BondiDual

/-!
# Radial control of the luminosity aspect

The third equation is a differential equation in the angular dual.
A tail absorption estimate first controls its full norm. The gain in
the four low modes then makes the projected derivative integrable.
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

variable {a C : ℝ}

lemma derivative_measurable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f g : ℝ → Y} (h : ∀ r ∈ Ioi a, HasDerivAt f (g r) r) :
    AEStronglyMeasurable g (volume.restrict (Ioi a)) := by
  exact (aestronglyMeasurable_deriv f _).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => (h r hr).deriv)

lemma source_measurable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f g : ℝ → Y} (ha : 0 < a)
    (h : ∀ r ∈ Ioi a, HasDerivAt f (r ^ 2 • g r) r) :
    AEStronglyMeasurable g (volume.restrict (Ioi a)) := by
  have hm : Measurable (fun t : ℝ => (t ^ 2)⁻¹) := by fun_prop
  refine (hm.aestronglyMeasurable.smul (derivative_measurable h)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact inv_smul_smul₀ (sq_pos_of_pos (ha.trans hr)).ne' _

/-- Angular fields in the third equation. -/
structure Aspect where
  D : ℝ → AngularData
  κ : ℝ → Scalar
  e : ℝ → Sph → ℝ
  he : ∀ r, Integrable (e r) skyMeasure

namespace Aspect

variable (X : Aspect)

def eSize (r : ℝ) := ∫ x, ‖X.e r x‖ ∂skyMeasure
def K (r : ℝ) := ‖X.κ r‖
def z (r : ℝ) := density (X.D r).hz
def Z (r : ℝ) := ‖X.z r‖
def dz (r : ℝ) := density ((X.D r).rhs_integrable r (X.κ r) (X.he r))

lemma eSize_nonneg (t : ℝ) : 0 ≤ X.eSize t := integral_nonneg fun _ => norm_nonneg _

/-- Differential form of the third luminosity equation and continuity
up to the initial section. -/
structure Solves (a : ℝ) : Prop where
  continuous : ContinuousOn X.z (Ici a)
  equation : ∀ t ∈ Ioi a, HasDerivAt X.z (X.dz t) t

variable {X} {H W v : ℝ → ℝ}

lemma derivative_bound {t : ℝ} (ht : 0 ≤ t)
    (hD : (X.D t).Estimates C (H t) (W t) (X.Z t) (v t)) :
    ‖X.dz t‖ ≤ C * W t ^ 2 + (t * X.K t + t ^ 2 * X.eSize t) +
      C * (H t + W t) + X.K t * ‖X.z t‖ := by
  unfold dz
  rw [AngularData.density_rhs _ _ _ (X.he t)]
  refine ((norm_add_le _ _).trans (add_le_add hD.forcing_norm
    ((X.D t).remainder_norm ht (X.κ t) (X.he t)))).trans_eq ?_
  unfold K eSize z
  ring

lemma projected_bound {t : ℝ} (ht : 0 ≤ t)
    (hD : (X.D t).Estimates C (H t) (W t) (X.Z t) (v t)) :
    ‖translation (X.dz t)‖ ≤
      chargeFactor * (C * (H t ^ 2 + (|v t| + H t * W t) + W t ^ 2)) +
      ‖translation‖ * (t * X.K t + t ^ 2 * X.eSize t + X.K t * ‖X.z t‖) := by
  unfold dz
  rw [AngularData.density_rhs _ _ _ (X.he t), map_add]
  exact (norm_add_le _ _).trans (add_le_add hD.forcing_projected
    ((translation.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((X.D t).remainder_norm ht (X.κ t) (X.he t)) (norm_nonneg _))))

/-- Full dual growth followed by absolute integrability of the
translation derivatives. -/
theorem Solves.bounds (h : X.Solves a) (ha : 0 < a) (hC : 0 < C)
    (hD : ∀ t ∈ Ioi a, (X.D t).Estimates C (H t) (W t) (X.Z t) (v t))
    (hK : IntegrableOn (fun t => t * X.K t) (Ioi a))
    (he : IntegrableOn (fun t => t ^ 2 * X.eSize t) (Ioi a))
    (hn : ∀ t ∈ Ioi a, 0 ≤ H t)
    (hh : AEStronglyMeasurable H (volume.restrict (Ioi a)))
    (hw : AEStronglyMeasurable W (volume.restrict (Ioi a)))
    (hH : IntegrableOn (fun t => H t ^ 2) (Ioi a))
    (hW : IntegrableOn (fun t => W t ^ 2) (Ioi a))
    (hv : IntegrableOn v (Ioi a)) :
    Tendsto (fun t => X.Z t / Real.sqrt t) atTop (𝓝 0) ∧
    IntegrableOn (fun t => X.K t * X.Z t) (Ioi a) ∧
    IntegrableOn (fun t => translation (X.dz t)) (Ioi a) := by
  let F (t : ℝ) := C * W t ^ 2 + (t * X.K t + t ^ 2 * X.eSize t)
  let G (t : ℝ) := C * (H t + W t)
  have hKn : ∀ t ∈ Ioi a, 0 ≤ X.K t := fun _ _ => norm_nonneg _
  have hFn : ∀ t ∈ Ioi a, 0 ≤ F t := by
    intro t ht
    exact add_nonneg (mul_nonneg hC.le (sq_nonneg _))
      (add_nonneg (mul_nonneg (ha.trans ht).le (hKn _ ht))
        (mul_nonneg (sq_nonneg _) (X.eSize_nonneg _)))
  have hGn : ∀ t ∈ Ioi a, 0 ≤ G t :=
    fun t ht => mul_nonneg hC.le (add_nonneg (hn t ht) (hD t ht).w_nonneg)
  have hFi : IntegrableOn F (Ioi a) := (hW.const_mul C).add (hK.add he)
  have hGm : AEStronglyMeasurable G (volume.restrict (Ioi a)) :=
    aestronglyMeasurable_const.mul (hh.add hw)
  have hGi : IntegrableOn (fun t => G t ^ 2) (Ioi a) := by
    simpa only [G, mul_pow, IntegrableOn] using
      (integrable_sq_add hh hw hH hW).const_mul (C ^ 2)
  have hm := derivative_measurable h.equation
  have hz := derivative_growth ha h.continuous h.equation hm hKn
    (integrable_of_first_moment ha hK) hFn hFi hGn hGm hGi
    (fun t ht => derivative_bound (ha.trans ht).le (hD t ht))
  have hkz := integrable_coefficient_product ha h.continuous hz hKn hK
  refine ⟨hz, hkz, ?_⟩
  have hi := (((hH.add (hv.abs.add (integrable_mul_sq hh hw hH hW))).add hW).const_mul C).const_mul
    chargeFactor
  have hj := ((hK.add he).add hkz).const_mul ‖translation‖
  exact Integrable.mono' (hi.add hj) (translation.continuous.comp_aestronglyMeasurable hm)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      projected_bound (ha.trans ht).le (hD t ht))

end Aspect


end NullPenrose.Uniformization.Bondi
