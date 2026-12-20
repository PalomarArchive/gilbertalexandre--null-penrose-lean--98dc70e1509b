module

public import NullPenrose.Characteristic.BoostJacobian

/-!
# Change of sky for continuous data

Smooth approximation extends the change-of-angle formula to C⁰
integrands, as needed for the matter energy and the pressure.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential


namespace Boost

lemma density_int (v : V3) (t : ℝ) {f : V3 → ℝ} (hf : Continuous f) :
    Integrable (fun ω : ℝ × ℝ => f (act v t (nVec ω.1 ω.2)) / fac v t (nVec ω.1 ω.2)^2)
      skyProb :=
  integrable_skyProb (((hf.comp (act_C2 v t).continuous).comp continuous_nVec).div
    (((fac_C2 v t).continuous.comp continuous_nVec).pow 2) fun _ =>
      pow_ne_zero _ (fac_pos _ _ _).ne').continuousOn

lemma density_dist {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ)
    {f g : V3 → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (h : ∀ x, dist (f x) (g x) < ε) :
    dist (∫ ω : ℝ × ℝ, f (act v t (nVec ω.1 ω.2)) / fac v t (nVec ω.1 ω.2)^2 ∂skyProb)
      (∫ ω : ℝ × ℝ, g (act v t (nVec ω.1 ω.2)) / fac v t (nVec ω.1 ω.2)^2 ∂skyProb) ≤ ε := by
  rw [dist_eq_norm, ← integral_sub (density_int _ _ hf) (density_int _ _ hg)]
  have hi := density_int v t (continuous_const (y := ε))
  apply (norm_integral_le_of_norm_le hi ?_).trans
  · have he := integral_comp_act hv t (f := fun _ => ε) contDiff_const
    exact le_of_eq (by simpa using he)
  · refine Eventually.of_forall fun ω => ?_
    rw [← sub_div, norm_div, Real.norm_of_nonneg (sq_nonneg _), ← dist_eq_norm]
    exact div_le_div_of_nonneg_right (h _).le (sq_nonneg _)

/-- A continuous function on the ambient space may be pulled back
along the boosted sphere with the usual conformal Jacobian. -/
theorem integral_comp_act_continuous {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ)
    {f : V3 → ℝ} (hf : Continuous f) :
    ∫ ω : ℝ × ℝ, f (act v t (nVec ω.1 ω.2)) / fac v t (nVec ω.1 ω.2) ^ 2 ∂skyProb =
      ∫ ω : ℝ × ℝ, f (nVec ω.1 ω.2) ∂skyProb := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨g, hg, he, -⟩ := hf.exists_contDiff_approx 1
    (ε := fun _ => ε / 2) continuous_const (fun _ => half_pos hε)
  have hg' : ContDiff ℝ 1 g := hg
  have h₁ := density_dist hv t hg'.continuous hf he
  have h₂ := density_dist hv 0 hg'.continuous hf he
  rw [integral_comp_act hv t hg', dist_comm] at h₁
  simp only [act_zero hv (nVec_unit _ _), fac_zero hv (nVec_unit _ _), one_pow, div_one] at h₂
  exact (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves ε))

end Boost

end

end NullPenrose.Characteristic
