module

public import NullPenrose.Uniformization.SachsSegmentTerminal
public import NullPenrose.Uniformization.BondiCompactLimit

/-!
# Variation and explicit conformal observations under finite integral energy

Outside a compact interval the derivative is the projected luminosity
equation. The original smooth density handles the compact interval.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Solves

open Rest.Affine.Compact.Profiles GeometricPullback

variable {X : Fields} {p : Ex} {a : ℝ} (h : X.Solves p a)

include h

theorem variation : IntegrableOn (deriv X.normalized) (Ioi a) := by
  let s := Sobolev.scale p
  obtain ⟨R,hR,hs⟩ := h.exterior
  let F := h.cuts hR hs
  let B := X.endData p F
  have hb : B.Solves R := h.evolution hR hs
  obtain ⟨T,hT,ht⟩ := hb.exterior
  rw [← Ioc_union_Ioi_eq_Ioi (hR.trans hT).le,integrableOn_union]
  constructor
  · have hc : Continuous (deriv X.normalized) := by
      rw [show deriv X.normalized = Rest.Affine.Compact.Profiles.moments ∘ X.z.dot.continuousMap from
        funext fun r => (moment_derivative X r).deriv]
      exact Rest.Affine.Compact.Profiles.moments.continuous.comp X.z.dot.continuousMap_cont
    exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine (hb.rates hT ht).derivative_int.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h₀
  have hd := hb.transfer_derivative (hT.trans h₀)
  exact (hd.congr_of_eventuallyEq (f₁ := X.normalized) (by
    filter_upwards [Ioi_mem_nhds (hT.trans h₀)] with r hr
    exact X.normalized_eq (F := F) p (h.represents_cuts hR hs hr.le))).deriv.symm

theorem observed_limit {P : ℝ × Fit.E3} (hP : Tendsto X.normalized atTop (𝓝 P)) :
    ∃ (ρ : ℝ → Sph → ℝ) (F : ℝ → V3 → V3) (b : ℝ → ℝ),
      Tendsto (fun r => Real.sqrt r * b r) atTop (𝓝 0) ∧
      (∀ᶠ r in atTop, Close (b r) (ρ r) (F r) ∧
        (∀ x, 0 < ρ r x) ∧ PositiveDiffeo (F r) ∧
        (∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
          (∑ i, (∑ j, (X.g j i).atPoint r x * u j) * v i) =
          ρ r x ^ 2 * (fderiv ℝ (F r) (pt x) u ⬝ᵥ fderiv ℝ (F r) (pt x) v)) ∧
        ∀ τ, IsCharge (ρ r) (fun x => CK.lift (F r (pt x)))
          (X.aspect τ r) (X.physical ρ F τ r)) ∧
      ∀ τ, Tendsto (X.physical ρ F τ) atTop (𝓝 P) := by
  obtain ⟨M,ρ,F,d,hM,hd,hc,ht⟩ := h.bondi_limit
  obtain rfl : M = P := tendsto_nhds_unique hM hP
  refine ⟨ρ,F,fun r => (1 + 2 * Sobolev.morreyCost p) * d r,?_,?_,ht⟩
  · simpa only [mul_zero,mul_left_comm (1 + 2 * Sobolev.morreyCost p)]
      using hd.const_mul (1 + 2 * Sobolev.morreyCost p)
  filter_upwards [hc] with r hr
  exact ⟨aligned hr.1,hr.1.positive,hr.1.diffeo,hr.1.pullback,hr.2⟩

end Solves

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
