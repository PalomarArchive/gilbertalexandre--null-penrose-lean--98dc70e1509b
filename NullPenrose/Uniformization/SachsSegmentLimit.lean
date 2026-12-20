module

public import NullPenrose.Uniformization.SachsSegmentVariation

/-!
# Bondi bounds from one sheet with integral energy

For each aligned choice the same four-vector is measured in every fixed
connection convention. The Maxwell statement uses the initial electric
and magnetic fluxes of the two-form on the same cylinder.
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

namespace Cylinder.Foliation

variable {D : Cylinder} {a r : ℝ} {X : Fields} {p : Ex} {L : D.Foliation a}
    (H : L.Represents X) (h : X.Solves p a)

namespace Represents

open GeometricPullback

include H h

lemma area_integral : Integrable (EM.initialDensity D.M) skyMeasure :=
  (H.segment h (show a < a + 1 by linarith)).geometry.density_integrable

lemma area_positive : 0 < D.areaRadius := by
  let R := H.segment h (show a < a + 1 by linarith)
  have he : 0 < ∫ x, R.geometry.density x ∂skyMeasure := by
    refine (integral_pos_iff_support_of_nonneg (fun x => (R.geometry.density_pos x).le)
      R.geometry.density_integrable).mpr ?_
    have hs : Function.support R.geometry.density = univ :=
      eq_univ_of_forall fun x => (R.geometry.density_pos x).ne'
    rw [hs,measure_univ]
    exact zero_lt_one
  exact Real.sqrt_pos.mpr he

lemma flux_integrals (W : EM.TwoForm) :
    Integrable (fun x => EM.initialDensity D.M x * W.electric (0,pt x)) skyMeasure ∧
    Integrable (fun x => W.density (0,pt x)) skyMeasure := by
  let R := H.segment h (show a < a + 1 by linarith)
  exact ⟨(R.geometry.density_cont.mul (W.electric_C2.continuous.comp (continuous_const.prodMk
    continuous_pt))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (W.density_C2.continuous.comp (continuous_const.prodMk
      continuous_pt)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

theorem bondi_penrose (hd : D.Dominant) :
    ∃ P : ℝ × Fit.E3, Real.sqrt (‖P.2‖ ^ 2 + (D.areaRadius / 2) ^ 2) ≤ P.1 ∧
      Tendsto X.normalized atTop (𝓝 P) ∧
      (∃ e, X.AlignedFamily p e) ∧
      ∀ e, X.AlignedFamily p e → ∀ τ,
        Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
          atTop (𝓝 P) := by
  simpa only [div_pow,show (2:ℝ)^2 = 4 by norm_num] using
    h.bondi_penrose (H.terminal h hd)

theorem maxwell_bondi {W V : EM.TwoForm} (hc : D.Charged W V) (hm : L.Matter X) :
    ∃ P : ℝ × Fit.E3,
      Real.sqrt (‖P.2‖ ^ 2 + mCharged 0 (EM.initialCharge D.M W) D.areaRadius ^ 2) ≤ P.1 ∧
      Tendsto X.normalized atTop (𝓝 P) ∧
      (∃ e, X.AlignedFamily p e) ∧
      ∀ e, X.AlignedFamily p e → ∀ τ,
        Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
          atTop (𝓝 P) :=
  h.maxwell_bondi (H.charged_segments h hc hm)

end Represents

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
