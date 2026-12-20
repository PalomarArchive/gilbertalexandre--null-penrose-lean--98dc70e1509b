module

public import NullPenrose.Uniformization.BondiRates

/-!
# From projected evolution to the luminosity end

This interface separates the radial evolution from the angular
replacement of the charge weight. The specified comparison estimate
is needed only on a neighbourhood of infinity.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


open NullPenrose.FiniteInequality NullPenrose.ChargedPenrose NullPenrose.BondiAdS

/-- Consequences of the radial estimates and the projected third equation. -/
structure ProjectedMoments where
  R₀ : ℝ
  hR₀ : 0 < R₀
  H : ℝ → ℝ
  W : ℝ → ℝ
  Z : ℝ → ℝ
  v : ℝ → ℝ
  decayH : Tendsto (fun r => Real.sqrt r * H r) atTop (𝓝 0)
  decayW : Tendsto (fun r => Real.sqrt r * W r) atTop (𝓝 0)
  growthZ : Tendsto (fun r => Z r / Real.sqrt r) atTop (𝓝 0)
  decayV : Tendsto (fun r => r * v r) atTop (𝓝 0)
  Ez : ℝ → ℝ
  Dz : ℝ → E3
  Ez' : ℝ → ℝ
  Dz' : ℝ → E3
  hEz : ∀ r, R₀ < r → HasDerivAt Ez (Ez' r) r
  hDz : ∀ r, R₀ < r → HasDerivAt Dz (Dz' r) r
  intE : IntegrableOn Ez' (Ioi R₀)
  intD : IntegrableOn Dz' (Ioi R₀)

/-- Use the actual maximum error on the entire end. Its eventual bound
suffices for the limit and imposes no smallness on inner sections. -/
def moments (X : ProjectedMoments) (En : ℝ → ℝ) (Dv : ℝ → E3) (C₁ C₂ : ℝ)
    (h : ∀ᶠ r in atTop,
      |En r - X.Ez r| ≤ chargeError C₁ C₂ X.H X.W X.Z X.v r ∧
      ‖Dv r - X.Dz r‖ ≤ chargeError C₁ C₂ X.H X.W X.Z X.v r) : LuminosityEnd where
  R₀ := X.R₀
  hR₀ := X.hR₀
  Ez := X.Ez
  Dz := X.Dz
  Ez' := X.Ez'
  Dz' := X.Dz'
  hEz := X.hEz
  hDz := X.hDz
  intE := X.intE
  intD := X.intD
  En := En
  Dv := Dv
  err r := max |En r - X.Ez r| ‖Dv r - X.Dz r‖
  errE _ _ := le_max_left _ _
  errD _ _ := le_max_right _ _
  err_lim := squeeze_zero' (Eventually.of_forall fun _ => (abs_nonneg _).trans (le_max_left _ _))
    (h.mono fun _ hr => max_le hr.1 hr.2)
    (chargeError_tendsto C₁ C₂ X.decayH X.decayW X.growthZ X.decayV)

end NullPenrose.Uniformization.Bondi
