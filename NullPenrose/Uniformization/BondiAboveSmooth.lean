module

public import NullPenrose.Uniformization.BondiAboveCharge
public import NullPenrose.ShearedComplete.BondiSmoothRN

/-!
# Smooth comparison immersions on a graph domain

Recover the full differentiability of the impact and horizon time
from the affine delay and leading angular shear of the physical sheet.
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

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Luminosity NullPenrose.Potential.Schauder NullPenrose.ChargedPenrose

namespace OnGraph

open Light

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (O : Observer) (Y : Smooth.Orders X)
  (h : X.SolvesAbove p C a) (d : SkyFamily.Differentiated X)
  {W U : EM.TwoForm}

local notation "R" => data C O Y h d
local notation "D" => SkyFamily.affine C O Y h.solves d

open NullPenrose.NonzeroImpactAndBalance NullPenrose.GeneralCoframeReduction
open scoped ContDiff

theorem smooth_intercept (hC : ContDiff ℝ ∞ C.radius) (hY : ContDiff ℝ ∞ Y.H)
    (hk : Conormal X) : Exterior.AmbientIntercept (R).toComplete ⊤ := by
  refine ⟨affineIntercept C O Y h.solves d,?_,?_⟩
  · have hD := hk.intercept C O Y h.solves d hC
    have hU : ContDiff ℝ ∞ O.U := Boosted.lift_smooth _ _ le_rfl
    have hx : ContDiff ℝ ∞ O.x := Boosted.act_smooth _ _ le_rfl
    have hf : ContDiff ℝ ∞ O.f := boost_smooth O
    have hF : ContDiff ℝ ∞ (affineIntercept C O Y h.solves d) :=
      ((hD.comp hx).smul contDiff_const).add ((hf.comp hx).smul
        ((hU.comp hx).clm_comp (((contDiff_const (c := (1/2 : ℝ))).smul (hY.comp hx)).clm_comp
          (smooth_dual (hU.comp hx)))))
    exact fun _ _ => hF.contDiffAt
  intro η
  change block (axes η) (_ + O.f (pt (sourceAt O η)) •
    (O.U (pt (sourceAt O η))).comp (((1/2:ℝ) • (Y.expansion h.solves).H (pt (sourceAt O η))).comp
      (dual (O.U (pt (sourceAt O η)))))) = ofPM (delay O (SkyFamily.affine C O Y h.solves d)
        (RN.sky η) : ℂ) (interceptShear O η (Y.expansion h.solves))
  rw [block_add,block_smul,block_identity (axes_frame η),block_smul,block_lift]
  refine (ofPM_decompose _).symm.trans ?_
  rw [plus_add,plus_smul,plus_smul,plus_one,
    plus_tracefree _ _ _ ((rays C O Y h d).endMetric (sourceAt O η)),
    mul_one,mul_zero,add_zero,minus_add,minus_smul,minus_smul,minus_identity,
    mul_zero,zero_add]
  rfl

def SmoothSheet {θ : Voltage} (Z : Test θ) (ψ : V3 → ℝ) :=
  ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ Z.b ∧
    ∀ x : V3, x ⬝ᵥ x = 1 → ∀ s, 0 ≤ s →
      ContDiffAt ℝ ∞ (Function.uncurry (Exterior.sheet Z ψ)) (s,x)

def SmoothRest :=
  ∃ O : Observer, (action O (Rest.momentum Y.m)).2 = 0 ∧
    ∃ (Z : Test uncharged) (ψ : V3 → ℝ), Z.a = C.areaRadius ∧ SmoothSheet Z ψ ∧
      Exterior.Schwarzschild (data C O Y h d).toComplete Z ψ

def SmoothDyonic (W U : EM.TwoForm) :=
  ∃ c k : ℝ, c^2 + k^2 = 1 ∧
    charge C (combine c k U W) = total C W U ∧ charge C (combine c (-k) W U) = 0 ∧
    ∃ O : Observer, (action O (Rest.momentum Y.m)).2 = 0 ∧
      ∃ (θ : Voltage) (Z : Test θ) (ψ : V3 → ℝ),
        Z.a = C.areaRadius ∧ RN.charge θ Z.a = total C W U ∧ SmoothSheet Z ψ ∧
        Exterior.ReissnerNordstrom (data C O Y h d).toComplete
          (radiation O (SkyFamily.affine C O Y h.solves d) (combine c (-k) W U) (combine c k U W)) Z ψ

variable (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))
  (hC : ContDiff ℝ ∞ C.radius) (hY : ContDiff ℝ ∞ Y.H) (hk : Conormal X)
include hp hC hY hk

theorem smooth_schwarzschild :
    let P := Rest.momentum Y.m
    let L := sqrt (‖P.2‖^2 + (C.areaRadius/2)^2)
    ‖P.2‖ < P.1 ∧ L ≤ P.1 ∧ (P.1 = L ↔ SmoothRest C Y h d) := by
  obtain ⟨ht,hb,hi⟩ := uncharged_bondi C Y h d hp
  refine ⟨ht,hb,hi.trans ?_⟩
  constructor
  · rintro ⟨O,hO,Z,ψ,hs⟩
    obtain ⟨q,hs',hq⟩ := hs.smooth_sheet (smooth_intercept C O Y h d hC hY hk)
    exact ⟨O,hO,Z.lifted,q,hs'.horizon.symm.trans (area C O Y h d),hq,hs'⟩
  rintro ⟨O,hO,Z,ψ,-,-,hs⟩
  exact ⟨O,hO,Z,ψ,hs⟩

theorem smooth_reissner_nordstrom (he : Uniform 4 X.e.val)
    (hs : SourceAbove C (Y.expansion h.solves) (Radiation.fromFields X) W U) :
    let P := Rest.momentum Y.m
    let Q := total C W U
    let L := sqrt (‖P.2‖^2 + (mCharged 0 Q C.areaRadius)^2)
    ‖P.2‖ < P.1 ∧ L ≤ P.1 ∧ (P.1 = L ↔ SmoothDyonic C Y h d W U) ∧
      (C.areaRadius < Q → L < P.1) := by
  obtain ⟨ht,hb,hi,ho⟩ := charged_bondi C Y h d he hs hp
  refine ⟨ht,hb,hi.trans ?_,ho⟩
  constructor
  · rintro ⟨c,k,hk',he',hb',O,hO,θ,Z,ψ,ha,hq,hh⟩
    obtain ⟨q,hh',hl⟩ := hh.smooth_sheet (smooth_intercept C O Y h d hC hY hk)
    exact ⟨c,k,hk',he',hb',O,hO,θ,Z.lifted,q,ha,hq,hl,hh'⟩
  rintro ⟨c,k,hk',he',hb',O,hO,θ,Z,ψ,ha,hq,-,hh⟩
  exact ⟨c,k,hk',he',hb',O,hO,θ,Z,ψ,ha,hq,hh⟩
end OnGraph

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
