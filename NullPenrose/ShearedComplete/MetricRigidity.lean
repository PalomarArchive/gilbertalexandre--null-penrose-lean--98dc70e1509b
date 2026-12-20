module

public import NullPenrose.ShearedComplete.MetricRest

/-!
# Sharp invariant equality for the input characteristic metric

The equalities quantify a single boost. No coframe, trial field,
angular inverse, auxiliary pressure or prescribed observer family
appears on either side of the equivalence.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace ScreenMetric

variable (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))
    {ν : ℝ} (hc : S.Cross S.intrinsicGauss W e p ν)

include hW he hp hd hp₀ hc

theorem observed_equality (hν : 0 ≤ ν) (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    SkyMomentum.pair v t (S.rawMeasured W p ν) = 2 * mν ν S.aC ↔
      S.RestFields W e p ν v t := by
  let P := S.induced W e p hW he hp hd hp₀
  rw [← S.intrinsic_measured W e p hW he hp hd hp₀ ν hc,
    ← S.induced_area W e p hW he hp hd hp₀]
  exact (P.boosted_equality hν ⟨v,t,hv⟩).trans
    (S.observer_iff W e p hW he hp hd hp₀ hc ⟨v,t,hv⟩)

theorem rest_iff (hν : 0 ≤ ν) :
    SkyMomentum.energy (S.rawMeasured W p ν) =
      Real.sqrt (‖SkyMomentum.dipole (S.rawMeasured W p ν)‖ ^ 2 + mν ν S.aC ^ 2) ↔
        ∃ v : V3, ∃ t : ℝ, v ⬝ᵥ v = 1 ∧ S.RestFields W e p ν v t := by
  rw [S.invariant_equality W e p hW he hp hd hp₀ hc hν]
  constructor
  · rintro ⟨O,h⟩
    exact ⟨O.v,O.t,O.unit,(S.observer_iff W e p hW he hp hd hp₀ hc O).mp h⟩
  · rintro ⟨v,t,hv,h⟩
    exact ⟨⟨v,t,hv⟩,(S.observer_iff W e p hW he hp hd hp₀ hc ⟨v,t,hv⟩).mpr h⟩

end ScreenMetric


end

end NullPenrose.ShearedFit
