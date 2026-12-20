module

public import NullPenrose.Characteristic.SkyChange
public import NullPenrose.ShearedComplete.SchwarzschildData

/-!
# The invariant finite null Penrose inequality on a rotating sheared cone

Input consists of a single finite physical characteristic segment.
The clock, optical frame, torsion and matter of each observer are
constructed before solving its comparison problem. No balance law,
comparison fit, pressure evolution, exterior vacuum solution or
boosted family is an input.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

open FittedMomentumCone FiniteInequality SkyMomentum

namespace Physical

variable (S : Physical) {ν : ℝ}

/-- Spatial part of the geometric graph momentum. -/
def dipole (ν : ℝ) : FiniteInequality.E3 := SkyMomentum.dipole (S.fitted.measured ν)

lemma mass_positive (hν : 0 ≤ ν) : 0 < mν ν S.aC := by
  have h := S.aC_pos
  unfold mν
  positivity

theorem boosted_bound (hν : 0 ≤ ν) (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    2 * mν ν S.aC ≤ pair v t (S.fitted.measured ν) := by
  let O : Observer := ⟨v,t,hv⟩
  have h := (O.physical S).fixed_bound hν
  rw [O.area_invariant S, O.measured_energy] at h
  change _ ≤ pair v t (S.fitted.measured ν) / 2 at h
  linarith

theorem boosted_equality (hν : 0 ≤ ν) (O : Observer) :
    pair O.v O.t (S.fitted.measured ν) = 2 * mν ν S.aC ↔
      (O.physical S).SchwarzschildData ν := by
  rw [← (O.physical S).fixed_equality hν, O.measured_energy, O.area_invariant]
  constructor <;> intro h <;> linarith

/-- The invariant inequality, including a nonnegative cosmological correction. -/
theorem thm_invariant (hν : 0 ≤ ν) :
    Real.sqrt (‖S.dipole ν‖ ^ 2 + mν ν S.aC ^ 2) ≤ S.fitted.fixedEnergy ν :=
  invariant (measured_cont S.fitted_smooth ν) (S.mass_positive hν) (S.boosted_bound hν)

/-- An equality observer has Schwarzschild or Schwarzschild–AdS
constrained data on the entire original segment in its own affine
normalization. The converse uses the same computed energy. -/
theorem thm_invariant_eq (hν : 0 ≤ ν) :
    S.fitted.fixedEnergy ν = Real.sqrt (‖S.dipole ν‖ ^ 2 + mν ν S.aC ^ 2) ↔
      ∃ O : Observer, (O.physical S).SchwarzschildData ν := by
  refine (invariant_eq_iff (measured_cont S.fitted_smooth ν) (S.mass_positive hν)
    (S.boosted_bound hν)).trans ?_
  constructor
  · rintro ⟨v,t,hv,h⟩
    exact ⟨⟨v,t,hv⟩, (S.boosted_equality hν ⟨v,t,hv⟩).mp h⟩
  · rintro ⟨O,h⟩
    exact ⟨O.v,O.t,O.unit,(S.boosted_equality hν O).mpr h⟩

theorem future_timelike (hν : 0 ≤ ν) : ‖S.dipole ν‖ < S.fitted.fixedEnergy ν := by
  apply lt_of_lt_of_le _ (S.thm_invariant hν)
  exact Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (sq_pos_of_pos (S.mass_positive hν)))

end Physical

end

end NullPenrose.ShearedFit
