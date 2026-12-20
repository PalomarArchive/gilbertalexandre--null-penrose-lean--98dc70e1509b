module

public import NullPenrose.Characteristic.CoefficientMonotone

/-!
# Sharp invariant Penrose theorem for Gaussian null segments

Every coefficient at least one third works, with the same equality
case. Necessity already holds for smooth metrics with vanishing null
stress, marginal initial surface and constant final time.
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

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

open FiniteInequality Mobius

namespace Segment

variable (D : Segment) (S : Sky D.geometry) {ν τ : ℝ}
  (h : D.geometry.EnergyCondition ν) (hν : 0 ≤ ν) (hτ : 1/3 ≤ τ)

include S hν in
lemma positive : 0 < mν ν D.geometry.aC := by
  have ha : 0 < D.geometry.aC := S.area ▸ S.normalized.S.aC_pos
  rw [mν]
  positivity

include h hν hτ

theorem threshold_energy : mν ν D.geometry.aC ≤ SkyMomentum.energy (S.aspect τ ν) :=
  (D.mass_bound S h hν).trans (((S.mass_le (D.timelike S h hν))).trans
    (S.energy_mono ν hτ))

theorem threshold_boosted (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    2 * mν ν D.geometry.aC ≤ SkyMomentum.pair v t (S.aspect τ ν) := by
  rw [Lorentz.observed S hv]
  exact mul_le_mul_of_nonneg_left
    (D.threshold_energy ((Lorentz.observer hv t).relabel S) h hν hτ) (by norm_num)

theorem threshold :
    Real.sqrt (‖SkyMomentum.dipole (S.aspect τ ν)‖ ^ 2 + mν ν D.geometry.aC ^ 2) ≤
      SkyMomentum.energy (S.aspect τ ν) :=
  SkyMomentum.invariant (S.aspect_cont τ ν) (D.positive S hν) (D.threshold_boosted S h hν hτ)

theorem threshold_rigidity :
    SkyMomentum.energy (S.aspect τ ν) =
        Real.sqrt (‖SkyMomentum.dipole (S.aspect τ ν)‖ ^ 2 + mν ν D.geometry.aC ^ 2) ↔
      ∃ B : Sky D.geometry, B.normalized.Radial ν := by
  constructor
  · intro he
    obtain ⟨v,t,hv,hp⟩ := (SkyMomentum.invariant_eq_iff (S.aspect_cont τ ν)
      (D.positive S hν) (D.threshold_boosted S h hν hτ)).mp he
    rw [Lorentz.observed S hv] at hp
    let B := (Lorentz.observer hv t).relabel S
    refine ⟨B,(D.radial_iff B h hν).mp (le_antisymm ?_ (D.threshold_energy B h hν le_rfl))⟩
    exact (B.energy_mono ν hτ).trans (mul_left_cancel₀ two_ne_zero hp).le
  · rintro ⟨B,hb⟩
    rw [D.radial_aspect S h hb τ (1/3)]
    exact (D.sharp S h hν).mpr ⟨B,hb⟩

omit h hτ in
theorem optimal :
    (∀ Q : Segment, Q.geometry.EnergyCondition ν → ∀ A : Sky Q.geometry,
      Real.sqrt (‖SkyMomentum.dipole (A.aspect τ ν)‖ ^ 2 + mν ν Q.geometry.aC ^ 2) ≤
        SkyMomentum.energy (A.aspect τ ν)) ↔ 1/3 ≤ τ := by
  constructor
  · intro H
    by_contra! hh
    obtain ⟨Q,_,_,_,_,he,A,_,hl,_⟩ := AffineSphere.Profile.spacetime_sharp hν hh
    have hm : mν ν Q.geometry.aC ≤ SkyMomentum.energy (A.aspect τ ν) := by
      apply le_trans _ (H Q he A)
      exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).ge.trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))))
    exact hl.not_ge hm
  · exact fun ht Q he A => Q.threshold A he hν ht

end Segment

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
