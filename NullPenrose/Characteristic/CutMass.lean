module

public import NullPenrose.Characteristic.CutRadial

/-!
# The invariant finite-cut bound and rest-frame rigidity

The equality condition now quantifies a physical relabeling of the
actual observation. The normalized affine levels of that relabeling
have radial constrained fields.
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

variable (D : Segment) (S : Sky D.geometry) {ν : ℝ} (h : D.geometry.EnergyCondition ν)
    (hν : 0 ≤ ν)

include h hν

theorem radial_iff :
    S.energy ν = mν ν D.geometry.aC ↔ S.normalized.Radial ν := by
  rw [Sky.energy,D.aspect_normalized S h,← S.area]
  exact (D.admissible h S).fixed hν

theorem mass_bound : mν ν D.geometry.aC ≤ S.mass ν := by
  obtain ⟨B,hm,_⟩ := S.rest_sky (D.timelike S h hν)
  rw [hm]
  have he := D.penrose B h hν
  exact (le_trans (le_abs_self _) (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))).trans he

theorem mass_iff :
    S.mass ν = mν ν D.geometry.aC ↔ ∃ B : Sky D.geometry, B.normalized.Radial ν := by
  constructor
  · intro he
    obtain ⟨B,hm,_⟩ := S.rest_sky (D.timelike S h hν)
    exact ⟨B,(D.radial_iff B h hν).mp (hm.symm.trans he)⟩
  · rintro ⟨B,hb⟩
    exact le_antisymm ((S.mass_eq B ν).le.trans ((B.mass_le (D.timelike B h hν)).trans
      ((D.radial_iff B h hν).mpr hb).le)) (D.mass_bound S h hν)

theorem radial_rest (hr : S.normalized.Radial ν) : S.dipole ν = 0 := by
  exact (S.at_rest (D.timelike S h hν)).mp (((D.mass_iff S h hν).mpr ⟨S,hr⟩).trans
    ((D.radial_iff S h hν).mpr hr).symm)

theorem rest_radial (h₀ : S.dipole ν = 0) :
    S.mass ν = mν ν D.geometry.aC ↔ S.normalized.Radial ν := by
  rw [(S.at_rest (D.timelike S h hν)).mpr h₀,D.radial_iff S h hν]

theorem sharp :
    S.energy ν = Real.sqrt (‖S.dipole ν‖ ^ 2 + mν ν D.geometry.aC ^ 2) ↔
      ∃ B : Sky D.geometry, B.normalized.Radial ν := by
  have ht := D.timelike S h hν
  have hp : 0 < mν ν D.geometry.aC := by
    have ha : 0 < D.geometry.aC := S.area ▸ S.normalized.S.aC_pos
    rw [mν]
    positivity
  rw [← D.mass_iff S h hν]
  have he := S.mass_sq ht
  have hs := Real.sq_sqrt (show 0 ≤ ‖S.dipole ν‖ ^ 2 + mν ν D.geometry.aC ^ 2 by positivity)
  rw [← sq_eq_sq₀ (S.energy_pos ht).le (Real.sqrt_nonneg _),
    ← sq_eq_sq₀ (S.mass_pos ht).le hp.le]
  exact ⟨fun h => by linarith,fun h => by linarith⟩

end Segment

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
