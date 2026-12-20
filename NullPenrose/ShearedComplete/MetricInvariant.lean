module

public import NullPenrose.ShearedComplete.MetricObserved
public import NullPenrose.Characteristic.ShearedInvariant

/-!
# Invariant finite null Penrose inequality from the level metrics

The area, energy and three spatial moments use the original metric,
connection and pressure. The proof constructs a parallel coframe,
normalizes the comparison on the full sky of each observer, solves the
finite momentum and pressure equations and computes the graph fields.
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

lemma area_cont : Continuous (fun ω => Real.sqrt (skyBlock S.q ω 0).det) := by
  have he : (fun ω => Real.sqrt (skyBlock S.q ω 0).det) =
      fun ω => S.rawVolume (0,nVec ω.1 ω.2) :=
    funext fun ω => congrArg Real.sqrt (det_block (axes_frame ω) _).symm
  rw [he]
  exact S.rawDet_C4.continuous.sqrt.comp (continuous_const.prodMk continuous_nVec)

lemma area_integrable : Integrable (fun ω => Real.sqrt (skyBlock S.q ω 0).det) skyProb :=
  integrable_skyProb S.area_cont.continuousOn

lemma aC_pos : 0 < S.aC :=
  Real.sqrt_pos.mpr (integral_pos_sky (fun ω => Real.sqrt_pos.mpr
    (S.det_pos ω 0 ⟨le_rfl,(S.hT _ (nVec_dot_self _ _)).le⟩)) S.area_integrable)

include hW he hp hd hp₀ hc

theorem measured_cont : C2 (S.rawMeasured W p ν) := by
  rw [← S.intrinsic_measured W e p hW he hp hd hp₀ ν hc]
  exact FittedMomentumCone.measured_cont (S.induced W e p hW he hp hd hp₀).fitted_smooth ν

theorem energy_integrable :
    Integrable (fun ω : ℝ × ℝ => S.rawMeasured W p ν ω.1 ω.2) skyProb :=
  integrable_skyProb (S.measured_cont W e p hW he hp hd hp₀ hc).continuousOn

theorem dipole_integrable :
    Integrable (fun ω : ℝ × ℝ => S.rawMeasured W p ν ω.1 ω.2 •
      (WithLp.toLp 2 (nVec ω.1 ω.2) : FiniteInequality.E3)) skyProb :=
  SkyMomentum.int_dipole (S.measured_cont W e p hW he hp hd hp₀ hc)

theorem pair_integrable (v : V3) (t : ℝ) :
    Integrable (fun ω : ℝ × ℝ => Boost.fac v t (nVec ω.1 ω.2) *
      S.rawMeasured W p ν ω.1 ω.2) skyProb :=
  SkyMomentum.int_pair (S.measured_cont W e p hW he hp hd hp₀ hc) v t

theorem boosted_bound (hν : 0 ≤ ν) (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    2 * mν ν S.aC ≤ SkyMomentum.pair v t (S.rawMeasured W p ν) := by
  rw [← S.intrinsic_measured W e p hW he hp hd hp₀ ν hc,
    ← S.induced_area W e p hW he hp hd hp₀]
  exact (S.induced W e p hW he hp hd hp₀).boosted_bound hν v hv t

theorem invariant (hν : 0 ≤ ν) :
    Real.sqrt (‖SkyMomentum.dipole (S.rawMeasured W p ν)‖ ^ 2 + mν ν S.aC ^ 2) ≤
      SkyMomentum.energy (S.rawMeasured W p ν) := by
  rw [← S.intrinsic_measured W e p hW he hp hd hp₀ ν hc,
    ← S.induced_area W e p hW he hp hd hp₀]
  exact (S.induced W e p hW he hp hd hp₀).thm_invariant hν

theorem future_timelike (hν : 0 ≤ ν) :
    ‖SkyMomentum.dipole (S.rawMeasured W p ν)‖ < SkyMomentum.energy (S.rawMeasured W p ν) := by
  rw [← S.intrinsic_measured W e p hW he hp hd hp₀ ν hc]
  exact (S.induced W e p hW he hp hd hp₀).future_timelike hν

theorem invariant_equality (hν : 0 ≤ ν) :
    SkyMomentum.energy (S.rawMeasured W p ν) =
      Real.sqrt (‖SkyMomentum.dipole (S.rawMeasured W p ν)‖ ^ 2 + mν ν S.aC ^ 2) ↔
        ∃ O : Observer, (O.physical (S.induced W e p hW he hp hd hp₀)).SchwarzschildData ν := by
  rw [← S.intrinsic_measured W e p hW he hp hd hp₀ ν hc,
    ← S.induced_area W e p hW he hp hd hp₀]
  exact (S.induced W e p hW he hp hd hp₀).thm_invariant_eq hν

end ScreenMetric


end

end NullPenrose.ShearedFit
