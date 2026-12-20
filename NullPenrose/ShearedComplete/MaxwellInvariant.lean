module

public import NullPenrose.Restart.ChargedEquality
public import NullPenrose.ShearedComplete.MaxwellDominant

/-!
# The charged inequality for arbitrary shear in the metric variables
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

open RN.Maxwell
open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)
open RN.Maxwell.Field
open RN
open Observer (n_unit)

variable (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))
    (D : Maxwell.Field) (ω : RN.Angle) {s : ℝ}

open NullPenrose.ShearedFit.Tilt (gram gram_nonneg gram_sq)
open Maxwell.Gauge

open NullPenrose.ChargedPenrose

theorem charge_bound {ν : ℝ} (hν : 0 ≤ ν) (P : Physical) (B : Maxwell.Field)
    (hB : B.Equations P) : threshold P B ν ≤ cost P B ν := by
  obtain ⟨F,hF,hQ,-,hH,-⟩ := B.orient P hB
  have hq : 0 ≤ F.Q P := (B.total_nonneg P).trans hQ.ge
  have h := charged_energy (F.coulomb P) (F.electric P hF) hq hν
    (fun _ ht Z => F.laws P Z hF ht)
  unfold observed at h
  simp_rw [hQ,hH] at h
  exact h

include hW he hp hp₀

/-- The graph aspect, charge and area are all evaluated in the original
metric. The spacetime matter condition is imposed only on the difference
between the full stress tensor and the Maxwell stress tensor. -/
theorem charged_sheet {ν : ℝ} (hc : S.Cross S.intrinsicGauss W e p ν) (hν : 0 ≤ ν)
    (hf : S.ClosedFields D)
    (hm : ∀ w : RN.Angle, ∀ t ∈ Icc 0 (S.T (sky w)), S.remaining W e D w t) :
    let F := S.chargedAspect W p D ν
    Integrable (fun w : RN.Angle => F w.1 w.2) skyProb ∧
    Integrable (fun w : RN.Angle =>
      F w.1 w.2 • (WithLp.toLp 2 (sky w) : FiniteInequality.E3)) skyProb ∧
    ‖SkyMomentum.dipole F‖ < SkyMomentum.energy F ∧
    √(‖SkyMomentum.dipole F‖^2 + mCharged ν (S.charge D) S.aC ^ 2) ≤ SkyMomentum.energy F := by
  have hD := S.dominant_of_remaining W e D hm
  let A := S.induced W e p hW he hp hD hp₀
  have hA := S.induced_equations W e p hW he hp hD hp₀ D hf hm
  have h := invariant_of_bound A D hA hν (charge_bound hν)
  have ht := threshold_pos A D hν
  have hL : ‖SkyMomentum.dipole (measured A D ν)‖ < cost A D ν :=
    lt_of_lt_of_le (Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (sq_pos_of_pos ht))) h
  dsimp only
  rw [← S.induced_aspect W e p hW he hp hD hp₀ D ν hc,
    ← S.induced_area W e p hW he hp hD hp₀,← S.induced_charge W e p hW he hp hD hp₀ D,
    energy_eq]
  exact ⟨integrable_skyProb (continuous_measured A D ν).continuousOn,
    SkyMomentum.int_dipole (continuous_measured A D ν),hL,h⟩

end ScreenMetric

end

end NullPenrose.ShearedFit
