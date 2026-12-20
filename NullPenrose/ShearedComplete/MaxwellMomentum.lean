module

public import NullPenrose.ShearedComplete.MaxwellCovariance
public import NullPenrose.ShearedComplete.ScreenMetric
public import NullPenrose.Characteristic.ShearedInvariant

/-!
# The Coulomb correction is a sky momentum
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


namespace RN

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

open FittedMomentumCone SkyMomentum

namespace Gauge

open Observer

variable (O : Observer)

open NullPenrose.ShearedFit.RN.Maxwell.Field

variable (S : Physical)
variable (D : Field)


def tail (θ φ : ℝ) : ℝ :=
  D.H S (nVec θ φ) / (S.T (nVec θ φ) + S.u (nVec θ φ))

lemma continuous_tail : C2 (tail S D) :=
  ((D.coulomb S).1.comp continuous_nVec).div
    ((S.time.continuous.add S.delay.continuous).comp continuous_nVec)
    (fun ω => (add_pos (S.positive _ (n_unit ω)) (S.upos _ (n_unit ω))).ne')

def measured (ν : ℝ) (θ φ : ℝ) :=
  S.fitted.measured ν θ φ + tail S D θ φ

theorem continuous_measured (ν : ℝ) : C2 (measured S D ν) :=
  Continuous.add (measured_cont S.fitted_smooth ν) (continuous_tail S D)

lemma intercept (η : Angle) :
    (O.physical S).u (n η) = O.factor η * S.u (n (O.source η)) := by
  change O.scale S.u (n η) = _
  rw [scale,O.x_eq]
  rfl

theorem boost_tail :
    (∫ η : Angle, tail (O.physical S) (field O S D) η.1 η.2 ∂skyProb) =
      SkyMomentum.pair O.v O.t (tail S D) := by
  let P := O.physical S
  let B := field O S D
  obtain ⟨g,hg,hpos,he⟩ := positive_near isCompact_S2 ⟨_,north_mem_S2⟩
    (k := 2) (P.time.add P.delay)
    (fun x hx => add_pos (P.positive x hx) (P.upos x hx))
  have e (η : Angle) : g (n η) = P.T (n η) + P.u (n η) := (he _ (n_unit η)).self_of_nhds
  have hc : Continuous fun x => B.H P x / g x :=
    (B.coulomb P).1.div hg.continuous (fun x => (hpos x).ne')
  calc
    _ = ∫ η : Angle, B.H P (n η) / g (n η) ∂skyProb :=
      integral_congr_ae (Eventually.of_forall fun η => by dsimp only; rw [e]; rfl)
    _ = _ := by
      apply O.change_variables hc (fun x => O.f x * (D.H S x / (S.T x + S.u x)))
      intro η
      dsimp only [B,P]
      rw [e,boost_H O S D η,time O S η,intercept O S η,← mul_add]
      have hf := (O.pos η).ne'
      change _ = O.factor η * _
      field_simp


def cost (ν : ℝ) := S.fitted.fixedEnergy ν +
  (∫ ω : Angle, D.H S (sky ω) / ((S.X ω).T + (S.X ω).u) ∂skyProb) / 2

theorem energy_eq (ν : ℝ) : SkyMomentum.energy (measured S D ν) = cost S D ν := by
  have h (ω : Angle) :
      D.H S (sky ω) / ((S.X ω).T + (S.X ω).u) = tail S D ω.1 ω.2 := by
    rw [S.radius,S.graph]
    rfl
  unfold cost SkyMomentum.energy fixedEnergy measured
  simp_rw [h]
  rw [integral_add (integrable_skyProb (Continuous.continuousOn (measured_cont S.fitted_smooth ν)))
      (integrable_skyProb (Continuous.continuousOn (continuous_tail S D))), add_div]

theorem pair_eq (ν : ℝ) :
    SkyMomentum.pair O.v O.t (measured S D ν) =
      2 * cost (O.physical S) (field O S D) ν := by
  unfold measured
  rw [SkyMomentum.pair_add (measured_cont S.fitted_smooth ν) (continuous_tail S D),
    ← boost_tail, cost, O.measured_energy]
  simp_rw [(O.physical S).radius,(O.physical S).graph]
  unfold tail sky
  ring

open NullPenrose.ChargedPenrose

variable {ν : ℝ}

def threshold (ν : ℝ) := mCharged ν (D.totalCharge S) S.aC

theorem threshold_pos (hν : 0 ≤ ν) : 0 < threshold S D ν :=
  mCharged_pos S.aC_pos hν

theorem boost_threshold (ν : ℝ) :
    threshold (O.physical S) (field O S D) ν = threshold S D ν := by
  rw [threshold,threshold,O.area_invariant,boost_total]

/-- A fixed-frame estimate applied after tilting the section gives the
invariant mass bound with the full electric and magnetic charge. -/
theorem invariant_of_bound (h : D.Equations S) (hν : 0 ≤ ν)
    (hb : ∀ (P : Physical) (B : Field), B.Equations P → threshold P B ν ≤ cost P B ν) :
    √(‖SkyMomentum.dipole (measured S D ν)‖ ^ 2 + threshold S D ν ^ 2) ≤ cost S D ν := by
  rw [← energy_eq]
  apply SkyMomentum.invariant (continuous_measured S D ν) (threshold_pos S D hν)
  intro v hv t
  let U : Observer := ⟨v,t,hv⟩
  have hb' := hb _ _ (transformed S D U h)
  rw [boost_threshold] at hb'
  exact (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (pair_eq U S D ν).symm

end Gauge

end Maxwell

end RN


end

end NullPenrose.ShearedFit
