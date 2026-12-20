module

public import NullPenrose.Uniformization.FGMaxwellBoundary


/-!
# Volume and pressure loss for nearly sharp charged observations

Retaining the positive terms of the finite charged comparison gives
vanishing volume loss and bounded RMS intercepts. These statements hold
on either side of the extremal radius.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace BoundaryMaxwell

open EM
variable {A : Data} {B : A.Atlas} {S : Source} {O : Observer}
  {G : A.GeneratorFlow 5} {W U : TwoForm} {P : ℝ → Cyl → Event}

open NullPenrose.ChargedPenrose
open RN

/-- The finite restart argument leaves both the initial pressure and the
AdS volume loss available even above the extremal charge. -/
theorem price (X : ChargedData) :
    X.ri2p0 + X.ν * X.Bvol ≤ 2 * (X.En - mCharged X.ν X.Q X.aC) := by
  have ha := X.haC
  have hn := X.hν
  have hQ := X.hQ
  have h₃ : X.ν * X.aC ^ 3 ≤ X.ν * X.U₂ ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le X.hU₂ 3) hn
  rcases le_total X.Q X.aC with h|h
  · have hfp := X.flatprice (X.Q / X.aC) (by positivity) (by rw [div_le_one ha]; exact h)
    have e : (1 - (X.Q / X.aC) ^ 2) * X.aC + 2 * (X.Q / X.aC) * X.Q = X.aC + X.Q ^ 2 / X.aC := by
      field_simp
      ring
    rw [e] at hfp
    nlinarith [X.balance,mCharged_subextremal hn hQ h]
  · linarith [X.chargedsharp,three_terms_ge ha hn h X.hU₂]

open RN.Maxwell.Gauge

lemma energy_inequalities {ν : ℝ} (hν : 0 ≤ ν)
    (Y : Physical) (Z : Maxwell.Field) (h : Z.Equations Y) :
    RN.pressure Y + ν * surplus Y ≤ 2 * (cost Y Z ν - RN.Maxwell.Gauge.threshold Y Z ν) ∧
    ν * rms Y ^ 3 ≤ 2 * cost Y Z ν := by
  obtain ⟨F,hF,hQ,-,hH,-⟩ := Z.orient Y h
  have hq : 0 ≤ F.Q Y := (Z.total_nonneg Y).trans hQ.ge
  let X := charged_data (F.coulomb Y) (F.electric Y hF) hq hν
    (fun _ ht V => F.laws Y V hF ht)
  have hh := price X
  have hr : X.ν * X.U₂^3 ≤ 2 * X.En := by
    have h₀ := X.hQ
    have h₁ := X.hp0
    have h₂ := mul_nonneg X.hν X.hB
    have h₃ : 0 ≤ X.U₂ := X.haC.le.trans X.hU₂
    have h₄ : 0 ≤ (max 0 (X.Q - X.U₂))^2 / X.U₂ := by positivity
    linarith [X.chargedsharp]
  change RN.pressure Y + ν * surplus Y ≤
    2 * (observed Y (F.H Y) ν - mCharged ν (F.Q Y) Y.aC) at hh
  change ν * rms Y ^ 3 ≤ 2 * observed Y (F.H Y) ν at hr
  unfold RN.observed at hh hr
  simp_rw [hQ,hH] at hh
  simp_rw [hH] at hr
  exact ⟨hh,hr⟩

/-- A sequence of finite charged sheets compared in one fixed
observing frame. -/
structure Series (Y : ℕ → Physical) (a ν Q : ℝ) where
  area : ∀ n, (Y n).aC = a
  field : ℕ → Maxwell.Field
  equations : ∀ n, (field n).Equations (Y n)
  charge : ∀ n, (field n).totalCharge (Y n) = Q

namespace Series

variable {Y : ℕ → Physical} {a ν Q : ℝ} (L : Series Y a ν Q)

def costAt (n : ℕ) := cost (Y n) (L.field n) ν

include L in
lemma charge_nonneg : 0 ≤ Q := by
  rw [← L.charge 0]
  exact (L.field 0).total_nonneg (Y 0)

lemma lower (hν : 0 ≤ ν) (n : ℕ) :
    RN.pressure (Y n) + ν * surplus (Y n) ≤ 2 * (L.costAt n - mCharged ν Q a) ∧
    ν * rms (Y n)^3 ≤ 2 * L.costAt n := by
  have h := energy_inequalities hν _ _ (L.equations n)
  rw [RN.Maxwell.Gauge.threshold,L.charge n,L.area n] at h
  exact h

lemma surplus_limit (hν : 0 < ν) (hl : Tendsto L.costAt atTop (𝓝 (mCharged ν Q a))) :
    Tendsto (fun n => surplus (Y n)) atTop (𝓝 0) := by
  have ht := (((hl.sub_const (mCharged ν Q a)).const_mul 2).div_const ν)
  rw [sub_self,mul_zero,zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => surplus_nonneg _) (fun n => ?_)
  rw [le_div_iff₀ hν,mul_comm]
  exact (le_add_of_nonneg_left (pressure_nonneg _)).trans (L.lower hν.le n).1

lemma rms_bound (hν : 0 < ν) (hl : Tendsto L.costAt atTop (𝓝 (mCharged ν Q a))) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, rms (Y n) ≤ C := by
  let C := 2 * (mCharged ν Q a + 1) / ν
  have ha : 0 < a := (L.area 0) ▸ (Y 0).aC_pos
  have hm := mCharged_pos (Q := Q) (aC := a) ha hν.le
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hl.eventually (ge_mem_nhds (lt_add_one _))] with n hn
  have h : rms (Y n) ^ 3 ≤ C := by
    unfold C
    rw [le_div_iff₀ hν,mul_comm]
    exact (L.lower hν.le n).2.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
  have hp := rms_pos (Y n)
  nlinarith [mul_nonneg (sq_nonneg (rms (Y n) - 1)) (by linarith : 0 ≤ rms (Y n) + 2)]

end Series
end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
