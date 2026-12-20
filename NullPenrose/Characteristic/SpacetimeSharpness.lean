module

public import NullPenrose.Characteristic.PrescribedProfile
public import NullPenrose.Characteristic.PrescribedRealization

/-!
# Necessity of the one-third coefficient in spacetime

For any smaller coefficient the affine family gives a smooth metric
with marginal initial surface and zero null stress. A constant-time
cut fails even the energy inequality in its original sky.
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

open Horizon Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open FiniteInequality
open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner
open scoped ContDiff

namespace AffineSphere.Profile

variable (P : Profile)

lemma metric_smooth (ν : ℝ) : ContDiff ℝ 6 (P.extension ν).chart.M.g :=
  (P.extension ν).smooth.of_le (by simp)

lemma time_smooth (ν : ℝ) : ContDiff ℝ 6 (P.extension ν).chart.S.T :=
  contDiff_const

def spacetime (ν : ℝ) :=
  (P.prescription ν).segment (P.metric_smooth ν) (P.time_smooth ν)

def sky (ν : ℝ) : Sky (P.spacetime ν).geometry :=
  (P.prescription ν).observer (P.metric_smooth ν) (P.time_smooth ν)

lemma area (ν : ℝ) : (P.spacetime ν).geometry.aC = P.S.aC :=
  (P.prescription ν).area (P.metric_smooth ν) (P.time_smooth ν)

lemma noFlux (ν : ℝ) : (P.spacetime ν).NoFlux ν :=
  (P.prescription ν).noFlux (P.metric_smooth ν) (P.time_smooth ν)
    (fun w _ hs => P.family.focus w hs.1) (fun _ _ => rfl)

lemma marginal (ν : ℝ) : (P.spacetime ν).Marginal :=
  (P.prescription ν).marginal (P.metric_smooth ν) (P.time_smooth ν) (fun _ => P.initial ν)

lemma energyCondition (ν : ℝ) : (P.spacetime ν).geometry.EnergyCondition ν :=
  (P.prescription ν).energyCondition (P.metric_smooth ν) (P.time_smooth ν)

lemma aspect (τ ν θ φ : ℝ) : (P.sky ν).aspect τ ν θ φ = P.reading τ ν (θ,φ) :=
  (P.prescription ν).aspect (P.metric_smooth ν) (P.time_smooth ν) τ θ φ

lemma momentum (τ ν : ℝ) : ((P.sky ν).momentum τ ν).1 =
    (∫ w, P.reading τ ν w ∂skyProb) / 2 := by
  change (∫ w : ℝ × ℝ, (P.sky ν).aspect τ ν w.1 w.2 ∂skyProb) / 2 = _
  simp only [P.aspect]

theorem spacetime_sharp {τ ν : ℝ} (hν : 0 ≤ ν) (hτ : τ < 1/3) :
    ∃ D : Segment, ContDiff ℝ ∞ D.M.g ∧ (∃ t, 0 < t ∧ ∀ x, D.T x = t) ∧
      D.Marginal ∧ D.NoFlux ν ∧ D.geometry.EnergyCondition ν ∧
      ∃ S : Sky D.geometry, Integrable (fun w : ℝ × ℝ => S.aspect τ ν w.1 w.2) skyProb ∧
        (S.momentum τ ν).1 < mν ν D.geometry.aC ∧ mν ν D.geometry.aC < S.energy ν := by
  obtain ⟨P,hi,he,h₁⟩ := sharp hν hτ
  refine ⟨P.spacetime ν,(P.extension ν).smooth,⟨P.T,P.time,fun _ => rfl⟩,P.marginal ν,
    P.noFlux ν,P.energyCondition ν,P.sky ν,?_,?_,?_⟩
  · simpa only [P.aspect] using hi
  · rw [P.area,P.momentum,mν]
    exact div_lt_div_of_pos_right he (by norm_num)
  · change mν ν (P.spacetime ν).geometry.aC < ((P.sky ν).momentum (1/3) ν).1
    rw [P.area,P.momentum,mν]
    exact div_lt_div_of_pos_right h₁ (by norm_num)

end AffineSphere.Profile

end

end NullPenrose.ShearedFit
