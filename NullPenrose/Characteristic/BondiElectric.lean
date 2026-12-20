module

public import NullPenrose.Characteristic.BondiMagnetic

/-!
# Conservation in a boosted affine luminosity chart

The original two-form is only required to be closed at the actual spacetime
points. Closure at the moving graph follows by differentiating its pullback.
The charge measured on the initial cut is the same for every observer.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky
open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.Characteristic.RotRay NullPenrose.NonzeroImpactAndBalance
open Tensor Horizon Horizon.Gaussian RN
open Collar (atH ell horizontal Tan)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Rest.Affine.Transport

open Luminosity

namespace Light

variable (O : Observer) (D : Gauge) (W U : EM.TwoForm)

def radiation : RN.Radiation where
  star := wave O D U.radiation
  electric := flux O D U
  magnetic := flux O D W

lemma regular (hc : ContDiff ℝ 4 D.chart) (ht : ScaledOrder 1 2 U.radiation) :
    (radiation O D W U).Regular := regular_wave O hc ht _ _

variable {O D} {S : Expansion} {T : Radiation} (H : Rays O D S T)

lemma rho (ω : RN.Angle) (s : ℝ) (hs : 0 ≤ s) :
    (radiation O D W U).chargeDensity H.smoothData.toComplete ω s =
      (U.pull (chart O D H.chart)).density (s,RN.sky ω) := by
  rw [pulled_density O D H.chart U ω hs]
  exact congrArg (fun t => t * flux O D U (s,RN.sky ω)) (H.ray_density ω hs)

lemma divergence (hc : ContDiff ℝ 4 D.chart) (ht : ScaledOrder 1 2 U.radiation)
    (ω : RN.Angle) {s : ℝ} (hs : 0 < s) :
    jdiv (U.pull (chart O D hc)).current s ω.1 ω.2 =
      divZS (radiation O D W U).displacement s ω := by
  have h₁ := (U.pull (chart O D hc)).current_C2.of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have h₂ : ContDiff ℝ 1 (radiation O D W U).displacement.uncurry :=
    (Horizon.cross_smooth (regular O D W U hc ht).smooth contDiff_snd).of_le (by norm_num)
  rw [jdiv_slice h₁]
  exact divS_congr_S2 (contDiff_slice h₁ s) (contDiff_slice h₂ s)
    (fun θ φ => congrArg (fun v => crossProduct v (nVec θ φ)) (pulled_wave O D hc U (θ,φ) hs))
    ω.1 ω.2

theorem closed (ht : ScaledOrder 1 2 U.radiation)
    (hd : ∀ s, 0 < s → ∀ x : Sph, U.ClosedAt (atH (D.tilted O s (pt x),pt x))) :
    (radiation O D W U).Closed H.smoothData.toComplete := by
  let F := U.pull (chart O D H.chart)
  constructor
  · have h : Continuous (fun ω => F.density (0,RN.sky ω)) :=
      F.density_C2.continuous.comp (continuous_const.prodMk continuous_nVec)
    exact h.congr fun ω => (rho W U H ω 0 le_rfl).symm
  · intro ω
    have h : Continuous (fun s => F.density (s,RN.sky ω)) :=
      F.density_C2.continuous.comp (continuous_id.prodMk continuous_const)
    exact h.continuousOn.congr (rho W U H ω)
  intro ω t ht'
  have h₀ : U.ClosedAt ((chart O D H.chart).f (atH (t,RN.sky ω))) := by
    rw [on_sheet O D H.chart ht'.le]
    exact hd t ht' (sourceAt O ω)
  have hv : F.ClosedAt (atH (t,RN.sky ω)) :=
    h₀.pullback (at_sky O D H.chart (nVec_dot_self _ _))
  rw [← divergence W U H.chart ht ω ht']
  refine (F.conservation t ω.1 ω.2 hv).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht'] with u hu
  exact rho W U H ω u (le_of_lt hu)

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
