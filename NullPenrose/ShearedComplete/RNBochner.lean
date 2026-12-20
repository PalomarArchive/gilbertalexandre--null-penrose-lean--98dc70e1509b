module

public import NullPenrose.ShearedComplete.RNSkyTerm

/-!
# The weighted Bochner cancellation for charge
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

namespace Test

variable {θ : Voltage} (Z : Test θ)

def correction (ω : Angle) :=
  c θ Z.a (Z.y (sky ω)) - Z.a + Lker θ Z.a (Z.y (sky ω)) * (Z.H ω).det

lemma correction_eq (ω : Angle) :
    2 * Z.correction ω = 2 * (chi θ Z.a (sqS Z.b ω.1 ω.2) +
      sqS Z.b ω.1 ω.2 * deriv (chi θ Z.a) (sqS Z.b ω.1 ω.2)) * detS Z.b ω.1 ω.2 -
      sqS Z.b ω.1 ω.2 * chi θ Z.a (sqS Z.b ω.1 ω.2) := by
  change 2 * _ = 2 * (chi θ Z.a (Z.y (sky ω)) +
    Z.y (sky ω) * deriv (chi θ Z.a) (Z.y (sky ω))) * _ -
    Z.y (sky ω) * chi θ Z.a (Z.y (sky ω))
  rw [(Z.domain ω).chi_jacobian,chi_eq θ Z.ha,correction,H,det_Hadapt]
  ring

lemma chi'_continuous :
    ContinuousOn (deriv (chi θ Z.a)) {y | Sub θ Z.a y} := by
  intro u hu
  have hd := (show Sub θ Z.a u from hu).smooth_chi.continuousAt_fderiv (by norm_num)
  exact (hd.clm_apply (continuousAt_const (y := (1:ℝ)))).continuousWithinAt

theorem bochner :
    Integrable Z.correction skyProb ∧ (∫ ω, Z.correction ω ∂skyProb) = 0 := by
  let F (ω : Angle) := 2 * Z.correction ω
  have hc : Continuous F := by
    simp_rw [show F = fun ω => 2 * Z.correction ω from rfl,Z.correction_eq]
    exact continuous_bochner_integrand Z.hb (fun _ h => Sub.chi_diff h) Z.chi'_continuous
      (fun u v => Z.domain (u,v))
  have he : (∫ ω, F ω ∂skyProb) = 0 := by
    simp_rw [show F = fun ω => 2 * Z.correction ω from rfl,Z.correction_eq]
    exact bochner_skyProb_weighted Z.hb Z.htan (fun _ h => Sub.chi_diff h) Z.chi'_continuous
      (fun u v => Z.domain (u,v))
  constructor
  · have h : Continuous Z.correction := by
      exact (hc.div_const (2:ℝ)).congr fun ω => by unfold F; ring
    exact integrable_skyProb h.continuousOn
  · unfold F at he
    rw [integral_const_mul] at he
    linarith

end Test

end RN


end

end NullPenrose.ShearedFit
