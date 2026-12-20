module

public import NullPenrose.ShearedComplete.ResolutionScreen

/-!
# Focusing and the angular momentum constraint for the resolution examples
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


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open scoped ContDiff

namespace Resolution

namespace Lens

variable (A : Lens)

lemma W_value {s : ℝ} {x : V3} (h : A.ρ / 2 < s + A.u x) :
    A.W (s,x) = (-1/(s+A.u x)) • tgrad A.u x := by
  have he := A.flux s x
  change exp (A.L (s,x)) ^ 2 • A.W (s,x) = _ at he
  rw [A.rad_eq h] at he
  have hp := (half_pos A.hρ).trans h
  apply smul_right_injective _ (pow_ne_zero 2 hp.ne')
  dsimp only
  rw [he,smul_smul]
  congr 1
  field_simp

lemma W_radial {s : ℝ} {x : V3} (hx : x ∈ S2) (hs : 0 ≤ s) :
    radial A.W (s,x) = (1/(s + A.u x)^2) • tgrad A.u x := by
  have h : A.ρ / 2 < s + A.u x := by linarith [(A.inside_at hx).1]
  have hp := (half_pos A.hρ).trans h
  apply (radial_deriv (A.smooth_W.differentiable one_ne_zero (s,x))).unique
  have hd : HasDerivAt (fun t => -1/(t + A.u x)) (1/(s + A.u x)^2) s := by
    exact ((hasDerivAt_const s (-1:ℝ)).div ((hasDerivAt_id' s).add_const (A.u x)) hp.ne').congr_deriv (by ring)
  apply (hd.smul_const (tgrad A.u x)).congr_of_eventuallyEq
  filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
    (lt_mem_nhds h)] with t ht
  exact A.W_value ht

lemma current (w : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) : A.S.Jm A.W w s = 0 := by
  have hx := SphereGreenOperator.RotFamily.nVec_mem_S2 w.1 w.2
  have h : A.ρ / 2 < s + A.u (nVec w.1 w.2) := by linarith [(A.inside_at hx).1]
  change A.family.metric.Jm A.W w s = 0
  funext j
  dsimp only [ScreenMetric.Jm]
  rw [A.W_value h,A.W_radial hx hs,A.family.expansion w hs,
    Pi.add_apply,Pi.add_apply,Pi.smul_apply,A.family.beta w hs,AffineSphere.Family.du]
  simp only [project,smul_dotProduct,smul_eq_mul,Pi.zero_apply,
    tgrad_dot_tan (Screen.tangent (axes_frame w) j),AffineSphere.Family.r,family]
  have hp := (half_pos A.hρ).trans h
  field_simp
  ring

lemma dominant : A.S.Dominant A.W (fun z => A.P z ^ 2) := by
  intro w s hs
  dsimp only
  rw [A.current w hs.1,A.focus w hs.1]
  simp [sq_nonneg]

lemma auxiliary : A.family.metric.Dominant A.W 0 := by
  intro w s hs
  have he : A.family.metric.Jm A.W w s = 0 := A.current w hs.1
  dsimp only
  rw [he,A.family.focus w hs.1]
  simp

end Lens

end Resolution

end

end NullPenrose.ShearedFit
