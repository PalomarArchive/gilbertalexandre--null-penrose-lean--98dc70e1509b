module

public import NullPenrose.Characteristic.ShearedAspect
public import NullPenrose.Characteristic.SkyMomentum

/-!
# Changing observers on a sheared cone

Liouville's identity adds precisely the delay correction to the angular
integration by parts. The resulting cost has an unweighted angular
divergence as its only discrepancy from the Lorentz pairing.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

open Boost NullPenrose.Potential NullPenrose.Schwarzschild

namespace FittedMomentumCone

variable (K : FittedMomentumCone)

def pairedFlux (v : V3) (t : ℝ) (x : V3) : V3 :=
  fac v t x • K.residual x - (fac v t x * K.u x) • drift v t x

variable {K} (h : Smooth K.T K.u K.D K.fields)

/-- Generator cost after the change of measure to the original sky. -/
def pairedCost (ν : ℝ) (v : V3) (t θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  let b := drift v t x
  let f := fac v t x
  let B := datum h ν
  f * (B.RHS θ φ + ν * B.COS θ φ - K.u x +
    b ⬝ᵥ (K.du x - K.residual x) + K.u x * (b ⬝ᵥ b)) + K.u x / f

include h

lemma pairedFlux_C1 (v : V3) (t : ℝ) : ContDiff ℝ 1 (K.pairedFlux v t) := by
  have hf : ContDiff ℝ 1 (fac v t) := (fac_C2 v t).of_le (by norm_num)
  exact (hf.smul (residual_C1 h)).sub ((hf.mul K.hu).smul ((drift_C2 v t).of_le (by norm_num)))

lemma pairedFlux_tan (v : V3) (t : ℝ) (x : V3) (hx : x ⬝ᵥ x = 1) :
    K.pairedFlux v t x ⬝ᵥ x = 0 := by
  rw [pairedFlux, sub_dotProduct, smul_dotProduct, smul_dotProduct, residual_tan h _ hx,
    drift_tangent v t _ hx, smul_zero, smul_zero, sub_zero]

lemma paired_density (ν : ℝ) {v : V3} (hv : v ⬝ᵥ v = 1) (t θ φ : ℝ) :
    fac v t (nVec θ φ) * K.measured ν θ φ =
      pairedCost h ν v t θ φ + divS (K.pairedFlux v t) θ φ := by
  have hf : ContDiff ℝ 1 (fac v t) := (fac_C2 v t).of_le (by norm_num)
  have hb : ContDiff ℝ 1 (drift v t) := (drift_C2 v t).of_le (by norm_num)
  have hc : ContDiff ℝ 1 (fun x => fac v t x • K.residual x) := hf.smul (residual_C1 h)
  have hd : ContDiff ℝ 1 (fun x => (fac v t x * K.u x) • drift v t x) :=
    (hf.mul K.hu).smul hb
  have hr := fac_pos v t (nVec θ φ)
  unfold pairedFlux
  rw [divS_sub hc hd, divS_scale hf (residual_C1 h) (residual_tan h),
    divS_scale (hf.mul K.hu) hb (drift_tangent v t), tgrad_mul hf K.hu,
    grad_fac_drift hv t (nVec_unit _ _), div_drift hv,
    measured_decomposition h]
  simp only [grad_fac_drift hv t (nVec_unit θ φ), pairedCost, GraphCoframe.du, dotProduct_sub, add_dotProduct, smul_dotProduct,
    smul_eq_mul, dotProduct_comm (tgrad K.u _) (drift _ _ _)]
  field_simp
  ring

theorem paired_balance (ν : ℝ) {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    SkyMomentum.pair v t (K.measured ν) =
      ∫ ω : ℝ × ℝ, pairedCost h ν v t ω.1 ω.2 ∂skyProb := by
  have hi := SkyMomentum.int_pair (measured_cont h ν) v t
  have hd := integral_divS_skyProb (pairedFlux_C1 h v t) (pairedFlux_tan h v t)
  have hj := integrable_skyProb (continuous_divS (pairedFlux_C1 h v t)).continuousOn
  rw [SkyMomentum.pair, ← sub_zero (∫ _, _ ∂skyProb), ← hd, ← integral_sub hi hj]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [paired_density h ν hv, add_sub_cancel_right]

end FittedMomentumCone

end

end NullPenrose.Characteristic.Momentum
