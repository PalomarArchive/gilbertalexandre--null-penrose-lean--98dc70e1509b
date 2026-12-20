module

public import NullPenrose.ShearedComplete.RNKernel

/-!
# Angular divergence terms of the charged comparison identity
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

/-- Smooth reciprocal-radius expression for `2(a−c)/y` including zero impact. -/
def chi (θ : Voltage) (a y : ℝ) := (2/a) * ∫ z in (0:ℝ)..1,
  factor θ z / (speed θ (y/a^2) z * (1 + speed θ (y/a^2) z))

/-- Moment of the first row of an affine end, integrated against `k`. -/
def baseX (θ : Voltage) (a y u : ℝ) :=
  1 - (a + c θ a y - 2*u) * chi θ a y / 2

/-- Moment of the second row of an affine end, integrated against `K`. -/
def baseY (θ : Voltage) (a y u : ℝ) :=
  2 + 2 * Lker θ a y * (u - c θ a y) - baseX θ a y u

def linear (M H : M2) (d k K col : ℝ) :=
  d * k * col + k * wedge (M 0) (H 1) + K * wedge (H 0) (M 1)

namespace Test

variable {θ : Voltage} (Z : Test θ) (S : Physical) (τ : ℝ) (ω : Angle)

/-- The part of the linear term supported on the original finite strip. -/
def change (s : ℝ) :=
  let u := S.u (sky ω) + τ
  let M := Current.active S τ ω Z s
  let k := kY θ Z.a (Z.y (sky ω)) s
  let K := KY θ Z.a (Z.y (sky ω)) s
  linear M (Z.H ω) (Z.d ω) k K
      (Turn.vec (Z.angle ω) (L (S.d ω (τ+s))) 0) -
    linear ((s+u) • (1 : M2)) (Z.H ω) (Z.d ω) k K
      (project (Z.basis ω) (tgrad S.u (sky ω)) 0)

def skyTerm :=
  let y := Z.y (sky ω)
  let u := S.u (sky ω) + τ
  Z.d ω * chi θ Z.a y * project (Z.basis ω) (tgrad S.u (sky ω)) 0 +
    baseX θ Z.a y u * Z.H ω 1 1 + baseY θ Z.a y u * Z.H ω 0 0 +
    ∫ s in (0:ℝ)..max 0 (S.T (sky ω) - τ), Z.change S τ ω s

end Test

variable {θ : Voltage} {a y : ℝ}

namespace Sub

variable (h : Sub θ a y)
include h

lemma smooth_chi : ContDiffAt ℝ 2 (chi θ a) y := by
  let F (v z : ℝ) := factor θ z / (speed θ (v/a^2) z * (1 + speed θ (v/a^2) z))
  have hf : ContDiffAt ℝ 2 (fun v => ∫ z in (0:ℝ)..1, F v z) y := by
    apply smooth_integral
    intro z hz
    have hd := (smooth_speed h.ratio_lt hz).comp (y,z)
      (show ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (p.1/a^2,p.2)) (y,z) by fun_prop)
    have hp := speed_pos h.ratio_lt hz
    refine ContDiffAt.div ?_ (hd.mul (contDiffAt_const.add hd))
      (mul_ne_zero hp.ne' (add_pos one_pos hp).ne')
    unfold factor
    fun_prop
  exact contDiffAt_const.mul hf

lemma chi_diff : HasDerivAt (chi θ a) (deriv (chi θ a) y) y :=
  (h.smooth_chi.differentiableAt (by norm_num)).hasDerivAt

end Sub

lemma chi_eq (θ : Voltage) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    y * chi θ a y = 2 * (a - c θ a y) := by
  let H (z : ℝ) := factor θ z / (speed θ (y/a^2) z * (1 + speed θ (y/a^2) z))
  have he : delay θ (y/a^2) = y/a^2 * ∫ z in (0:ℝ)..1, H z := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    unfold H
    ring
  rw [chi,c,he]
  unfold H
  field_simp
  ring

namespace Sub

variable (h : Sub θ a y)
include h

lemma chi_jacobian :
    chi θ a y + y * deriv (chi θ a) y = Lker θ a y := by
  have h₁ := (hasDerivAt_id' y).mul h.chi_diff
  have h₂ := (h.diff_c.const_sub a).const_mul 2
  have he := h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall (fun t => chi_eq θ h.ha t)))
  linarith

lemma baseX_diff (u : ℝ) :
    HasDerivAt (fun v => baseX θ a v u) (deriv (fun v => baseX θ a v u) y) y := by
  have hd := ((((h.diff_c.const_add a).sub_const (2*u)).mul h.chi_diff).div_const 2).const_sub 1
  exact hd.differentiableAt.hasDerivAt

lemma baseX_jacobian (u : ℝ) :
    baseX θ a y u + 2*y*deriv (fun v => baseX θ a v u) y = baseY θ a y u := by
  have h₁ := (hasDerivAt_id' y).mul (h.baseX_diff u)
  have h₂ := (hasDerivAt_id' y).add
    (((h.diff_c.sub_const u).pow 2).sub_const ((a-u)^2))
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    change t * baseX θ a t u = t + ((c θ a t-u)^2 - (a-u)^2)
    unfold baseX
    linear_combination -(a + c θ a t - 2*u)/2 * chi_eq θ h.ha t))
  unfold baseY
  linarith

end Sub

end RN


end

end NullPenrose.ShearedFit
