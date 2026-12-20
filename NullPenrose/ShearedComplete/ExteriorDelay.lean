module

public import NullPenrose.ShearedComplete.RadiationArea

/-!
# Smooth dependence of the subcritical delay on the impact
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


namespace Exterior

variable {θ : Voltage} {a y ρ z : ℝ} {n : ℕ∞}

/-- Tangential intercept in the unrotated angular frame. Values of the
ambient map away from the sphere, and on the normal line, are immaterial. -/
def AmbientIntercept (S : Complete) (n : ℕ∞) : Prop :=
  ∃ F : V3 → Endo, (∀ x ∈ S2, ContDiffAt ℝ n F x) ∧
    ∀ ω, block (axes ω) (F (sky ω)) = (S.X ω).intercept

lemma speed_smooth (h : ρ < 1 / peak θ) (hz : z ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ n (speed θ).uncurry (ρ,z) := by
  refine ContDiffAt.sqrt ?_ (Real.sqrt_pos.mp (speed_pos h hz)).ne'
  unfold barrier factor
  fun_prop

lemma drag_smooth (h : ρ < 1 / peak θ) (hz : z ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ n (drag θ).uncurry (ρ,z) := by
  have hp := speed_pos h hz
  have hd := speed_smooth (n := n) h hz
  refine ContDiffAt.div ?_ (hd.mul (contDiffAt_const.add hd))
    (mul_ne_zero hp.ne' (add_pos one_pos hp).ne')
  unfold factor
  fun_prop

lemma delay_smooth (h : ρ < 1 / peak θ) :
    ContDiffAt ℝ n (delay θ) ρ := by
  have hf : ContDiffOn ℝ n (drag θ).uncurry (Iio (1 / peak θ) ×ˢ Icc (0:ℝ) 1) :=
    fun p hp => (drag_smooth hp.1 hp.2).contDiffWithinAt
  unfold delay
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact (ContDiffOn.parametric_integral (n := n) (μ := MeasureTheory.volume)
    isOpen_Iio isCompact_Icc Ioc_subset_Icc_self hf measure_Ioc_lt_top.ne).contDiffAt
    (Iio_mem_nhds h)

lemma c_smooth (h : Sub θ a y) : ContDiffAt ℝ n (c θ a) y :=
  contDiffAt_const.mul (contDiffAt_const.sub ((delay_smooth h.ratio_lt).comp y
    (contDiffAt_id.div contDiffAt_const (pow_ne_zero _ h.ha.ne'))))

end Exterior

end RN


end

end NullPenrose.ShearedFit
