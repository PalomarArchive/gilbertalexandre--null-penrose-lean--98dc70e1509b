module

public import NullPenrose.Restart.PulseRicci
public import NullPenrose.Restart.PulseFields

/-!
# Cancellation of all transverse components in the coupled equations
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

namespace Fields

variable (F : Fields) (z : Params) (s d : ℝ)

def coefficients : Coefficients where
  x := z.2
  d := d
  a := F.area z s
  aS := dy F.area z s
  aX := dx F.area z s
  aSS := dy (dy F.area) z s
  aSX := dx (dy F.area) z s
  aXX := dx (dx F.area) z s
  p := F.p z s
  pS := dy F.p z s
  pX := dx F.p z s
  w := F.w z s
  wS := dy F.w z s
  wX := dx F.w z s
  h := F.h z s
  hS := dy F.h z s
  hX := dx F.h z s
  k := F.k z s
  kS := dy F.k z s
  kX := dx F.k z s
  E := F.E z s
  ES := dy F.E z s
  EX := dx F.E z s
  t := F.t z s
  tS := dy F.t z s
  tX := dx F.t z s
  ν := F.ν
  A := F.A z s
  B := F.B z s
  C := F.C z s
  D := F.D z s

theorem angular_diff :
    dx F.angular z s = dx (dx F.area) z s / (2*F.area z s) -
      (dx F.area z s)^2 / (2*(F.area z s)^2) := by
  have ha := F.area_pos z s
  have hd := (dx_spec (dx_smooth F.area_smooth) z s).div
    ((dx_spec F.area_smooth z s).const_mul 2) (mul_pos zero_lt_two ha).ne'
  rw [(dx_spec F.angular_smooth z s).unique hd]
  field_simp

theorem expansion_diff :
    dx F.expansion z s = dx (dy F.area) z s / (2*F.area z s) -
      dy F.area z s * dx F.area z s / (2*(F.area z s)^2) := by
  have ha := F.area_pos z s
  have hd := (dx_spec (dy_smooth F.area_smooth) z s).div
    ((dx_spec F.area_smooth z s).const_mul 2) (mul_pos zero_lt_two ha).ne'
  rw [(dx_spec F.expansion_smooth z s).unique hd]
  field_simp


variable (hd : d^2 = 1-z.2^2)
include hd

theorem electric_eq (h : F.Constraints z s) :
    (F.coefficients z s d).electricTable = 0 := by
  ext i
  fin_cases i <;> simp [Coefficients.electricTable,coefficients,hd]
  · have hh := h.electric
    rw [expansion,divergence] at hh
    linear_combination hh
  · rw [D,divergence]
    ring
  · have hk := F.k_equation z s
    right
    linear_combination -hk

omit hd in
theorem shear_eq :
    (F.coefficients z s d).anisotropic = -2 * d^2 * F.k z s * F.t z s := by
  simp only [Coefficients.anisotropic,coefficients,F.h_equation,expansion,angular]
  ring

theorem mean_eq (h : F.Constraints z s) :
    (F.coefficients z s d).isotropic =
      F.area z s * F.E z s ^ 2 - 3 * F.ν * F.area z s := by
  simp only [Coefficients.isotropic,coefficients,hd]
  have hh := h.cross
  rw [divergence,divergence,F.angular_diff,angular] at hh
  linear_combination hh


set_option maxHeartbeats 1000000 in
theorem ricci_eq (h : F.Constraints z s) :
    let J := F.coefficients z s d
    J.ricciTable = J.maxwellTable - (3 * F.ν) • J.g := by
  have he := h.mixed
  rw [F.expansion_diff,expansion] at he
  have hf := h.focus
  rw [expansion] at hf
  dsimp only
  rw [Coefficients.ricciTable,F.mean_eq z s d hd h,F.shear_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Coefficients.maxwellTable,Coefficients.g,metricTable,
      Coefficients.symmetricTable,coefficients,A,B,C,divergence,
      expansion,hd,show d^4 = (1-z.2^2)^2 by rw [← hd]; ring,hf] <;>
    first | ring1 | linear_combination d*he

theorem solved (h : F.Constraints z s)
    {g H : Coord → Mat} (hg : matrixSmooth g) {p : Coord}
    (hJ : metricJet g p = (F.coefficients z s d).jet)
    (hF : H p = (F.coefficients z s d).F)
    (hD : pdM H p = (F.coefficients z s d).dF) :
    EinsteinMaxwellAt g H F.ν p :=
  (F.coefficients z s d).equations (F.area_pos z s).ne' (F.electric_eq z s d hd h)
    (F.ricci_eq z s d hd h) hg hJ hF hD

end Fields

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
