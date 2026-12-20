module

public import NullPenrose.Restart.PulseTransport

/-!
# Data and transverse unknowns for the four-dimensional extension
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

/-!
Here the last scalar argument is physical affine time, the second
parameter is the height, and the first parameter is passive. Using an
independent parameter keeps smoothness statements joint in the data.
-/

structure Fields where
  r : Scalar
  w : Scalar
  p : Scalar
  E : Scalar
  t : Scalar
  α : Scalar
  ν : ℝ
  hr : ContDiff ℝ ∞ r.uncurry
  hw : ContDiff ℝ ∞ w.uncurry
  hp : ContDiff ℝ ∞ p.uncurry
  he : ContDiff ℝ ∞ E.uncurry
  ht : ContDiff ℝ ∞ t.uncurry
  hα : ContDiff ℝ ∞ α.uncurry
  positive : ∀ z s, 0 < r z s

namespace Fields

variable (F : Fields)

def area (z : Params) (s : ℝ) := F.r z s ^ 2

def expansion (z : Params) (s : ℝ) := dy F.area z s / (2 * F.area z s)

def angular (z : Params) (s : ℝ) := dx F.area z s / (2 * F.area z s)

theorem area_pos (z : Params) (s : ℝ) : 0 < F.area z s := sq_pos_of_pos (F.positive z s)

theorem area_smooth : ContDiff ℝ ∞ F.area.uncurry := F.hr.pow 2

theorem expansion_smooth : ContDiff ℝ ∞ F.expansion.uncurry :=
  (dy_smooth F.area_smooth).div (contDiff_const.mul F.area_smooth)
    (fun z => (mul_pos zero_lt_two (F.area_pos z.1 z.2)).ne')

theorem angular_smooth : ContDiff ℝ ∞ F.angular.uncurry :=
  (dx_smooth F.area_smooth).div (contDiff_const.mul F.area_smooth)
    (fun z => (mul_pos zero_lt_two (F.area_pos z.1 z.2)).ne')

theorem radius_speed (z : Params) (s : ℝ) :
    dy F.r z s = F.expansion z s * F.r z s := by
  have hd := (dy_spec F.area_smooth z s).unique ((dy_spec F.hr z s).fun_pow 2)
  have hr := F.positive z s
  rw [expansion,hd,area]
  norm_num
  field_simp

/-- The equations carrying no free transverse second jet. -/
structure Constraints (z : Params) (s : ℝ) : Prop where
  potential : dy F.α z s = F.t z s
  electric : dy F.E z s + 2 * F.expansion z s * F.E z s =
    divergence F.t z s / F.area z s
  focus : dy (dy F.area) z s - dy F.area z s * F.expansion z s =
    -2 * (1-z.2^2) * F.t z s ^ 2
  mixed : dy F.w z s + 2 * F.expansion z s * F.w z s - dx F.expansion z s =
    2 * F.E z s * F.t z s
  cross : F.area z s * dy F.p z s + dy F.area z s * F.p z s =
    -1 + divergence F.angular z s + divergence F.w z s +
      (1-z.2^2) * F.w z s ^ 2 + F.area z s * F.E z s ^ 2 - 3*F.ν*F.area z s

def shearSource (z : Params) (s : ℝ) :=
  (dx F.w z s + F.w z s ^ 2 - 2 * F.angular z s * F.w z s) / F.r z s

def electricSource (z : Params) (s : ℝ) := -2 * F.E z s * F.w z s - dx F.E z s

theorem shearSource_smooth : ContDiff ℝ ∞ F.shearSource.uncurry :=
  (((dx_smooth F.hw).add (F.hw.pow 2)).sub
    ((contDiff_const.mul F.angular_smooth).mul F.hw)).div F.hr
      (fun z => (F.positive z.1 z.2).ne')

theorem electricSource_smooth : ContDiff ℝ ∞ F.electricSource.uncurry :=
  ((contDiff_const.mul F.he).mul F.hw).sub (dx_smooth F.he)

open scoped Matrix.Norms.Operator in
def transport : System where
  speed z s := F.t z s / F.r z s
  forcing z s := F.shearSource z s • (!![1,0;0,0]:M2) +
    F.electricSource z s • (!![0,0;1,0]:M2)
  hs := F.ht.div F.hr (fun z => (F.positive z.1 z.2).ne')
  hf := (F.shearSource_smooth.smul contDiff_const).add
    (F.electricSource_smooth.smul contDiff_const)

def h (z : Params) (s : ℝ) := F.r z s * F.transport.first z s

def k (z : Params) (s : ℝ) := F.transport.second z s / 2

theorem h_smooth : ContDiff ℝ ∞ F.h.uncurry := F.hr.mul F.transport.first_smooth

theorem k_smooth : ContDiff ℝ ∞ F.k.uncurry := F.transport.second_smooth.div_const 2


theorem h_equation (z : Params) (s : ℝ) :
    dy F.h z s = F.expansion z s * F.h z s - 2 * F.k z s * F.t z s +
      dx F.w z s + F.w z s ^ 2 - 2*F.angular z s*F.w z s := by
  have hd := (dy_spec F.h_smooth z s).unique ((dy_spec F.hr z s).fun_mul
    (F.transport.first_diff z s))
  have he : F.transport.forcing z s 0 0 = F.shearSource z s := by
    simp [transport]
  have hv : F.transport.speed z s = F.t z s / F.r z s := rfl
  have hr := F.positive z s
  rw [hd,F.radius_speed,he,hv,h,k,shearSource]
  field_simp
  ring

theorem k_equation (z : Params) (s : ℝ) :
    2 * dy F.k z s = (1-z.2^2)*F.h z s*F.t z s / F.area z s -
      2*F.E z s*F.w z s - dx F.E z s := by
  have hd := (dy_spec F.k_smooth z s).unique ((F.transport.second_diff z s).div_const 2)
  have he : F.transport.forcing z s 1 0 = F.electricSource z s := by
    simp [transport]
  have hv : F.transport.speed z s = F.t z s / F.r z s := rfl
  have hr := F.positive z s
  rw [hd,he,hv,h,area,electricSource]
  field_simp
  ring

/-- Half the second transverse derivative of the longitudinal metric. -/
def A (z : Params) (s : ℝ) :=
  (2 * (1-z.2^2)*F.w z s ^ 2 + divergence F.w z s) / F.area z s -
    dy F.p z s - F.expansion z s*F.p z s - F.E z s ^ 2 - 3*F.ν

/-- Half the second transverse derivative of the mixed metric. -/
def B (z : Params) (s : ℝ) :=
  ((1-z.2^2) * F.h z s * F.w z s - 2*F.h z s*z.2 +
    (1-z.2^2) * dx F.h z s / 2) / F.area z s -
    dx F.p z s / 2 + 2*F.E z s*F.k z s

/-- Trace part of the quadratic angular coefficient. -/
def C (z : Params) (s : ℝ) :=
  (F.p z s ^ 2 + (1-z.2^2)^2 * (F.h z s)^2 / (F.area z s)^2) / 4 -
    (1-z.2^2) * (F.k z s)^2 / F.area z s

/-- Quadratic longitudinal coefficient of the Maxwell potential. -/
def D (z : Params) (s : ℝ) :=
  ((1-z.2^2)*F.k z s*F.w z s + divergence F.k z s / 2) / F.area z s +
    F.E z s * F.p z s / 2


lemma sky_factor_smooth :
    ContDiff ℝ ∞ (fun z : Params × ℝ => 1-z.1.2^2) :=
  contDiff_const.sub (contDiff_fst.snd.pow 2)

theorem A_smooth : ContDiff ℝ ∞ F.A.uncurry := by
  have h := (((contDiff_const (c := (2:ℝ))).mul sky_factor_smooth).mul
    (F.hw.pow 2)).add (divergence_smooth F.hw)
  have hd := h.div F.area_smooth (fun z => (F.area_pos z.1 z.2).ne')
  exact (((hd.sub (dy_smooth F.hp)).sub
    (F.expansion_smooth.mul F.hp)).sub (F.he.pow 2)).sub contDiff_const

theorem B_smooth : ContDiff ℝ ∞ F.B.uncurry := by
  have h := (((sky_factor_smooth.mul F.h_smooth).mul F.hw).sub
    (((contDiff_const (c := (2:ℝ))).mul F.h_smooth).mul contDiff_fst.snd)).add
      ((sky_factor_smooth.mul (dx_smooth F.h_smooth)).div_const 2)
  have hd := h.div F.area_smooth (fun z => (F.area_pos z.1 z.2).ne')
  exact (hd.sub ((dx_smooth F.hp).div_const _)).add
    ((contDiff_const.mul F.he).mul F.k_smooth)

theorem C_smooth : ContDiff ℝ ∞ F.C.uncurry := by
  have h := ((sky_factor_smooth.pow 2).mul (F.h_smooth.pow 2)).div
    (F.area_smooth.pow 2) (fun z => pow_ne_zero _ (F.area_pos z.1 z.2).ne')
  exact (((F.hp.pow 2).add h).div_const _).sub
    ((sky_factor_smooth.mul (F.k_smooth.pow 2)).div F.area_smooth
      (fun z => (F.area_pos z.1 z.2).ne'))

theorem D_smooth : ContDiff ℝ ∞ F.D.uncurry := by
  have h := ((sky_factor_smooth.mul F.k_smooth).mul F.hw).add
    ((divergence_smooth F.k_smooth).div_const 2)
  exact (h.div F.area_smooth (fun z => (F.area_pos z.1 z.2).ne')).add
    ((F.he.mul F.hp).div_const _)

theorem initial (z : Params) : F.h z 0 = 0 ∧ F.k z 0 = 0 := by
  simp [h,k,System.first,System.second,F.transport.initial]

end Fields

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
