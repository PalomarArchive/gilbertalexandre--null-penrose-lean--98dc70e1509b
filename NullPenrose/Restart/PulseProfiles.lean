module

public import NullPenrose.Restart.PulseExact

/-!
# An exact solution of the rescaled characteristic constraints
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

namespace Amplitude

variable (C : Amplitude)

/-- Coefficient of the electromagnetic connection in the exact form dx. -/
def vectorPotential (p : Params) (y : ℝ) := C.coefficient p.2 * C.potential p y

/-- Coefficient of the radiative one-form before restoring the physical scale. -/
def radiation (p : Params) (y : ℝ) := C.coefficient p.2 * C.wave p y

def flux (Q : ℝ) (p : Params) (y : ℝ) := Q + divergence C.vectorPotential p y

def field (Q : ℝ) (p : Params) (y : ℝ) := C.flux Q p y / (C.r p y)^2

def conformal (p : Params) (y : ℝ) := dx C.r p y / C.r p y

def expansion (p : Params) (y : ℝ) := C.speed p y / C.r p y

/-- Mixed Einstein equation integrated from the round end. -/
def current (Q : ℝ) (p : Params) (y : ℝ) :=
  (C.r p y)^2 * dx C.expansion p y + 2 * C.flux Q p y * C.radiation p y

def connection (Q : ℝ) (p : Params) (y : ℝ) :=
  (∫ t in (2:ℝ)..y, C.current Q p t) / (C.r p y)^2

/-- Intrinsic curvature density minus one, the normal-connection terms
and the radial electromagnetic and cosmological terms, with the sign
of the transverse trace equation. -/
def transverse (Q ν : ℝ) (p : Params) (y : ℝ) :=
  -1 + divergence C.conformal p y + divergence (C.connection Q) p y +
    (1-p.2^2) * (C.connection Q p y)^2 + (C.flux Q p y)^2 / (C.r p y)^2 -
    3 * ν * (C.r p y)^2

def trace (Q ν : ℝ) (p : Params) (y : ℝ) :=
  (∫ t in (0:ℝ)..y, C.transverse Q ν p t) / (C.r p y)^2

variable (Q ν : ℝ)

theorem vectorPotential_smooth : ContDiff ℝ ∞ C.vectorPotential.uncurry :=
  (C.coefficient_smooth.comp contDiff_fst.snd).mul C.potential_smooth

theorem radiation_smooth : ContDiff ℝ ∞ C.radiation.uncurry :=
  (C.coefficient_smooth.comp contDiff_fst.snd).mul C.wave_smooth

theorem flux_smooth : ContDiff ℝ ∞ (C.flux Q).uncurry :=
  contDiff_const.add (divergence_smooth C.vectorPotential_smooth)

theorem field_smooth : ContDiff ℝ ∞ (C.field Q).uncurry :=
  (C.flux_smooth Q).div (C.r_smooth.pow 2) fun z => pow_ne_zero _ (C.r_pos z.1 z.2).ne'

theorem conformal_smooth : ContDiff ℝ ∞ C.conformal.uncurry :=
  (dx_smooth C.r_smooth).div C.r_smooth fun z => (C.r_pos z.1 z.2).ne'

theorem expansion_smooth : ContDiff ℝ ∞ C.expansion.uncurry :=
  C.speed_smooth.div C.r_smooth fun z => (C.r_pos z.1 z.2).ne'

theorem current_smooth : ContDiff ℝ ∞ (C.current Q).uncurry :=
  ((C.r_smooth.pow 2).mul (dx_smooth C.expansion_smooth)).add
    ((contDiff_const.mul (C.flux_smooth Q)).mul C.radiation_smooth)

theorem connection_smooth : ContDiff ℝ ∞ (C.connection Q).uncurry :=
  (primitive_smooth (C.current_smooth Q) 2).div (C.r_smooth.pow 2)
    fun z => pow_ne_zero _ (C.r_pos z.1 z.2).ne'

theorem transverse_smooth : ContDiff ℝ ∞ (C.transverse Q ν).uncurry := by
  have hA := divergence_smooth C.conformal_smooth
  have hW := C.connection_smooth Q
  have hF := ((C.flux_smooth Q).pow 2).div (C.r_smooth.pow 2)
    (fun z => pow_ne_zero _ (C.r_pos z.1 z.2).ne')
  exact ((((contDiff_const.add hA).add (divergence_smooth hW)).add
    ((contDiff_const.sub (contDiff_fst.snd.pow 2)).mul (hW.pow 2))).add hF).sub
      (contDiff_const.mul (C.r_smooth.pow 2))

theorem trace_smooth : ContDiff ℝ ∞ (C.trace Q ν).uncurry :=
  (primitive_smooth (C.transverse_smooth Q ν) 0).div (C.r_smooth.pow 2)
    fun z => pow_ne_zero _ (C.r_pos z.1 z.2).ne'


theorem potential_equation (p : Params) (y : ℝ) :
    HasDerivAt (C.vectorPotential p) (C.radiation p y) y :=
  (C.potential_diff p y).const_mul (C.coefficient p.2)

theorem maxwell_equation (p : Params) (y : ℝ) :
    HasDerivAt (C.flux Q p) (divergence C.radiation p y) y :=
  (divergence_diff C.vectorPotential_smooth C.potential_equation p y).const_add Q

theorem connection_equation (p : Params) (y : ℝ) :
    HasDerivAt (fun t => (C.r p t)^2 * C.connection Q p t) (C.current Q p y) y := by
  apply HasDerivAt.congr_of_eventuallyEq (primitive_diff (C.current_smooth Q) 2 p y)
  exact Eventually.of_forall fun t =>
    mul_div_cancel₀ _ (pow_ne_zero 2 (C.r_pos p t).ne')

theorem cross_equation (p : Params) (y : ℝ) :
    HasDerivAt (fun t => (C.r p t)^2 * C.trace Q ν p t) (C.transverse Q ν p y) y := by
  apply HasDerivAt.congr_of_eventuallyEq (primitive_diff (C.transverse_smooth Q ν) 0 p y)
  exact Eventually.of_forall fun t =>
    mul_div_cancel₀ _ (pow_ne_zero 2 (C.r_pos p t).ne')

theorem trace_zero (p : Params) : C.trace Q ν p 0 = 0 := by simp [trace]

theorem initial_flux (p : Params) : C.flux Q p 0 = Q := by
  have hs (x : ℝ) : C.vectorPotential (p.1,x) 0 = 0 := by
    rw [vectorPotential,C.potential_zero _ (by norm_num),mul_zero]
  rw [flux,divergence_zero C.vectorPotential_smooth p.1 0 hs p.2,add_zero]


variable {δ y : ℝ}

theorem flux_tail (p : Params) (hy : 2 ≤ y) : C.flux Q p y = Q := by
  have h : 5/3 ≤ y := (by norm_num : (5:ℝ)/3 ≤ 2).trans hy
  have hs (x : ℝ) : C.vectorPotential (p.1,x) y = 0 := by
    rw [vectorPotential,C.potential_after _ h,mul_zero]
  rw [flux,divergence_zero C.vectorPotential_smooth p.1 y hs p.2,add_zero]

theorem conformal_tail (hδ : 0 ≤ δ) (hy : 2 ≤ y) (x : ℝ) :
    C.conformal (δ,x) y = 0 := by
  have hs (u : ℝ) : C.r (δ,u) y = C.b + δ*y := (C.r_tail hδ hy).1
  rw [conformal,dx_const C.r_smooth δ y _ hs x,zero_div]

theorem radiation_tail (p : Params) (hy : 2 ≤ y) : C.radiation p y = 0 := by
  rw [radiation,C.wave_zero p y (fun h => by linarith [h.2]),mul_zero]

theorem current_tail (hδ : 0 ≤ δ) (hy : 2 ≤ y) (x : ℝ) :
    C.current Q (δ,x) y = 0 := by
  have hs (u : ℝ) : C.expansion (δ,u) y = δ / (C.b + δ*y) := by
    obtain ⟨h1,h2⟩ := C.r_tail (p := (δ,u)) hδ hy
    rw [expansion,h1,h2]
  rw [current,dx_const C.expansion_smooth δ y _ hs x,C.radiation_tail _ hy]
  ring

theorem connection_tail (hδ : 0 ≤ δ) (hy : 2 ≤ y) (x : ℝ) :
    C.connection Q (δ,x) y = 0 := by
  have h : (∫ t in (2:ℝ)..y, C.current Q (δ,x) t) = 0 := by
    calc
      _ = ∫ _ in (2:ℝ)..y, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact C.current_tail Q hδ (le_trans (by rw [inf_eq_left.mpr hy]) ht.1) _
      _ = 0 := by simp
  rw [connection,h,zero_div]

theorem transverse_tail (hδ : 0 ≤ δ) (hy : 2 ≤ y) (x : ℝ) :
    C.transverse Q ν (δ,x) y =
      -1 + Q^2/(C.b+δ*y)^2 - 3*ν*(C.b+δ*y)^2 := by
  rw [transverse,divergence_zero C.conformal_smooth δ y (C.conformal_tail hδ hy),
    divergence_zero (C.connection_smooth Q) δ y (C.connection_tail Q hδ hy),
    C.connection_tail Q hδ hy,C.flux_tail Q _ hy,(C.r_tail hδ hy).1]
  ring

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
