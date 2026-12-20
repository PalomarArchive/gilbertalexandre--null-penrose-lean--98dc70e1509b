module

public import NullPenrose.Uniformization.FGWarpedSource


/-!
# A spherical exterior with a compact matter layer

For any horizon radius, AdS scale and admissible final mass, smoothly
interpolate the mass on an outer annulus. A positive denominator extends
the metric coefficients away from the physical region while preserving
the entire exterior potential and all its derivatives at the horizon.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd.Warped


/-- A monotone mass function with an outer Reissner–Nordström–AdS region.
The initial value makes the incoming expansion vanish. -/
structure Mass where
  a : ℝ
  L : ℝ
  M : ℝ
  Q : ℝ
  m : ℝ → ℝ
  horizon : 0 < a
  length : 0 < L
  regular : ContDiff ℝ ∞ m
  growth : Monotone m
  initial : m a = mν (1/L^2) a
  exterior : ∀ᶠ r in atTop, m r = M - Q^2/(2*r)

namespace Mass

/-- A smooth compact transition produces every allowed exterior mass. -/
def layer {a L M : ℝ} (ha : 0 < a) (hL : 0 < L) (hM : mν (1/L^2) a ≤ M) : Mass where
  a := a
  L := L
  M := M
  Q := 0
  m r := mν (1/L^2) a + (M - mν (1/L^2) a) * Real.smoothTransition (r-a)
  horizon := ha
  length := hL
  regular := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  growth _ _ h := add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (sub_le_sub_right h _)) (sub_nonneg.mpr hM)) _
  initial := by simp
  exterior := by
    filter_upwards [eventually_ge_atTop (a+1)] with r hr
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ r-a)]
    ring

variable (P : Mass)

def nu := 1/P.L^2
def γ := 2*P.M/P.L
def β := P.Q^2/P.L^2

/-- A globally positive smooth denominator equal to the radius in an
open neighborhood of the whole region of interest. -/
def denominator (r : ℝ) :=
  r + (P.a-r)*Real.smoothTransition ((3*P.a-4*r)/P.a)

lemma denominator_smooth : ContDiff ℝ ∞ P.denominator :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const P.a)))

lemma denominator_eq {r : ℝ} (hr : 3*P.a/4 ≤ r) : P.denominator r = r := by
  rw [denominator,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith : 3*P.a-4*r ≤ 0) P.horizon.le)]
  ring

lemma denominator_pos (r : ℝ) : 0 < P.denominator r := by
  have ha := P.horizon
  by_cases hr : 3*P.a/4 ≤ r
  · rw [P.denominator_eq hr]
    linarith
  by_cases h : r ≤ P.a/2
  · rw [denominator,Real.smoothTransition.one_of_one_le
      ((one_le_div ha).mpr (by linarith : P.a ≤ 3*P.a-4*r))]
    linarith
  exact add_pos_of_pos_of_nonneg (by linarith)
    (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

def potential (r : ℝ) := 1 - 2 * P.m r / P.denominator r + P.nu * r^2

lemma potential_smooth : ContDiff ℝ ∞ P.potential := by
  exact (contDiff_const.sub ((contDiff_const.mul P.regular).div P.denominator_smooth
    (fun r => (P.denominator_pos r).ne'))).add (contDiff_const.mul (contDiff_id.pow 2))

lemma radial {r : ℝ} (hr : 3*P.a/4 ≤ r) :
    r*P.potential r = r - 2*P.m r + P.nu*r^3 := by
  rw [potential,P.denominator_eq hr]
  have h : 0 < r := by linarith [P.horizon]
  field_simp

lemma potential_horizon : P.potential P.a = 0 := by
  have he := P.radial (show 3*P.a/4 ≤ P.a by linarith [P.horizon])
  rw [P.initial] at he
  apply (mul_eq_zero.mp ?_).resolve_left P.horizon.ne'
  rw [he,mν,nu]
  ring

lemma derivative {r : ℝ} (hr : P.a ≤ r) :
    P.potential r + r*deriv P.potential r = 1 - 2*deriv P.m r + 3*P.nu*r^2 := by
  have h₁ := (hasDerivAt_id' r).mul
    (P.potential_smooth.differentiable (by simp) r).hasDerivAt
  have h₂ := ((hasDerivAt_id' r).sub
    (((P.regular.differentiable (by simp) r).hasDerivAt).const_mul 2)).add
    (((hasDerivAt_id' r).pow 3).const_mul P.nu)
  have hh := h₁.unique (h₂.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds (by linarith [P.horizon] : 3*P.a/4 < r)] with t ht
    exact P.radial (le_of_lt ht)))
  norm_num at hh
  linarith

lemma exterior_eq : ∀ᶠ r in atTop,
    P.potential r = Static.Solution.potential P.γ P.L r P.β := by
  filter_upwards [P.exterior,eventually_ge_atTop (3*P.a/4)] with r hr hd
  rw [potential,P.denominator_eq hd,hr,Static.Solution.potential,γ,nu,β]
  have hL := P.length
  have h := P.horizon
  have hr' : 0 < r := by linarith
  field_simp
  ring

end Mass
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
