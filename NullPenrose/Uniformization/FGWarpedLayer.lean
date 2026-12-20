module

public import NullPenrose.Uniformization.FGWarpedMass


/-!
# Gaussian source with an outgoing spherical matter layer

The areal radius is `a+s-u F(a+s)/2`, so the transverse vector is null
on the sheet. The mixed Einstein component multiplied by the area
coefficient is twice the derivative of the mass function.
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


lemma d_ell {F : Pair → ℝ} (h : ContDiff ℝ ∞ F) (r : ℝ) :
    HasDerivAt (fun t => F (t,0)) (d F ell (r,0)) r :=
  (h.differentiable (by simp) (r,0)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (0:ℝ)))

lemma d_other {F : Pair → ℝ} (h : ContDiff ℝ ∞ F) (r : ℝ) :
    HasDerivAt (fun t => F (r,t)) (d F other (r,0)) 0 :=
  (h.differentiable (by simp) (r,0)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0:ℝ) r).prodMk (hasDerivAt_id' (0:ℝ)))

namespace Mass

variable (P : Mass)

def radius (p : Pair) :=
  P.a + p.1 - p.2 * P.potential (P.a + p.1) / 2

lemma radius_smooth : ContDiff ℝ ∞ P.radius :=
  (contDiff_const.add contDiff_fst).sub ((contDiff_snd.mul
    (P.potential_smooth.comp (contDiff_const.add contDiff_fst))).div_const 2)

lemma radius_sheet (s : ℝ) : P.radius (s,0) = P.a + s := by simp [radius]

lemma potential_deriv : ContDiff ℝ ∞ (deriv P.potential) :=
  (contDiff_infty_iff_deriv.mp P.potential_smooth).2

/-- The outgoing Eddington–Finkelstein metric, written in coordinates
with null transverse coordinate vector on the sheet. -/
def block : Block where
  A p := P.potential (P.a + p.1) - P.potential (P.radius p)
  B p := -1 + p.2 * deriv P.potential (P.a + p.1) / 2
  Q p := P.radius p ^ 2
  a_smooth := (P.potential_smooth.comp (contDiff_const.add contDiff_fst)).sub
    (P.potential_smooth.comp P.radius_smooth)
  b_smooth := contDiff_const.add ((contDiff_snd.mul
    (P.potential_deriv.comp (contDiff_const.add contDiff_fst))).div_const 2)
  q_smooth := P.radius_smooth.pow 2
  a_zero := by intro s; simp [P.radius_sheet]
  b_zero := by intro s; simp

lemma value (s : ℝ) : P.block.Q (s,0) = (P.a+s)^2 := by simp [block,P.radius_sheet]

lemma value_pos (s : ℝ) (hs : 0 ≤ s) : 0 < P.block.Q (s,0) := by
  rw [value]
  exact sq_pos_of_pos (add_pos_of_pos_of_nonneg P.horizon hs)

def source := P.block.source P.value_pos

lemma slope (s : ℝ) : d P.block.Q ell (s,0) = 2 * (P.a+s) := by
  have h := d_ell P.block.q_smooth s
  simp_rw [value] at h
  have h₁ := ((hasDerivAt_id' s).const_add P.a).pow 2
  simpa using h.unique h₁

lemma pressure (s : ℝ) :
    d P.block.Q other (s,0) = -(P.a+s) * P.potential (P.a+s) := by
  have h := d_other P.block.q_smooth s
  have h₁ := ((((hasDerivAt_id' (0:ℝ)).mul_const (P.potential (P.a+s))).div_const 2).const_sub
    (P.a+s)).pow 2
  exact h.unique (h₁.congr_deriv (by simp; ring))

lemma curvature (s : ℝ) : dd P.block.Q ell ell (s,0) = 2 := by
  have h := d_ell (d_smooth P.block.q_smooth ell) s
  simp_rw [slope] at h
  have h₁ := ((hasDerivAt_id' s).const_add P.a).const_mul 2
  simpa [dd] using h.unique h₁

lemma mixed (s : ℝ) :
    dd P.block.Q ell other (s,0) =
    -(P.potential (P.a+s) + (P.a+s) * deriv P.potential (P.a+s)) := by
  have h := d_ell (d_smooth P.block.q_smooth other) s
  simp_rw [pressure] at h
  have h₁ := (hasDerivAt_id' s).const_add P.a
  have h₂ := (P.potential_smooth.differentiable (by simp) (P.a+s)).hasDerivAt.comp s h₁
  exact h.unique ((h₁.neg.mul h₂).congr_deriv (by simp; ring))

lemma stress (s : ℝ) (hs : 0 ≤ s) :
    1 + dd P.block.Q ell other (s,0) + 3 * P.nu * P.block.Q (s,0) =
    2 * deriv P.m (P.a+s) := by
  rw [value,mixed,P.derivative (le_add_of_nonneg_right hs)]
  ring

lemma hypotheses : P.source.Hypotheses P.nu := by
  apply P.block.hypotheses P.value_pos
  · rw [pressure,add_zero,potential_horizon]
    simp
  · intro s _
    rw [value,slope,curvature]
    nlinarith
  · intro s hs
    rw [P.stress s hs]
    exact mul_nonneg (by norm_num) (P.growth.deriv_nonneg)

end Mass
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
