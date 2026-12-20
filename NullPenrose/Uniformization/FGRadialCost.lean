module

public import NullPenrose.Uniformization.FGZeroCost

/-!
# Exact finite-cut prices on an affine vacuum branch

Changing the angular gauge can give a nonconstant intercept even on
a radial sheet. The square term on the finite branch and that on the
appended round tail have opposite terminal contributions. Their sum is
the Dirichlet density of the intercept divided by the intercept.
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

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


/-- Finite data with a possibly nonconstant change of affine gauge. -/
structure Branch (S : Physical) : Prop where
  saturated : S.Saturated
  zero : ∀ x : Sph, S.p (pt x) = 0
  vacuum : ∀ x s, s ∈ Icc 0 (time S x) → matter S x s = 0
  torsion : ∀ x s, s ∈ Icc 0 (time S x) →
    connection S x s = -(s+intercept S x)⁻¹ • tgrad S.u (pt x)

theorem Gauge.Radial.branch {S : ℕ → Physical} {C : Clock S} {G : Gauge C}
    {a : ℝ} (h : G.Radial a) (n : ℕ) : Branch (S n) :=
  ⟨h.affine.saturated n,h.pressure_zero n,fun x _ => h.matter_zero n x,
    fun x _ => h.finite_connection n x⟩

def tilt (S : Physical) (x : Sph) := tgrad S.u (pt x)

def angularCost (S : Physical) (x : Sph) := tilt S x ⬝ᵥ tilt S x

namespace Branch

variable {S : Physical} (h : Branch S) (x : Sph) {s : ℝ}

include h

lemma radius (hs : s ∈ Icc 0 (time S x)) : ray S x s = s + intercept S x := by
  obtain ⟨w,hw⟩ := represents x
  rw [ray_eq S hw hs,intercept,← hw,h.saturated.radius w hs.1]
  rfl

lemma area (hs : s ∈ Icc 0 (time S x)) : S.q (s,pt x) = (s + intercept S x)^2 := by
  rw [← h.radius x hs,ray,Real.sq_sqrt (S.q_pos _).le]

lemma kinetic (hs : s ∈ Icc 0 (time S x)) :
    connection S x s ⬝ᵥ connection S x s = angularCost S x / (s+intercept S x)^2 := by
  rw [h.torsion x s hs,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  unfold angularCost tilt
  rw [div_eq_mul_inv,← inv_pow]
  ring

lemma rate_eq (hs : s ∈ Icc 0 (time S x)) :
    rate S x s = angularCost S x / (s+intercept S x)^2 := by
  rw [rate_round h.saturated x hs,h.kinetic x hs,h.vacuum x s hs,mul_zero,add_zero]

theorem integrated_rate (hs : s ∈ Icc 0 (time S x)) :
    (∫ t in (0:ℝ)..s, rate S x t) =
      angularCost S x / intercept S x - angularCost S x / (s+intercept S x) := by
  let F (t : ℝ) := -(angularCost S x / (t+intercept S x))
  have hd (t : ℝ) (ht : t ∈ uIcc 0 s) : HasDerivAt F (rate S x t) t := by
    rw [uIcc_of_le hs.1] at ht
    have hr := add_pos_of_nonneg_of_pos ht.1 (intercept_pos S x)
    rw [h.rate_eq x ⟨ht.1,ht.2.trans hs.2⟩]
    refine ((((hasDerivAt_const t (angularCost S x)).div
      ((hasDerivAt_id' t).add_const _) hr.ne').neg)).congr_deriv ?_
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((rate_cont S x).intervalIntegrable _ _)
  rw [hi]
  unfold F
  ring

lemma outer_price :
    S.ambientOuter (pt x) = angularCost S x / (time S x+intercept S x) := by
  have hr := add_pos (time_pos S x) (intercept_pos S x)
  rw [Physical.ambientOuter,MomentumLaw.outer_tangent h.saturated x,h.torsion x _ ⟨(time_pos _ _).le,le_rfl⟩,
    S.cap_eq (pt_dot_self x),smul_dotProduct,dotProduct_smul,smul_dotProduct]
  simp only [smul_eq_mul,angularCost,tilt]
  change ((time S x + intercept S x) * _ - _ + _ / (time S x + intercept S x)) / 3 = _
  field_simp
  ring

theorem price_eq : price S x = intercept S x + angularCost S x / intercept S x := by
  rw [price,Physical.ambientPrice,h.zero x,mul_zero,add_zero,h.outer_price]
  change intercept S x + ((∫ t in (0:ℝ)..time S x, rate S x t) + _) = _
  rw [h.integrated_rate x ⟨(time_pos _ _).le,le_rfl⟩,sub_add_cancel]

theorem volume_eq : volumePrice S x = intercept S x ^ 3 := by
  let F (t : ℝ) := (t+intercept S x)^3/3
  have hd (t : ℝ) (ht : t ∈ uIcc 0 (time S x)) : HasDerivAt F (S.q (t,pt x)) t := by
    rw [uIcc_of_le (time_pos _ _).le] at ht
    rw [h.area x ht]
    refine ((((hasDerivAt_id' t).add_const _).pow 3).div_const 3).congr_deriv ?_
    ring
  have hc : Continuous (fun t => S.q (t,pt x)) :=
    S.q_C2.continuous.comp (continuous_id.prodMk continuous_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  change (time S x + intercept S x)^3 - 3 * (∫ t in (0:ℝ)..time S x, S.q (t,pt x)) = _
  rw [hi]
  unfold F
  ring

end Branch

end Rest

end NullPenrose.Uniformization.FG
end
