module

public import NullPenrose.Uniformization.FGMaxwellFieldRigidity

/-!
# The converse in the charged AdS comparison

At a finite endpoint the electric and magnetic surface readings exactly replace
the missing Coulomb integral beyond that endpoint. The remaining angular cost
tends to zero, so the mass limit is the charged expression at every radius on or
above the extremal branch.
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

namespace GaussianEnd


namespace BoundaryMaxwell

open NullPenrose.ChargedPenrose Coulomb Polar

namespace Spherical

variable {Y : ℕ → Physical} {a ν Q : ℝ} {C : Clock Y} {G : Gauge C}
    (h : Spherical G a Q)
include h

lemma norm_cost (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (Y n) x)) :
    connection (Y n) x s ⬝ᵥ connection (Y n) x s =
      angularCost (Y n) x / (s+intercept (Y n) x)^2 := by
  rw [h.finite_connection n x hs,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  simp only [angularCost,Rest.tilt,div_eq_mul_inv,← inv_pow]
  ring

def effective (C : Clock Y) (Q : ℝ) (n : ℕ) (x : Sph) :=
  angularCost (Y n) x + (C.jac n x)^4 * Q^2

lemma rate_exact (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (Y n) x)) :
    rate (Y n) x s = effective C Q n x/(s + intercept (Y n) x)^2 := by
  have hr := add_pos_of_nonneg_of_pos hs.1 (Rest.intercept_pos (Y n) x)
  rw [rate_round (h.affine.saturated n) x hs,h.norm_cost n x hs,h.finite_matter n x hs,
    effective,h.affine.ray_affine n x hs,← h.affine.intercept_affine]
  field_simp

lemma integral_rate (n : ℕ) (x : Sph) :
    (∫ t in (0:ℝ)..time (Y n) x, rate (Y n) x t) =
      effective C Q n x / intercept (Y n) x -
      effective C Q n x / (time (Y n) x + intercept (Y n) x) := by
  let F (t : ℝ) := -(effective C Q n x / (t+intercept (Y n) x))
  have hd (t : ℝ) (ht : t ∈ uIcc 0 (time (Y n) x)) :
      HasDerivAt F (rate (Y n) x t) t := by
    rw [uIcc_of_le (time_pos _ _).le] at ht
    have hr := add_pos_of_nonneg_of_pos ht.1 (Rest.intercept_pos (Y n) x)
    rw [h.rate_exact n x ht]
    refine (((hasDerivAt_const t _).div ((hasDerivAt_id' t).add_const _)
      hr.ne').neg).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((rate_cont (Y n) x).intervalIntegrable _ _)]
  unfold F
  ring

lemma outer (n : ℕ) (x : Sph) :
    (Y n).ambientOuter (pt x) = angularCost (Y n) x / (time (Y n) x+intercept (Y n) x) := by
  have hr := add_pos (time_pos (Y n) x) (Rest.intercept_pos (Y n) x)
  rw [Physical.ambientOuter,MomentumLaw.outer_tangent (h.affine.saturated n) x,
    h.finite_connection n x ⟨(time_pos _ _).le,le_rfl⟩,(Y n).cap_eq (pt_dot_self x),
    smul_dotProduct,dotProduct_smul,smul_dotProduct]
  simp only [smul_eq_mul,angularCost,Rest.tilt]
  change ((time (Y n) x + intercept (Y n) x) * _ - _ +
     _ / (time (Y n) x + intercept (Y n) x)) / 3 = _
  field_simp
  ring

variable (L : Series Y a ν Q)

lemma compensated (ha : 0 < a) (n : ℕ) (x : Sph) :
    Rest.price (Y n) x + tail (Y n) (L.field n) x =
      intercept (Y n) x + effective C Q n x / intercept (Y n) x := by
  rw [Rest.price,Physical.ambientPrice,h.pressure_zero n x,mul_zero,add_zero,h.outer n x,
    tail,h.total_exact L ha n x]
  change intercept (Y n) x +
    ((∫ t in (0:ℝ)..time (Y n) x, rate (Y n) x t) + _) + _ = _
  rw [h.integral_rate n x,effective]
  ring

lemma tilt_limit (x : Sph) : Tendsto (fun n => Rest.tilt (Y n) x) atTop (𝓝 0) := by
  simp only [Rest.tilt,G.delay_gradient h.affine]
  simpa using (G.grad_limit x).const_smul a

lemma effective_limit (x : Sph) : Tendsto (fun n => effective C Q n x) atTop (𝓝 (Q^2)) := by
  have h₀ := dot_limit (h.tilt_limit x) (h.tilt_limit x)
  simpa [effective,angularCost] using h₀.add (((C.measure_limit x).pow 4).mul_const (Q^2))

lemma bound (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ x, ‖Rest.price (Y n) x + tail (Y n) (L.field n) x‖ ≤
      2*a + (3*a^2+16*Q^2)/(a/2) := by
  filter_upwards [G.bounded] with n hn x
  obtain ⟨hl,hu,hg⟩ := hn x
  have h₁ : a/2 ≤ intercept (Y n) x := by rw [h.affine.intercept_affine]; nlinarith
  have h₂ : intercept (Y n) x ≤ 2*a := by
    rw [h.affine.intercept_affine]
    exact mul_le_mul_of_nonneg_right hu ha.le
  have h₃ : angularCost (Y n) x ≤ 3*a^2 := by
    apply cost_le
    rw [Rest.tilt,G.delay_gradient h.affine,norm_smul,Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_right ha.le hg
  have h₄ : 0 ≤ angularCost (Y n) x := by
    unfold angularCost dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hi := Rest.intercept_pos (Y n) x
  have he : 0 ≤ effective C Q n x := add_nonneg h₄ (by positivity)
  rw [h.compensated L ha,Real.norm_of_nonneg (add_nonneg hi.le (div_nonneg he hi.le))]
  refine add_le_add h₂ (div_le_div₀ (by positivity) ?_ (by positivity) h₁)
  refine add_le_add h₃ (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [show (16:ℝ) = 2^4 by norm_num]
  exact pow_le_pow_left₀ (C.positive n x).le hu 4

theorem cost_limit (ha : 0 < a) (he : ChargedPenrose.ae ν Q ≤ a) :
    Tendsto L.costAt atTop (𝓝 (mCharged ν Q a)) := by
  have hp := integral_limit_const (fun n => (price_cont (Y n)).add
    (tail_cont (D := L.field n))) (h.bound L ha) (c := a+Q^2/a) (by
      intro x
      have hu := Series.intercept_limit h.affine x
      exact (hu.add ((h.effective_limit x).div hu ha.ne')).congr
        (fun n => (h.compensated L ha n x).symm))
  have hv := Series.moment_limit G h.affine ha 3
  have ht := (hp.add (hv.const_mul ν)).div_const 2
  rw [show (a + Q^2/a + ν*a^3)/2 = mCharged ν Q a by
    rw [mCharged,bStar,max_eq_left he,phiQ]; ring] at ht
  refine ht.congr fun n => ?_
  have ht' := integral_total (Y n) ν
  simp_rw [volume_exact (h.affine.saturated n)] at ht'
  simp only [Pi.add_apply]
  rw [integral_add (compact_integrable (price_cont (Y n))) (compact_integrable tail_cont),
    integral_tail (h.affine.saturated n) (L.equations n),Series.costAt,RN.Maxwell.Gauge.cost]
  linarith

end Spherical
end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
