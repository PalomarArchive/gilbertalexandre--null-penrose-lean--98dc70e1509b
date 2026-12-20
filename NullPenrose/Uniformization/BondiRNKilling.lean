module

public import NullPenrose.Uniformization.BondiRNMetric

/-!
# Killing projection and its comparison integral

The projected Killing covector is computed on the affine screens
of the explicit immersion. Its derivative is the first comparison
row weighted by the radial optical coefficient. The primitive
starts from zero on the horizon.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

open NullPenrose.Characteristic.Momentum (Plane P)

variable {p : V3 → ℝ} {a y : ℝ}

def projection (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) : Plane :=
  fun j => -metric θ Z.a (Z.radius s (sky ω)) timeField
    (screenJet Z p ω s (Z.basis ω j))

def response (θ : Voltage) (a y A B : ℝ) (s : ℝ) :=
  fY θ a y s * (A - sensitivity θ a y (R θ a y s) * B) - lY θ a y s * B

lemma response_deriv (h : Sub θ a y) (hs : 0 ≤ s) (A B : ℝ) :
    HasDerivAt (response θ a y A B)
      (kY θ a y s * gY θ a y s * (A - sensitivity θ a y (R θ a y s) * B)) s := by
  refine (((h.f_diff hs).mul (((sensitivity_ray h hs).mul_const B).const_sub A)).sub
    ((h.l_diff hs).mul_const B)).congr_deriv ?_
  unfold f'Y
  ring

lemma response_horizon (h : Sub θ a y) (A B : ℝ) : response θ a y A B 0 = 0 := by
  rw [response,h.horizon,h.l_zero,zero_mul,zero_mul,sub_zero]

lemma projection_eq (hp : Generates Z p) (ω : Angle) (hs : 0 ≤ s) (j : Fin 2) :
    projection Z p ω s j = Z.d ω *
      response θ Z.a (Z.d ω ^ 2) ((1:M2) 0 j) (Z.H ω 0 j) s := by
  have hr : Z.a ≤ Z.radius s (sky ω) := (Z.domain ω).ge hs
  have hv := basis_tangent Z ω j
  rw [projection,screenJet_eq hp ω hs,metric_shift,killing_energy Z ω hr,drift_eq Z ω hs,
    fixedJet_eq hp ω hr,metric,retarded_parallel hp ω hr hv,parallel_diff Z ω hr hv,
    basis_orthonormal,← H_entry]
  simp only [timeField,zero_dotProduct, response,fY,Test.radius,Z.d_sq]
  ring

lemma projection_horizon (hp : Generates Z p) (ω : Angle) :
    projection Z p ω 0 = 0 := by
  ext j
  rw [projection_eq hp ω le_rfl,response_horizon (subcritical Z ω),mul_zero]
  rfl

lemma projection_derivative (hp : Generates Z p) (ω : Angle) (hs : 0 < s) (j : Fin 2) :
    HasDerivAt (fun t => projection Z p ω t j)
      (Z.d ω * k θ Z.a (Z.radius s (sky ω)) * coframe Z ω (Z.radius s (sky ω)) 0 j) s := by
  have h := response_deriv (subcritical Z ω) hs.le ((1:M2) 0 j) (Z.H ω 0 j)
  refine ((h.const_mul (Z.d ω)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [coframe,frame_first,Test.radius,← Z.d_sq,kY,gY]
    ring
  filter_upwards [lt_mem_nhds hs] with t ht
  exact projection_eq hp ω ht.le j

lemma integral_response (N : Beam) (hr : Reconstructed N) (hs : 0 ≤ s) (j : Fin 2) :
    N.IX s j = response N.θ N.a (N.d ^ 2) ((1:M2) 0 j) (N.H 0 j) s := by
  have hi : IntervalIntegrable (N.srcX j) MeasureTheory.volume 0 s :=
    ContinuousOn.intervalIntegrable_of_Icc hs ((N.srcX_cont j).mono Icc_subset_Ici_self)
  rw [Beam.IX,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := response N.θ N.a (N.d ^ 2) ((1:M2) 0 j) (N.H 0 j)) _ hi,
    response_horizon N.h,sub_zero]
  intro t ht
  rw [uIcc_of_le hs] at ht
  refine (response_deriv N.h ht.1 _ _).congr_deriv ?_
  rw [Beam.srcX,hr t ht.1,frame_first,Beam.r,Beam.κ,Beam.y,gY,mul_assoc]

theorem projection_eq_Y (hp : Generates Z p) (ω : Angle)
    (N : Beam) (hq : N.θ = θ) (ha : N.a = Z.a) (hd : N.d = Z.d ω) (hh : N.H = Z.H ω)
    (hr : Reconstructed N) (hs : 0 ≤ s) :
    projection Z p ω s = N.Y s := by
  ext j
  rw [projection_eq hp ω hs,Beam.Y,Pi.smul_apply,smul_eq_mul,integral_response N hr hs,
    hq,ha,hd,hh]

end Exterior

end NullPenrose.ShearedFit.RN
