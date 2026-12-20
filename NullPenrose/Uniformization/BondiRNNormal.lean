module

public import NullPenrose.Uniformization.BondiRNConnection

/-!
# The incoming null normal of the reconstructed exterior

Project the time translation to the normal plane, then subtract
the unique outgoing multiple making it null. The two resulting
null vectors have inner product −1. At the horizon the incoming
vector reduces to the stationary Killing field.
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

variable {p : V3 → ℝ}

def angular (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) (i : Fin 2) :=
  screenJet Z p ω s (Z.basis ω i)

def tilt (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) :=
  -(f θ Z.a (Z.radius s (sky ω)) +
    shift Z p ω s ⬝ᵥ projection Z p ω s) / 2

def normal (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) :=
  timeField + (shift Z p ω s 0) • angular Z p ω s 0 +
    (shift Z p ω s 1) • angular Z p ω s 1 +
      tilt Z p ω s • generator Z ω (Z.radius s (sky ω))

variable (hp : Generates Z p) (h : Realized S Z) (ω : Angle) (hs : 0 ≤ s)

lemma along_angular (i : Fin 2) :
    metric θ Z.a (Z.radius s (sky ω)) (angular Z p ω s i) timeField =
      -projection Z p ω s i := by
  rw [metric_symm,projection,neg_neg]
  rfl

lemma time_norm (θ : Voltage) (a r : ℝ) : metric θ a r timeField timeField = -f θ a r := by
  simp [metric,timeField]

include hp hs

lemma angular_orthogonal (i : Fin 2) :
    metric θ Z.a (Z.radius s (sky ω))
      (generator Z ω (Z.radius s (sky ω))) (angular Z p ω s i) = 0 :=
  orthogonal hp ω hs (basis_tangent Z ω i)

lemma outgoing_normal :
    metric θ Z.a (Z.radius s (sky ω))
      (generator Z ω (Z.radius s (sky ω))) (normal Z p ω s) = -1 := by
  have hr : Z.a ≤ Z.radius s (sky ω) := (Z.domain ω).ge hs
  rw [normal,metric_shift,metric_shift,metric_shift,null Z ω hr,
    angular_orthogonal hp ω hs 1,angular_orthogonal hp ω hs 0,metric_symm,killing_energy Z ω hr]
  ring

include h

lemma angular_normal (i : Fin 2) :
    metric θ Z.a (Z.radius s (sky ω)) (angular Z p ω s i) (normal Z p ω s) = 0 := by
  rw [normal,metric_shift,metric_shift,metric_shift,along_angular,
    metric_symm _ _ _ _ (generator _ _ _),angular_orthogonal hp ω hs i]
  change -projection Z p ω s i + shift Z p ω s 0 * screenMetric Z p ω s i 0 +
      shift Z p ω s 1 * screenMetric Z p ω s i 1 + _ = 0
  have hi := congrFun (shift_dual hp h ω hs) i
  rw [mulVec,dotProduct,Fin.sum_univ_two] at hi
  linarith only [hi]

omit h hp in
lemma time_normal :
    metric θ Z.a (Z.radius s (sky ω)) timeField (normal Z p ω s) = tilt Z p ω s := by
  have hr : Z.a ≤ Z.radius s (sky ω) := (Z.domain ω).ge hs
  rw [normal,metric_shift,metric_shift,metric_shift,time_norm,killing_energy Z ω hr,
    metric_symm _ _ _ _ (angular _ _ _ _ 0),along_angular,
    metric_symm _ _ _ _ (angular _ _ _ _ 1),along_angular,tilt,dotProduct,Fin.sum_univ_two]
  ring

theorem normal_null :
    metric θ Z.a (Z.radius s (sky ω)) (normal Z p ω s) (normal Z p ω s) = 0 := by
  conv_lhs => rhs; rw [normal]
  rw [metric_shift,metric_shift,metric_shift,
    metric_symm _ _ _ _ (generator _ _ _),outgoing_normal hp ω hs,
    metric_symm _ _ _ _ (angular _ _ _ _ 0),angular_normal hp h ω hs,
    metric_symm _ _ _ _ (angular _ _ _ _ 1),angular_normal hp h ω hs,
    metric_symm,time_normal (p := p) (Z := Z) ω hs]
  ring

omit h hs in
lemma normal_horizon : normal Z p ω 0 = timeField := by
  have hf : f θ Z.a (Z.radius 0 (sky ω)) = 0 := (Z.domain ω).horizon
  simp [normal,tilt,shift_horizon hp,hf]

omit h in
lemma angular_tangent (i : Fin 2) :
    (angular Z p ω s i).2.2 ⬝ᵥ direction Z (Z.radius s (sky ω)) (sky ω) = 0 := by
  have hr : Z.a ≤ Z.radius s (sky ω) := (Z.domain ω).ge hs
  have hx : sky ω ⬝ᵥ sky ω = 1 := nVec_dot_self _ _
  rw [angular,screenJet_eq hp ω hs,fixedJet_eq hp ω hr]
  simp only [Prod.snd_add,Prod.smul_snd,add_dotProduct,smul_dotProduct,
    tangent_velocity,direction_tangent Z hr hx (basis_tangent Z ω i),smul_zero,add_zero]

omit h in
lemma normal_tangent :
    (normal Z p ω s).2.2 ⬝ᵥ direction Z (Z.radius s (sky ω)) (sky ω) = 0 := by
  simp only [normal,timeField,Prod.snd_add,Prod.smul_snd,add_dotProduct,smul_dotProduct,
    tangent_velocity,angular_tangent hp ω hs,zero_dotProduct,smul_zero,add_zero]

/-- An independent tangent triple in the parameter chart, including
the generator. This is the immersion criterion at a regular point. -/
lemma immersion (a : ℝ) (v : Plane)
    (he : a • generator Z ω (Z.radius s (sky ω)) +
      v 0 • angular Z p ω s 0 + v 1 • angular Z p ω s 1 = 0) : a = 0 ∧ v = 0 := by
  have hall (u : Coordinates) :
      a * metric θ Z.a (Z.radius s (sky ω)) u (generator Z ω (Z.radius s (sky ω))) +
        v 0 * metric θ Z.a (Z.radius s (sky ω)) u (angular Z p ω s 0) +
        v 1 * metric θ Z.a (Z.radius s (sky ω)) u (angular Z p ω s 1) = 0 := by
    have hx := congrArg (metric θ Z.a (Z.radius s (sky ω)) u) he
    rw [metric_shift,metric_shift] at hx
    have hzero : metric θ Z.a (Z.radius s (sky ω)) u 0 = 0 := by simp [metric]
    rw [← zero_add (a • generator Z ω (Z.radius s (sky ω))),metric_shift,hzero,zero_add] at hx
    exact hx
  have hi := hall (normal Z p ω s)
  rw [metric_symm _ _ _ _ (generator _ _ _),outgoing_normal hp ω hs,
    metric_symm _ _ _ _ (angular _ _ _ _ 0),angular_normal hp h ω hs,
    metric_symm _ _ _ _ (angular _ _ _ _ 1),angular_normal hp h ω hs] at hi
  have ha : a = 0 := by linarith only [hi]
  refine ⟨ha,?_⟩
  have hv : screenMetric Z p ω s *ᵥ v = 0 := by
    ext i
    have hu := hall (angular Z p ω s i)
    rw [ha,zero_mul,zero_add] at hu
    simp only [mulVec,dotProduct,Fin.sum_univ_two,screenMetric,of_apply,Pi.zero_apply]
    rw [mul_comm _ (v 0),mul_comm _ (v 1)]
    exact hu
  have hu : IsUnit (screenMetric Z p ω s) := by
    rw [screen_eq hp ω hs,Matrix.isUnit_iff_isUnit_det,det_mul,det_transpose,isUnit_iff_ne_zero]
    have hn := (h.positive ω ((Z.domain ω).ge hs)).ne'
    exact mul_ne_zero hn hn
  exact Matrix.mulVec_injective_iff_isUnit.mpr hu (hv.trans (mulVec_zero _).symm)

end Exterior

end NullPenrose.ShearedFit.RN
