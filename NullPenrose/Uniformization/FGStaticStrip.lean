module

public import NullPenrose.ShearedComplete.MetricPressure
public import NullPenrose.Uniformization.FGReadings
public import NullPenrose.Uniformization.FGSchwarzschild

/-!
# Finite round vacuum strips

Construct the physical metric, end time and radius before passing to a
coframe. The radial derivatives and angular jets give zero focusing
density and zero Codazzi current, so the dominant condition follows.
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



open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar

open NullPenrose.ShearedFit.Tensor
open Screen (Base)
open NullPenrose.ShearedFit (radial)

namespace Static.Strip

/-- The physical screen on a finite strip has affine area radius a+s. -/
def metricField (a : ℝ) (z : Base) := (z.1+a)^2 • ContinuousLinearMap.id ℝ V3

variable {a R : ℝ} (ha : 0 < a) (hR : a < R)

lemma smooth (a : ℝ) : ContDiff ℝ 4 (metricField a) := by unfold metricField; fun_prop

lemma velocity (a : ℝ) :
    radial (metricField a) = fun z => (2 * (z.1 + a)) • ContinuousLinearMap.id ℝ V3 := by
  funext ⟨s,x⟩
  have h := (((hasDerivAt_id' s).add_const a).pow 2).smul_const (ContinuousLinearMap.id ℝ V3)
  apply (radial_deriv ((smooth a).differentiable (by norm_num) (s,x))).unique
  simpa [metricField] using h

lemma acceleration (a : ℝ) :
    radial (radial (metricField a)) = fun _ => (2:ℝ) • ContinuousLinearMap.id ℝ V3 := by
  rw [velocity]
  funext ⟨s,x⟩
  have h := (((hasDerivAt_id' s).add_const a).const_mul 2).smul_const
    (ContinuousLinearMap.id ℝ V3)
  apply (radial_deriv (by fun_prop : DifferentiableAt ℝ
    (fun z : Base => (2 * (z.1 + a)) • ContinuousLinearMap.id ℝ V3) (s,x))).unique
  simpa using h

lemma block_metric (a : ℝ) (w : ℝ × ℝ) (s : ℝ) :
    skyBlock (metricField a) w s = (s+a)^2 • (1 : M2) := by
  rw [skyBlock,metricField,block_smul,block_identity (axes_frame w)]

lemma block_velocity (a : ℝ) (w : ℝ × ℝ) (s : ℝ) :
    skyBlock (radial (metricField a)) w s = (2 * (s+a)) • (1 : M2) := by
  rw [velocity,skyBlock,block_smul,block_identity (axes_frame w)]

lemma block_acceleration (a : ℝ) (w : ℝ × ℝ) (s : ℝ) :
    skyBlock (radial (radial (metricField a))) w s = (2:ℝ) • (1 : M2) := by
  rw [acceleration,skyBlock,block_smul,block_identity (axes_frame w)]

def metric : ScreenMetric where
  T _ := R-a
  R _ := R
  q := metricField a
  time := contDiff_const
  size := contDiff_const
  smooth := smooth a
  hT _ _ := sub_pos.mpr hR
  hR _ _ := ha.trans hR
  symmetric w s _ := by simp [block_metric]
  det_pos w s hs := by
    rw [block_metric]
    have h := add_pos_of_nonneg_of_pos hs.1 ha
    simpa using pow_pos (pow_pos h 2) 2
  tr_pos w s hs := by
    rw [block_metric,Matrix.trace_smul,Matrix.trace_one]
    have h := add_pos_of_nonneg_of_pos hs.1 ha
    norm_num
    positivity
  graph w := by rw [block_metric,sub_add_cancel]
  normalized w := by
    rw [block_velocity,sub_add_cancel,Matrix.trace_smul,Matrix.trace_one]
    norm_num
    ring

lemma split (x : V3) (b : ℝ) : Angular.Split x (b • ContinuousLinearMap.id ℝ V3) := by
  constructor
  · intro v hv
    simp [smul_dotProduct,dotProduct_comm x v,hv]
  · intro v hv
    simp [smul_dotProduct,hv]

lemma angular_zero {M : Base → Endo} (hM : ContDiff ℝ 1 M)
    (w : ℝ × ℝ) (s b : ℝ) (hm : ∀ x, M (s,x) = b • ContinuousLinearMap.id ℝ V3) :
    angularJet M w s = 0 := by
  have hs : Angular.Split (nVec w.1 w.2) (M (s,nVec w.1 w.2)) := by
    rw [hm]; exact split _ _
  funext i
  rw [Angular.jet_raw hM w s hs i,show (fun x => M (s,x)) =
    fun _ => b • ContinuousLinearMap.id ℝ V3 from funext hm, fderiv_const_apply]
  ext j k
  simp [block]

lemma beta_zero (w : ℝ × ℝ) (s : ℝ) : (metric ha hR).beta w s = 0 := by
  have hg : angularJet (metricField a) w s = 0 :=
    angular_zero ((smooth a).of_le (by norm_num)) w s ((s+a)^2) (fun _ => rfl)
  have hv : angularJet (radial (metricField a)) w s = 0 := by
    apply angular_zero (radial_C1 ((smooth a).of_le (by norm_num))) w s (2*(s+a))
    intro x
    rw [velocity]
  have hd : (metric ha hR).dB w s = 0 := by
    change shapeJet _ _ (angularJet (metricField a) w s)
      (angularJet (radial (metricField a)) w s) = 0
    funext i
    simp [shapeJet,hg,hv]
  have hΓ : (metric ha hR).Γ w s = 0 := by
    change leviCivita _ (angularJet (metricField a) w s) = 0
    funext i
    ext j k
    simp [leviCivita,hg]
  ext i
  simp [ScreenMetric.beta,hd,hΓ,codazzi,covariantShape]

lemma current_zero (w : ℝ × ℝ) (s : ℝ) :
    (metric ha hR).Jm 0 w s = 0 := by
  have h : radial (0 : Base → V3) = 0 := by
    funext z
    simp [NullPenrose.ShearedFit.radial]
  ext i
  simp [ScreenMetric.Jm,h,beta_zero,Momentum.project]

lemma focus_zero (w : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) : (metric ha hR).j w s = 0 := by
  have hp := add_pos_of_nonneg_of_pos hs ha
  simp only [ScreenMetric.j, show (metric ha hR).q = metricField a from rfl, block_metric,
    block_velocity,block_acceleration,metricFocus,metricShape,inverse_scalar _
      (pow_ne_zero 2 hp.ne'), smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,
    Matrix.trace_smul,smul_eq_mul]
  field_simp
  ring

theorem dominant : (metric ha hR).Dominant 0 0 := by
  intro w s hs
  simp [focus_zero ha hR w hs.1,current_zero]

lemma area : (metric ha hR).aC = a := by
  have h (w : ℝ × ℝ) :
      Real.sqrt (skyBlock (metric ha hR).q w 0).det = a ^ 2 := by
    rw [show (metric ha hR).q = metricField a from rfl,block_metric]
    simp [Real.sqrt_sq (sq_nonneg a)]
  rw [ScreenMetric.aC]
  simp only [h, integral_const, probReal_univ, one_smul]
  exact Real.sqrt_sq ha.le

end Static.Strip

end NullPenrose.Uniformization.FG
end
