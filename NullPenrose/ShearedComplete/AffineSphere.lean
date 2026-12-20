module

public import NullPenrose.ShearedComplete.MetricRigidity
public import NullPenrose.ShearedComplete.AxisCurrent
public import NullPenrose.ShearedComplete.Sharpness
public import NullPenrose.Characteristic.CapProfiles

/-!
# The round optical metric with arbitrary angular affine delay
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


namespace AffineSphere

structure Family where
  u : V3 → ℝ
  T : ℝ
  smooth : ContDiff ℝ 4 u
  pos : ∀ x ∈ S2, 0 < u x
  time : 0 < T

namespace Family

variable (A : Family)

def r (z : Base) := z.1 + A.u z.2

lemma smooth_r : ContDiff ℝ 4 A.r := contDiff_fst.add (A.smooth.comp contDiff_snd)

lemma rpos {x : V3} (hx : x ∈ S2) {s : ℝ} (hs : 0 ≤ s) :
    0 < A.r (s,x) := add_pos_of_nonneg_of_pos hs (A.pos x hx)

lemma radial_r (x : V3) (s : ℝ) : HasDerivAt (fun t => A.r (t,x)) 1 s :=
  (hasDerivAt_id' s).add_const (A.u x)

def q (z : Base) : Endo := A.r z ^ 2 • ContinuousLinearMap.id ℝ V3

def vel (z : Base) : Endo := (2 * A.r z) • ContinuousLinearMap.id ℝ V3

lemma smooth_q : ContDiff ℝ 4 A.q := (A.smooth_r.pow 2).smul contDiff_const
lemma smooth_vel : ContDiff ℝ 4 A.vel := (contDiff_const.mul A.smooth_r).smul contDiff_const

lemma radial_q : radial A.q = A.vel := by
  funext ⟨s,x⟩
  apply (radial_deriv (A.smooth_q.differentiable (by norm_num) (s,x))).unique
  have h : HasDerivAt (fun t => A.r (t,x)^2) (2*A.r (s,x)) s :=
    ((A.radial_r x s).pow 2).congr_deriv (by norm_num)
  exact h.smul_const (ContinuousLinearMap.id ℝ V3)

lemma radial_vel : radial A.vel = fun _ => (2:ℝ) • ContinuousLinearMap.id ℝ V3 := by
  funext ⟨s,x⟩
  apply (radial_deriv (A.smooth_vel.differentiable (by norm_num) (s,x))).unique
  exact (((A.radial_r x s).const_mul 2).congr_deriv (by rw [mul_one])).smul_const (ContinuousLinearMap.id ℝ V3)

lemma block_q (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock A.q ω s = A.r (s,nVec ω.1 ω.2) ^ 2 • (1:M2) := by
  rw [skyBlock,q,block_smul,block_identity (axes_frame ω)]

lemma block_vel (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock A.vel ω s = (2*A.r (s,nVec ω.1 ω.2)) • (1:M2) := by
  rw [skyBlock,vel,block_smul,block_identity (axes_frame ω)]

lemma block_acc (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock (radial A.vel) ω s = (2:ℝ) • (1:M2) := by
  rw [A.radial_vel,skyBlock,block_smul,block_identity (axes_frame ω)]


lemma pos_at (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 < A.r (s,nVec ω.1 ω.2) := A.rpos (SphereGreenOperator.RotFamily.nVec_mem_S2 _ _) hs

def metric : ScreenMetric where
  T _ := A.T
  R x := A.T + A.u x
  q := A.q
  time := contDiff_const
  size := contDiff_const.add (A.smooth.of_le (by norm_num))
  smooth := A.smooth_q
  hT _ _ := A.time
  hR x hx := add_pos A.time (A.pos x hx)
  symmetric ω s _ := by rw [A.block_q,transpose_smul,transpose_one]
  det_pos ω s hs := by
    rw [A.block_q]
    have h := A.pos_at ω hs.1
    simp only [Matrix.det_smul,det_one,mul_one]
    positivity
  tr_pos ω s hs := by
    rw [A.block_q,Matrix.trace_smul]
    have h := A.pos_at ω hs.1
    simp only [Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
    positivity
  graph ω := A.block_q ω A.T
  normalized ω := by
    rw [A.radial_q,A.block_vel,Matrix.trace_smul]
    norm_num [r]
    ring

lemma shape (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    A.metric.B ω s = (1 / A.r (s,nVec ω.1 ω.2)) • (1:M2) := by
  change metricShape (skyBlock A.q ω s) (skyBlock (radial A.q) ω s) = _
  have h := A.pos_at ω hs
  rw [A.radial_q,A.block_q,A.block_vel,metricShape,inverse_scalar _ (by positivity),
    smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,smul_smul]
  congr 1
  field_simp

lemma focus (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    A.metric.j ω s = 0 := by
  let g := skyBlock A.q ω s
  let a := skyBlock (radial (radial A.q)) ω s
  have he : metricShape g a = A.metric.B ω s * A.metric.B ω s := by
    have h := A.pos_at ω hs
    unfold g a
    rw [A.shape ω hs, A.radial_q,A.block_q,A.block_acc,metricShape,
      inverse_scalar _ (by positivity),smul_mul_assoc,mul_smul_comm,one_mul,
      smul_smul,smul_smul,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul]
    congr 1
    field_simp
  change -(Matrix.trace (metricShape g a) - Matrix.trace (A.metric.B ω s * A.metric.B ω s)) / 2 = _
  rw [he,sub_self,neg_zero,zero_div]

lemma convergence : A.metric.NullConvergence :=
  fun ω _ hs => (A.focus ω hs.1).ge

end Family

end AffineSphere

end

end NullPenrose.ShearedFit
