module

public import NullPenrose.ShearedComplete.AffineSphere
public import NullPenrose.ShearedComplete.RestFlux

/-!
# Mixed curvature of the round affine spheres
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

open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner

namespace Family

variable (A : Family)

lemma scalar_jet {M : Base → Endo} (hM : ContDiff ℝ 1 M)
    (ω : ℝ × ℝ) (s : ℝ) {f : V3 → ℝ} {D : V3 →L[ℝ] ℝ}
    (hm : ∀ x, M (s,x) = f x • ContinuousLinearMap.id ℝ V3)
    (hd : HasFDerivAt f D (nVec ω.1 ω.2)) (i : Fin 2) :
    angularJet M ω s i = D (axes ω i) • (1:M2) := by
  have hs : Angular.Split (nVec ω.1 ω.2) (M (s,nVec ω.1 ω.2)) := by
    rw [hm]
    constructor
    · intro v hv
      simp [smul_dotProduct,dotProduct_comm (nVec ω.1 ω.2) v,hv]
    · intro v hv
      simp [smul_dotProduct,hv]
  rw [Angular.jet_raw hM ω s hs i,
    show (fun x => M (s,x)) = fun x => f x • ContinuousLinearMap.id ℝ V3
      from funext hm,(hd.smul_const (ContinuousLinearMap.id ℝ V3)).fderiv,
    ContinuousLinearMap.smulRight_apply,block_smul,block_identity (axes_frame ω)]

def du (ω : ℝ × ℝ) : Plane := fun i =>
  fderiv ℝ A.u (nVec ω.1 ω.2) (axes ω i)

lemma metric_jet (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    angularJet A.q ω s i = (2*A.r (s,nVec ω.1 ω.2) * A.du ω i) • (1:M2) := by
  have hd := ((A.smooth.differentiable (by norm_num)
    (nVec ω.1 ω.2)).hasFDerivAt.const_add s).pow 2
  rw [scalar_jet (A.smooth_q.of_le (by norm_num)) ω s (fun _ => rfl) hd]
  norm_num [du,r]
  exact Or.inl (by ring)

lemma velocity_jet (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    angularJet A.vel ω s i = (2*A.du ω i) • (1:M2) := by
  have hd := ((A.smooth.differentiable (by norm_num)
    (nVec ω.1 ω.2)).hasFDerivAt.const_add s).const_mul 2
  rw [scalar_jet (A.smooth_vel.of_le (by norm_num)) ω s (fun _ => rfl) hd]
  rfl

lemma shape_jet (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) (i : Fin 2) :
    A.metric.dB ω s i = (-A.du ω i / A.r (s,nVec ω.1 ω.2)^2) • (1:M2) := by
  change inverse (skyBlock A.q ω s) *
    ((1/2 : ℝ) • angularJet (radial A.q) ω s i - angularJet A.q ω s i * A.metric.B ω s) = _
  have h := A.pos_at ω hs
  rw [A.radial_q,A.metric_jet,A.velocity_jet,A.shape ω hs,A.block_q,inverse_scalar _ (by positivity),
    smul_mul_assoc,one_mul,mul_smul_comm,mul_one,smul_smul,smul_smul,← sub_smul,
    smul_smul]
  congr 1
  field_simp
  ring

lemma beta (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) (j : Fin 2) :
    A.metric.beta ω s j = A.du ω j / A.r (s,nVec ω.1 ω.2)^2 := by
  have hc (i : Fin 2) :
      covariantShape (A.metric.B ω s) (A.metric.dB ω s) (A.metric.Γ ω s) i =
      A.metric.dB ω s i := by
    rw [covariantShape,A.shape ω hs,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,add_sub_cancel_right]
  simp only [ScreenMetric.beta,codazzi,hc,A.shape_jet ω hs,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin]
  simp
  ring

lemma expansion (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Matrix.trace (A.metric.B ω s) = 2 / A.r (s,nVec ω.1 ω.2) := by
  rw [A.shape ω hs,Matrix.trace_smul,Matrix.trace_one]
  norm_num
  ring

end Family

end AffineSphere

end

end NullPenrose.ShearedFit
