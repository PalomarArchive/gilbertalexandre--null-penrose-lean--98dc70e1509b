module

public import NullPenrose.ShearedComplete.AffineSharpness
public import NullPenrose.Characteristic.ResolutionSupremum

/-!
# Angular electric readings on a round final cut with a variable initial cut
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


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open scoped ContDiff
open NullPenrose.Characteristic.ZonalCaps

namespace Resolution

structure Lens extends Cuts where
  smooth : ContDiff ℝ ∞ u
  field : ContDiff ℝ ∞ G

namespace Lens

variable (A : Lens)

lemma inside_at {x : V3} (hx : x ∈ S2) : A.ρ / 2 < A.u x ∧ A.u x < A.R := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  exact A.inside θ φ

lemma positive {x : V3} (hx : x ∈ S2) : 0 < A.u x :=
  (half_pos A.hρ).trans (A.inside_at hx).1

def family : AffineSphere.Family where
  u := A.u
  T := A.R
  smooth := A.smooth.of_le (by simp)
  pos _ hx := A.positive hx
  time := A.R_pos

def S : ScreenMetric where
  T x := A.R - A.u x
  R _ := A.R
  q := A.family.q
  time := contDiff_const.sub (A.smooth.of_le (by simp))
  size := contDiff_const
  smooth := A.family.smooth_q
  hT _ hx := sub_pos.mpr (A.inside_at hx).2
  hR _ _ := A.R_pos
  symmetric w s _ := by rw [A.family.block_q,transpose_smul,transpose_one]
  det_pos w s hs := by
    rw [A.family.block_q]
    have h := A.family.pos_at w hs.1
    simp only [Matrix.det_smul,det_one,mul_one]
    positivity
  tr_pos w s hs := by
    rw [A.family.block_q,Matrix.trace_smul]
    have h := A.family.pos_at w hs.1
    simp only [Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
    positivity
  graph w := by rw [A.family.block_q]; simp [AffineSphere.Family.r,family]
  normalized w := by
    rw [A.family.radial_q,A.family.block_vel,Matrix.trace_smul]
    norm_num [AffineSphere.Family.r,family]
    ring

lemma volume (w : ℝ × ℝ) (s : ℝ) :
    A.S.rawVolume (s,nVec w.1 w.2) = (s+A.u (nVec w.1 w.2))^2 := by
  rw [ScreenMetric.rawVolume, ScreenMetric.rawDet, det_block (axes_frame w)]
  change √((skyBlock A.family.q w s).det) = A.family.r (s,nVec w.1 w.2)^2
  rw [A.family.block_q,Matrix.det_smul,det_one,mul_one,Fintype.card_fin]
  exact Real.sqrt_sq (sq_nonneg _)

lemma area : A.S.aC = √(smean fun x => A.u x ^ 2) := by
  unfold ScreenMetric.aC smean
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  change √(det (skyBlock A.family.q w 0)) = _
  rw [A.family.block_q,Matrix.det_smul,det_one,mul_one,Fintype.card_fin,Real.sqrt_sq (sq_nonneg _)]
  simp [AffineSphere.Family.r,family]

lemma focus (w : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) : A.S.j w s = 0 := A.family.focus w hs

lemma convergence : A.S.NullConvergence := fun w _ hs => (A.focus w hs.1).ge

lemma shape (w : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    A.S.B w s = (1 / (s + A.u (nVec w.1 w.2))) • (1:M2) := A.family.shape w hs

lemma terminal {x : V3} : A.S.T x + A.u x = A.R := sub_add_cancel _ _

lemma delay : ∀ x, A.S.R x - A.S.T x = A.u x := fun _ => sub_sub_cancel _ _

end Lens

end Resolution

end

end NullPenrose.ShearedFit
