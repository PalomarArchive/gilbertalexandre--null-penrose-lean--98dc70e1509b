module

public import NullPenrose.Restart.GaugeStereoAction

/-!
# Smoothness and invertibility of the change of field variables
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Function Matrix
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat)
open Quasilinear.Wave Einstein

variable {i j k : Bool} {q : Slice} {p : Spacetime} {u : Slice → Value}

lemma transferred_smooth (hq : q.2.2 ∈ cover.overlap i j)
    (hu : ContDiffAt ℝ ∞ u (cover.change i j q)) :
    ContDiffAt ℝ ∞ (transfer (cover.change i j) (action i j) u) q := by
  have hΦ := smooth ((domain_mk i j q).mpr hq)
  let J := fun r => jacMat (Φ i j) (toChart r)
  have hd (a b : Index) : ContDiffAt ℝ ∞ (fun r => J r a b) q :=
    (contDiffAt_jacMat (m := ∞) hΦ (by simp) a b).comp q toChart.contDiff.contDiffAt
  have hw := hu.comp q (smooth_change hq)
  refine ContDiffAt.prodMk ?_ ?_
  · refine contDiffAt_pi.mpr fun s => ?_
    induction s using Sym2.ind with
    | _ a b =>
      change ContDiffAt ℝ ∞
        (fun z => metricL (packed (J z) (u (cover.change i j z))) a b) q
      simp only [metric_packed,Rechart.pull_apply]
      exact ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ =>
        ((hd c a).mul (hd d b)).mul ((entry c d).contDiff.contDiffAt.comp q hw)
  · refine contDiffAt_pi.mpr fun b => ?_
    change ContDiffAt ℝ ∞ (fun z => ∑ a, J z a b * potentialL (u (cover.change i j z)) a) q
    exact ContDiffAt.sum fun a _ =>
      (hd a b).mul ((oneForm a).contDiff.contDiffAt.comp q hw)

lemma transferred_unit (hq : q.2.2 ∈ cover.overlap i j)
    (hu : IsUnit (metric u (toChart (cover.change i j q)))) :
    IsUnit (metric (transfer (cover.change i j) (action i j) u) (toChart q)) := by
  have h := jac_unit ((domain_mk i j q).mpr hq)
  rw [metric_transfer,pullMetric,change_mk]
  have ht : IsUnit (jacMat (Φ i j) (toChart q))ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
    rwa [← Matrix.isUnit_iff_isUnit_det]
  exact (ht.mul hu).mul h

lemma packed_mul (J K : Mat) (y : Value) :
    packed J (packed K y) = packed (K * J) y := by
  apply value_ext
  · intro a b
    change metricL (packed J (packed K y)) a b = metricL (packed (K * J) y) a b
    simp only [metric_packed,Rechart.pull,Matrix.transpose_mul,Matrix.mul_assoc]
  · intro a
    change potentialL (packed J (packed K y)) a = potentialL (packed (K * J) y) a
    rw [potential_packed,potential_packed,potential_packed,transpose_mul,Matrix.mulVec_mulVec]

lemma packed_one (y : Value) : packed 1 y = y := by
  apply value_ext
  · intro a b
    change metricL (packed 1 y) a b = metricL y a b
    rw [metric_packed,Rechart.pull,transpose_one,one_mul,mul_one]
  · intro a
    change potentialL (packed 1 y) a = potentialL y a
    rw [potential_packed,transpose_one,Matrix.one_mulVec]

lemma action_inverse (hq : q.2.2 ∈ cover.overlap i j) (y : Value) :
    action i j q (action j i (cover.change i j q) y) = y := by
  rw [action,action,← change_mk,packed_mul,jac_inverse ((domain_mk i j q).mpr hq),packed_one]

end NullPenrose.Characteristic.Goursat.Chart.Stereo
