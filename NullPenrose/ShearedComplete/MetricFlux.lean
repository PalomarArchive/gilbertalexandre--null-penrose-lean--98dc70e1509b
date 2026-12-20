module

public import NullPenrose.ShearedComplete.MetricSheet

/-!
# Recovering the area and connection flux of the actual level metrics

The local determinant and inverse metric compute the fields directly,
without evaluating any continuation past a moving terminal cut.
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


lemma tangent_ext {U : Fin 2 → V3} {x v w : V3} (F : Frame (U 0) (U 1) x)
    (hv : v ⬝ᵥ x = 0) (hw : w ⬝ᵥ x = 0) (he : project U v = project U w) : v = w := by
  have hc (i : Fin 2) : v ⬝ᵥ U i = w ⬝ᵥ U i := congrFun he i
  rw [F.decomp v,hv,hc,hc,← hw,← F.decomp w]

lemma adj_gram (M : M2) : adj (Mᵀ * M) = adj M * (adj M)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma adj_project {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
    (A : Endo) (v : V3) :
    project U (adjugate x A v) = adj (block U A) *ᵥ project U v := by
  rw [← block_adjugate F,Tensor.adjugate,block_projected F,block_tangentPart F]

lemma star_project {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
    (C : Endo) (a : ℝ) (w : V3) :
    project U (Screen.star x C a w) =
      (1 / a) • ((block U C * (block U C)ᵀ) *ᵥ project U w) := by
  change project U ((1/a) • tangentPart x C (dual C (tproj x w))) = _
  rw [project_smul,block_projected F,block_apply F _ (tproj_tangent F.hxx _),
    block_dual,project_tangent F,Matrix.mulVec_mulVec]

namespace ScreenMetric

variable (S : ScreenMetric) (h : S.NullConvergence) (W : Base → V3)
    (e : Base → ℝ) (p : V3 → ℝ) (hW : ContDiff ℝ 1 W) (he : Continuous e)
    (hp : Continuous p) (ω : ℝ × ℝ) {s : ℝ}

def rawVolume (z : Base) : ℝ := Real.sqrt (S.rawDet z)

/-- Radial density times the vector metrically dual to the one-form W. -/
def rawJ (z : Base) : V3 := (1 / S.rawVolume z) • adjugate z.2 (S.q z) (W z)

lemma rawDet_C4 : ContDiff ℝ 4 S.rawDet :=
  Screen.det_smooth contDiff_snd (smooth_tangentPart contDiff_snd S.smooth)

lemma rawDet_pos (z : Base) (hz : z ∈ tube S.T) : 0 < S.rawDet z := by
  rw [← S.det_rep.choose_spec.2.2.1 hz]
  exact S.determinant_pos _

lemma rawVolume_eq (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    S.rawVolume (s,nVec ω.1 ω.2) = S.volume (s,nVec ω.1 ω.2) :=
  congrArg Real.sqrt (S.det_rep.choose_spec.2.2.1
    (show (s,nVec ω.1 ω.2) ∈ tube S.T from ⟨nVec_dot_self _ _,hs⟩)).symm

lemma rawVolume_pos (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    0 < S.rawVolume (s,nVec ω.1 ω.2) := by
  rw [S.rawVolume_eq ω hs]
  exact S.volume_pos _

lemma q_volume (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (S.coframe h).polar.fittedOptics.q (s,nVec ω.1 ω.2) = S.rawVolume (s,nVec ω.1 ω.2) :=
  (((S.coframe h).polar.q_eq ω hs).trans (S.polar_radius h ω hs)).trans (S.rawVolume_eq ω hs).symm

lemma rad_sq (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (S.coframe h).polar.fittedOptics.rad s ω.1 ω.2 ^ 2 = S.rawVolume (s,nVec ω.1 ω.2) :=
  ((S.coframe h).polar.fittedOptics.r_sq _).trans (S.q_volume h ω hs)

lemma flux_eq (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (S.coframe h).polar.fittedOptics.J W (s,nVec ω.1 ω.2) = S.rawJ W (s,nVec ω.1 ω.2) := by
  let C := S.coframe h
  have F := axes_frame ω
  refine tangent_ext F (C.polar.fittedOptics.J_tangent W s ω.1 ω.2) ?_ ?_
  · rw [rawJ,smul_dotProduct,adj_tangent F.hxx,smul_zero]
  · rw [GraphCoframe.J,star_project F,rawJ,project_smul,
      show project (axes ω) (adjugate (nVec ω.1 ω.2) (S.q (s,nVec ω.1 ω.2))
        (W (s,nVec ω.1 ω.2))) = adj (skyBlock S.q ω s) *ᵥ project (axes ω) (W (s,nVec ω.1 ω.2)) from
          adj_project F _ _,
      ← S.Q_metric ω hs, adj_gram, S.q_volume h ω hs]
    have hc : block (axes ω) (C.polar.fittedOptics.C (s,nVec ω.1 ω.2)) = adj (skyBlock S.Q ω s) :=
      C.C_block ω s
    rw [hc]

end ScreenMetric


end

end NullPenrose.ShearedFit
