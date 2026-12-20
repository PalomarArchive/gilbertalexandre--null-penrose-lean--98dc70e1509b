module

public import NullPenrose.ShearedComplete.MetricTrace
public import NullPenrose.ShearedComplete.FiniteSheet

/-!
# The finite sheared sheet generated from the metric

The two energy inequalities are imposed on the null curvature, the
remaining fields and their actual derivatives on the physical segment.
Neither coframe transport nor momentum constraints enter as data.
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

namespace Parallel

lemma norm_sq {M : M2} (hm : M.det ≠ 0) (J : Plane) :
    (inverse (Mᵀ * M) *ᵥ J) ⬝ᵥ J =
      NullConstraints.evF M J 0 ^ 2 + NullConstraints.evF M J 1 ^ 2 := by
  have hi : inverse (Mᵀ * M) = inverse M * (inverse M)ᵀ := by
    rw [← gram_inverse hm,← Matrix.mul_assoc,inverse_left _ hm,Matrix.one_mul]
  rw [hi,← Matrix.mulVec_mulVec,dotProduct_comm,Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose,dotProduct,Fin.sum_univ_two]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,inverse_entry,NullConstraints.evF,sq]

end Parallel

namespace ScreenMetric

variable (S : ScreenMetric) (h : S.NullConvergence) (W : Base → V3)
    (e : Base → ℝ) (p : V3 → ℝ) (hW : ContDiff ℝ 1 W) (he : Continuous e)
    (hp : Continuous p) (ω : ℝ × ℝ) {s : ℝ}

lemma incoming_dominant (hd : S.Dominant W e) :
    (S.incoming h W e p hW he hp).Dominant := by
  intro ω s hs
  have ht := hd ω s hs
  refine ⟨ht.2.1, ?_⟩
  change NullConstraints.evF (skyBlock S.Q ω s)
      (project (axes ω) ((S.incoming h W e p hW he hp).mixedRicci (s,nVec ω.1 ω.2))) 0 ^ 2 +
    NullConstraints.evF (skyBlock S.Q ω s)
      (project (axes ω) ((S.incoming h W e p hW he hp).mixedRicci (s,nVec ω.1 ω.2))) 1 ^ 2 ≤
    4 * focusing (skyBlock S.Q ω s) (skyBlock (radial (radial S.Q)) ω s) * e (s,nVec ω.1 ω.2)
  rw [S.mixed_trace h W e p hW he hp ω hs,← Parallel.norm_sq (S.Q_positive ω hs).ne',
    S.Q_metric ω hs,← S.j_eq ω hs]
  exact ht.2.2

variable (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p x)

def sheet : FiniteSheet where
  toIncoming := S.incoming (S.convergence hd) W e p hW he hp
  dec := S.incoming_dominant (S.convergence hd) W e p hW he hp hd
  hp := hp₀

def aC : ℝ := Real.sqrt (∫ ω, Real.sqrt (skyBlock S.q ω 0).det ∂skyProb)

lemma sheet_area : (S.sheet W e p hW he hp hd hp₀).aC = S.aC := by
  unfold FiniteSheet.aC aC
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  have hs : (0:ℝ) ∈ Icc 0 (S.T (nVec ω.1 ω.2)) := ⟨le_rfl,(S.hT _ (nVec_dot_self _ _)).le⟩
  change (skyBlock S.Q ω 0).det = Real.sqrt (skyBlock S.q ω 0).det
  rw [S.Q_volume ω hs,← S.volume_sq ω hs,Real.sqrt_sq (S.volume_pos _).le]

lemma physical_area : (S.sheet W e p hW he hp hd hp₀).physical.aC = S.aC :=
  (S.sheet W e p hW he hp hd hp₀).physical_area.trans (S.sheet_area W e p hW he hp hd hp₀)

lemma sheet_metric (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (S.sheet W e p hW he hp hd hp₀).metric ω s = skyBlock S.q ω s :=
  S.Q_metric ω hs

lemma sheet_current (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    project (axes ω) ((S.sheet W e p hW he hp hd hp₀).mixedRicci (s,nVec ω.1 ω.2)) =
      S.Jm W ω s :=
  S.mixed_trace (S.convergence hd) W e p hW he hp ω hs

end ScreenMetric


end

end NullPenrose.ShearedFit
