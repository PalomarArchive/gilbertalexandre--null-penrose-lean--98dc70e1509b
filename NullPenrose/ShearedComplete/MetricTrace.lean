module

public import NullPenrose.ShearedComplete.MetricMomentum

/-!
# The two one-sided current traces

Ordinary matrix continuity up to either cut identifies both endpoint
values of the mixed Ricci contraction, including its angular derivatives.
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


namespace AlongRay

variable {M : ℝ → M2} {D : Set ℝ}

lemma entry (hm : ContinuousOn M D) (i j : Fin 2) : ContinuousOn (fun t => M t i j) D :=
  continuousOn_pi.mp (continuousOn_pi.mp hm i) j

lemma trace (hm : ContinuousOn M D) : ContinuousOn (fun t => Matrix.trace (M t)) D := by
  simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
  exact (entry hm 0 0).add (entry hm 1 1)

lemma inv (hm : Continuous M) (hn : ∀ t ∈ D, (M t).det ≠ 0) :
    ContinuousOn (fun t => inverse (M t)) D := by
  have hc : ContinuousOn (fun t => adj (M t)) D := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [adj] <;>
      exact entry hm.continuousOn _ _
  exact (hm.matrix_det.continuousOn.inv₀ hn).smul hc

lemma frame {q : Base → Endo} (hq : Continuous q) (ω : ℝ × ℝ) :
    Continuous (skyBlock q ω) :=
  continuous_pi fun i => continuous_pi (block_cont hq ω i)

lemma jet {q : Base → Endo} (hq : ContDiff ℝ 1 q) (ω : ℝ × ℝ) (i : Fin 2) :
    Continuous (fun t => angularJet q ω t i) :=
  continuous_pi fun j => continuous_pi (Angular.angular_cont hq ω i j)

lemma project_cont {W : Base → V3} (hW : Continuous W) (ω : ℝ × ℝ) :
    Continuous (fun t => project (axes ω) (W (t,nVec ω.1 ω.2))) :=
  continuous_pi fun _ => (hW.comp (continuous_id.prodMk continuous_const)).dotProduct continuous_const

end AlongRay

namespace ScreenMetric

variable (S : ScreenMetric) (h : S.NullConvergence) (W : Base → V3)
    (e : Base → ℝ) (p : V3 → ℝ) (hW : ContDiff ℝ 1 W) (he : Continuous e)
    (hp : Continuous p) (ω : ℝ × ℝ) {s : ℝ}

open AlongRay

lemma inv_cont :
    ContinuousOn (fun t => inverse (skyBlock S.q ω t)) (Icc 0 (S.T (nVec ω.1 ω.2))) :=
  AlongRay.inv (frame S.smooth.continuous ω) fun t ht => (S.det_pos ω t ht).ne'

lemma B_cont : ContinuousOn (S.B ω) (Icc 0 (S.T (nVec ω.1 ω.2))) :=
  (continuousOn_const (c := (1/2:ℝ))).smul ((S.inv_cont ω).mul
    (frame (radial_cont (S.smooth.of_le (by norm_num))) ω).continuousOn)

lemma Γ_cont (i : Fin 2) :
    ContinuousOn (fun t => S.Γ ω t i) (Icc 0 (S.T (nVec ω.1 ω.2))) := by
  let D := Icc 0 (S.T (nVec ω.1 ω.2))
  have h := fun i j k => (Angular.angular_cont (S.smooth.of_le (by norm_num)) ω i j k).continuousOn
    (s := D)
  refine continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k => ?_
  simp only [Γ,leviCivita,Matrix.of_apply,Fin.sum_univ_two]
  exact (((entry (S.inv_cont ω) j 0).mul (((h i 0 k).add (h k 0 i)).sub (h 0 i k))).add
    ((entry (S.inv_cont ω) j 1).mul (((h i 1 k).add (h k 1 i)).sub (h 1 i k)))).div_const _

lemma dB_cont (i : Fin 2) :
    ContinuousOn (fun t => S.dB ω t i) (Icc 0 (S.T (nVec ω.1 ω.2))) :=
  (S.inv_cont ω).mul (((continuousOn_const (c := (1/2:ℝ))).smul
    (AlongRay.jet (radial_C1 (S.smooth.of_le (by norm_num))) ω i).continuousOn).sub
    ((AlongRay.jet (S.smooth.of_le (by norm_num)) ω i).continuousOn.mul (S.B_cont ω)))

lemma beta_cont : ContinuousOn (S.beta ω) (Icc 0 (S.T (nVec ω.1 ω.2))) := by
  have hc (i : Fin 2) : ContinuousOn
      (fun t => covariantShape (S.B ω t) (S.dB ω t) (S.Γ ω t) i) (Icc 0 (S.T (nVec ω.1 ω.2))) :=
    ((S.dB_cont ω i).add ((S.Γ_cont ω i).mul (S.B_cont ω))).sub
      ((S.B_cont ω).mul (S.Γ_cont ω i))
  refine continuousOn_pi.mpr fun j => ?_
  simp only [beta,codazzi,Fin.sum_univ_two]
  exact ((entry (hc 0) 0 j).add (entry (hc 1) 1 j)).sub (AlongRay.trace (S.dB_cont ω j))

include hW in
lemma Jm_cont : ContinuousOn (S.Jm W ω) (Icc 0 (S.T (nVec ω.1 ω.2))) :=
  ((project_cont (radial_cont hW) ω).continuousOn.add
    ((AlongRay.trace (S.B_cont ω)).smul (project_cont hW.continuous ω).continuousOn)).add
    (S.beta_cont ω)

theorem mixed_trace (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    project (axes ω) ((S.incoming h W e p hW he hp).mixedRicci (s,nVec ω.1 ω.2)) =
      S.Jm W ω s := by
  let I := S.incoming h W e p hW he hp
  have H : EqOn (fun t => project (axes ω) (I.mixedRicci (t,nVec ω.1 ω.2)))
      (S.Jm W ω) (Ioo 0 (S.T (nVec ω.1 ω.2))) :=
    fun _ ht => S.mixed_eq h W e p hW he hp ω ht
  exact H.of_subset_closure (project_cont I.mixed_cont ω).continuousOn (S.Jm_cont W hW ω)
    Ioo_subset_Icc_self (by rw [closure_Ioo (S.hT _ (nVec_dot_self _ _)).ne]) hs

end ScreenMetric


end

end NullPenrose.ShearedFit
