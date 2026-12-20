module

public import NullPenrose.ShearedComplete.MetricParallel

/-!
# Radial derivatives of the screen metric

The metric identity differentiates twice on the open generator. The
identities extend to both one-sided traces by continuity. In particular,
the metric normalization fixes the trace of the terminal coframe velocity.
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

def ContinuousMatrix (M : ℝ → M2) : Prop := ∀ i j, Continuous fun t => M t i j

namespace ContinuousMatrix

variable {M N : ℝ → M2}

lemma add (h : ContinuousMatrix M) (g : ContinuousMatrix N) :
    ContinuousMatrix (fun t => M t + N t) :=
  fun i j => (h i j).add (g i j)

lemma transpose (h : ContinuousMatrix M) :
    ContinuousMatrix (fun t => (M t)ᵀ) := fun i j => h j i

lemma mul (h : ContinuousMatrix M) (g : ContinuousMatrix N) :
    ContinuousMatrix (fun t => M t * N t) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((h i 0).mul (g 0 j)).add ((h i 1).mul (g 1 j))

end ContinuousMatrix

def metricRate (M V : M2) : M2 := Vᵀ * M + Mᵀ * V

def metricAcceleration (M V A : M2) : M2 :=
  (Aᵀ * M + Vᵀ * V) + (Vᵀ * V + Mᵀ * A)

lemma terminal_trace {V : M2} {R : ℝ} (hr : 0 < R)
    (h : Matrix.trace (metricRate (R • (1 : M2)) V) = 4 * R) :
    Matrix.trace V = 2 := by
  simp [metricRate,Matrix.trace_add,Matrix.trace_smul] at h
  apply mul_left_cancel₀ hr.ne'
  linarith only [h]

namespace ScreenMetric

variable (S : ScreenMetric) (ω : ℝ × ℝ)

lemma Q_cont : ContinuousMatrix (skyBlock S.Q ω) := block_cont S.Q_C3.continuous _

lemma velocity_cont : ContinuousMatrix (skyBlock (radial S.Q) ω) :=
  block_cont (radial_smooth (k := 2) S.Q_C3).continuous _

lemma acceleration_cont : ContinuousMatrix (skyBlock (radial (radial S.Q)) ω) :=
  block_cont (radial_C1 (radial_smooth (k := 2) S.Q_C3)).continuous _

lemma Q_deriv (s : ℝ) :
    HasMatrixDerivAt (skyBlock S.Q ω) (skyBlock (radial S.Q) ω s) s :=
  skyBlock_deriv (S.Q_C3.of_le (by norm_num)) ω s

lemma velocity_deriv (s : ℝ) :
    HasMatrixDerivAt (skyBlock (radial S.Q) ω) (skyBlock (radial (radial S.Q)) ω s) s :=
  skyBlock_deriv ((radial_smooth (k := 2) S.Q_C3).of_le (by norm_num)) ω s

variable {s : ℝ}

lemma derivative (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    skyBlock (radial S.q) ω s = metricRate (skyBlock S.Q ω s) (skyBlock (radial S.Q) ω s) := by
  have hc := S.Q_cont ω
  have hv := S.velocity_cont ω
  have hd := (hv.transpose.mul hc).add (hc.transpose.mul hv)
  exact block_radial_eq (U := axes ω) (x := nVec ω.1 ω.2)
    (S.smooth.of_le (by norm_num)) (S.hT _ (nVec_dot_self _ _))
    (B := fun t => (skyBlock S.Q ω t)ᵀ * skyBlock S.Q ω t)
    (D := fun t => metricRate (skyBlock S.Q ω t) (skyBlock (radial S.Q) ω t))
    (fun _ ht => (S.Q_metric ω ht).symm)
    (fun t _ => (S.Q_deriv ω t).transpose.mul (S.Q_deriv ω t))
    (fun i j => (hd i j).continuousOn) s hs

lemma second_derivative (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    skyBlock (radial (radial S.q)) ω s = metricAcceleration
      (skyBlock S.Q ω s) (skyBlock (radial S.Q) ω s) (skyBlock (radial (radial S.Q)) ω s) := by
  have hc := S.Q_cont ω
  have hv := S.velocity_cont ω
  have ha := S.acceleration_cont ω
  have hd := ((ha.transpose.mul hc).add (hv.transpose.mul hv)).add
    ((hv.transpose.mul hv).add (hc.transpose.mul ha))
  refine block_radial_eq (U := axes ω) (x := nVec ω.1 ω.2)
    ((radial_smooth (k := 3) S.smooth).of_le (by norm_num)) (S.hT _ (nVec_dot_self _ _))
    (B := fun t => metricRate (skyBlock S.Q ω t) (skyBlock (radial S.Q) ω t))
    (D := fun t => metricAcceleration (skyBlock S.Q ω t)
      (skyBlock (radial S.Q) ω t) (skyBlock (radial (radial S.Q)) ω t))
    (fun _ ht => S.derivative ω ht) ?_ (fun i j => (hd i j).continuousOn) s hs
  intro t _
  have hm := S.Q_deriv ω t
  have hh := S.velocity_deriv ω t
  exact (hh.transpose.mul hm).add (hm.transpose.mul hh)

lemma terminal :
    Matrix.trace (skyBlock (radial S.Q) ω (S.T (nVec ω.1 ω.2))) = 2 := by
  apply terminal_trace (S.hR _ (nVec_dot_self ω.1 ω.2))
  rw [← S.Q_graph ω, ← S.derivative ω ⟨(S.hT _ (nVec_dot_self _ _)).le,le_rfl⟩]
  exact S.normalized ω

end ScreenMetric


end

end NullPenrose.ShearedFit
