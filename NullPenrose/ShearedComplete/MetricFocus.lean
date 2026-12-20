module

public import NullPenrose.ShearedComplete.MetricJets

/-!
# The null Ricci contraction from metric derivatives alone

With B=q⁻¹q′/2, half the radial Ricci contraction is
−(tr(q⁻¹q″/2)−tr(B²))/2. The parallel coframe constructed from q realizes
this scalar as the focusing density, and its mixed optical map is B.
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

/-- Mixed Weingarten map of an affine level. -/
def metricShape (g v : M2) : M2 := (1/2 : ℝ) • (inverse g * v)

/-- Half of the radial Ricci component. -/
def metricFocus (g v a : M2) : ℝ :=
  -(Matrix.trace (metricShape g a) - Matrix.trace (metricShape g v * metricShape g v)) / 2

namespace Parallel

variable {M V : M2} (hm : M.det ≠ 0)
include hm

lemma gram_det : (Mᵀ * M).det ≠ 0 := by
  rw [Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hm hm

lemma inverse_gram : inverse (Mᵀ * M) * Mᵀ = inverse M := by
  calc
    inverse (Mᵀ * M) * Mᵀ = inverse (Mᵀ * M) * (Mᵀ * M) * inverse M := by
      rw [Matrix.mul_assoc,Matrix.mul_assoc,inverse_right _ hm,Matrix.mul_one]
    _ = inverse M := by rw [inverse_left _ (gram_det hm),Matrix.one_mul]

lemma gram_inverse : M * inverse (Mᵀ * M) = (inverse M)ᵀ := by
  calc
    M * inverse (Mᵀ * M) = (inverse M)ᵀ * (Mᵀ * M) * inverse (Mᵀ * M) := by
      rw [← Matrix.mul_assoc,← Matrix.transpose_mul,inverse_right _ hm,Matrix.transpose_one,
        Matrix.one_mul]
    _ = (inverse M)ᵀ := by
      rw [Matrix.mul_assoc,inverse_right _ (gram_det hm),Matrix.mul_one]

lemma trace_right (A : M2) :
    Matrix.trace (inverse (Mᵀ * M) * (Mᵀ * A)) = Matrix.trace (A * inverse M) := by
  rw [← Matrix.mul_assoc,inverse_gram hm,Matrix.trace_mul_comm]

lemma trace_left (A : M2) :
    Matrix.trace (inverse (Mᵀ * M) * (Aᵀ * M)) = Matrix.trace (A * inverse M) := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, gram_inverse hm,
    ← Matrix.transpose_mul, Matrix.trace_transpose]

variable (hv : (V * inverse M)ᵀ = V * inverse M)
include hv

lemma gram_velocity : Vᵀ * M = Mᵀ * V := by
  have he := congrArg (fun A => Mᵀ * A * M) hv
  rwa [Matrix.transpose_mul, ← Matrix.mul_assoc Mᵀ,
    ← Matrix.transpose_mul, inverse_left _ hm, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_assoc Mᵀ, Matrix.mul_assoc V, inverse_left _ hm, Matrix.mul_one] at he

lemma mixed_shape : metricShape (Mᵀ * M) (metricRate M V) = inverse M * V := by
  rw [metricShape,metricRate,gram_velocity hm hv, Matrix.mul_add, ← Matrix.mul_assoc,
    inverse_gram hm]
  module

lemma velocity_product :
    inverse (Mᵀ * M) * (Vᵀ * V) = (inverse M * V) * (inverse M * V) := by
  have he : Vᵀ = Mᵀ * V * inverse M := by
    rw [← gram_velocity hm hv,Matrix.mul_assoc,inverse_right _ hm,Matrix.mul_one]
  rw [he]
  simp only [← Matrix.mul_assoc, inverse_gram hm]

lemma focus (A : M2) :
    metricFocus (Mᵀ * M) (metricRate M V) (metricAcceleration M V A) =
      focusing M A := by
  rw [metricFocus, mixed_shape hm hv, metricShape, metricAcceleration,
    Matrix.trace_smul, smul_eq_mul, focusing]
  simp only [Matrix.mul_add, Matrix.trace_add, trace_left hm, trace_right hm,
    velocity_product hm hv]
  ring

end Parallel

namespace ScreenMetric

variable (S : ScreenMetric)

/-- Metric data at a physical point, expressed in normal angular axes. -/
def B (ω : ℝ × ℝ) (s : ℝ) : M2 := metricShape (skyBlock S.q ω s) (skyBlock (radial S.q) ω s)

def j (ω : ℝ × ℝ) (s : ℝ) : ℝ :=
  metricFocus (skyBlock S.q ω s) (skyBlock (radial S.q) ω s)
    (skyBlock (radial (radial S.q)) ω s)

/-- Null convergence on the original segment. -/
def NullConvergence : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (S.T (nVec ω.1 ω.2)), 0 ≤ S.j ω s

lemma B_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    S.B ω s = inverse (skyBlock S.Q ω s) * skyBlock (radial S.Q) ω s := by
  rw [B, ← S.Q_metric ω hs, S.derivative ω hs]
  exact Parallel.mixed_shape (S.Q_positive ω hs).ne' (S.parallel ω hs)

lemma j_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    S.j ω s = focusing (skyBlock S.Q ω s) (skyBlock (radial (radial S.Q)) ω s) := by
  rw [j, ← S.Q_metric ω hs, S.derivative ω hs, S.second_derivative ω hs]
  exact Parallel.focus (S.Q_positive ω hs).ne' (S.parallel ω hs) _

/-- The normalized parallel coframe, derived on every generator. -/
def coframe (h : S.NullConvergence) : FiniteCoframe where
  T := S.T
  R := S.R
  Q := S.Q
  time := S.time.of_le (by norm_num)
  size := S.size
  smooth := S.Q_C3
  hT := S.hT
  hR := S.hR
  orientation ω _ := S.Q_positive ω
  gauge := S.Q_graph
  norm := S.terminal
  parallel ω _ hs := congrArg (fun A : M2 => A 0 1) (S.parallel ω (Ioo_subset_Icc_self hs))
  nonneg ω _ hs := (S.j_eq ω hs) ▸ h ω _ hs

lemma realizes (h : S.NullConvergence) (ω : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    let X := (S.coframe h).polar.X ω
    (E X s)ᵀ * E X s = skyBlock S.q ω s ∧
    X.j s = S.j ω s ∧
    inverse (E X s) * E₁ X s = S.B ω s := by
  let P := (S.coframe h).pencil ω
  change (E P.ray s)ᵀ * E P.ray s = _ ∧ P.j s = _ ∧ inverse (E P.ray s) * E₁ P.ray s = _
  rw [P.ray_M hs.2, P.ray_V hs.2, P.density hs]
  exact ⟨S.Q_metric ω hs,(S.j_eq ω hs).symm,(S.B_eq ω hs).symm⟩

end ScreenMetric


end

end NullPenrose.ShearedFit
